import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2444776 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105565330604086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 7315628109) (lf 25502392428)) (node (node (lf 1302673) (lf 17046683734) (lf 1302673) (lf 1302673)) (lf 35737416622125) (lf 136903761928345) (lf 3424537)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 130857454854310) (lf 3457381)) (node (lf 123708011454623) (lf 140200551833759) (lf 139104396091597) (lf 125354526933016))) (node (node (node (lf 11074183301) (lf 16107651130) (lf 11074183301) (lf 11074183301)) (lf 128105521160359) (lf 1695943) (lf 140754603065534)) (node (node (lf 11879587985) (lf 16644964472) (lf 11879587985) (lf 11879587985)) (lf 106114751766673) (lf 139103322218701) (lf 3195179)) (node (lf 10478164982626875818004) (lf 106115557187765) (lf 132506789404901) (lf 3219847)) (node (lf 11476967587) (lf 9445602264933595545776) (lf 132507192090799) (lf 16107405340))) (node (node (node (lf 40133852274697) (lf 15301640259) (lf 40133852274697) (lf 40133852274697)) (lf 129205167038635) (lf 8855378520966094717072) (lf 141304224686305)) (node (lf 10537345173) (lf 103366442524836) (lf 123160269275294) (lf 3375425)) (node (lf 4228112411) (lf 139100905971869) (lf 136905372803241) (lf 12080701492)) (node (lf 29140078338053) (lf 15369543813) (lf 141303419314353) (lf 138549740404776))) (node (node (node (lf 24740957921293) (lf 15033172047) (lf 24740957921293) (lf 24740957921293)) (lf 8707709974640019669132) (lf 66526426882121) (lf 3482023)) (node (lf 86871620378758) (lf 106115288719541) (lf 1876069) (lf 3293515)) (node (lf 35736342749209) (lf 96114251522628260181950494) (lf 68726792478821) (lf 1966215)) (node (lf 99517413499013) (lf 7969930299079227113608) (lf 843831) (lf 138550008840236)))) (node (node (node (node (lf 10872733828) (lf 13893025846) (lf 10872733828) (lf 10872733828)) (lf 1384489) (lf 15906513101) (lf 141304224522429)) (node (node (lf 1433759) (lf 136354475212896) (lf 1433759) (lf 1433759)) (lf 35737416605713) (lf 6376087579) (lf 3277083)) (node (lf 7969822190145161576584) (lf 7084382990303170461848) (lf 130857387475110) (lf 3285391)) (node (lf 106113677893777) (lf 1581121) (lf 139104127590573) (lf 138548666662936))) (node (node (node (lf 73735) (lf 109964048269376) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 53331750395977) (lf 141304359002353)) (node (node (lf 1812111379) (lf 139654620758136) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 14832738461) (lf 3178801)) (node (lf 103914386186381) (lf 139100906021045) (lf 136905372803303) (lf 3441021)) (node (lf 24741763391523) (lf 565315) (lf 140203773452463) (lf 98967321215016))) (node (node (node (lf 92919001325701) (lf 16912449603) (lf 92919001325701) (lf 92919001325701)) (lf 1053937981860438178) (lf 1777813) (lf 141303956119745)) (node (lf 99516339626117) (lf 1499191) (lf 12986944728738600452128) (lf 3522881)) (node (lf 10805829787) (lf 1564735) (lf 9150666052579048063144) (lf 1105987)) (node (lf 88255274378863047984037892) (lf 98531217785703672605851654) (lf 8892402629997261095088) (lf 102266124582956))) (node (node (node (lf 86321394720901) (lf 1966287) (lf 86321394720901) (lf 86321394720901)) (lf 4228243499) (lf 53332287234073) (lf 3211529)) (node (lf 48930482233353) (lf 106115288719529) (lf 1603340847750348836) (lf 3211601)) (node (lf 35736342732817) (lf 140200686117051) (lf 68726792429613) (lf 16912539772)) (node (lf 1368103) (lf 8560262142083443753096) (lf 206716307046488) (lf 105565196386356)))) (node (node (node (node (lf 4630618117) (lf 126456051843126) (lf 4630618117) (lf 4630618117)) (lf 10920688686960707141640) (lf 15906611405) (lf 139104060407996)) (node (node (lf 3288473609) (lf 16107995236) (lf 3288473609) (lf 3288473609)) (lf 97318524526761) (lf 68725718605853) (lf 3178785)) (node (lf 32437539397651) (lf 172627486793770) (lf 57731273498665) (lf 3309943)) (node (lf 123708011454617) (lf 175926223028256) (lf 8855504637150434525356) (lf 98966515908636))) (node (node (node (lf 1122439) (lf 125357211287616) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 132506252353741) (lf 141304358969569)) (node (lf 15944596496403) (lf 1482805) (lf 1826911) (lf 3391797)) (node (lf 6936696433977169445004) (lf 106115557138605) (lf 136904835915945) (lf 3359103)) (node (lf 55528357404707) (lf 55530236715013) (lf 141303419363565) (lf 11274936360))) (node (node (node (lf 110512261177481) (lf 125357748158536) (lf 110512261177481) (lf 110512261177481)) (lf 11068532859376786292772) (lf 14832836805) (lf 3162371)) (node (lf 1237015) (lf 105015777091735) (lf 141302345490649) (lf 3342661)) (node (lf 10671579287) (lf 69823350956091) (lf 1925227) (lf 704519)) (node (lf 99517413499043) (lf 1646665) (lf 1040505) (lf 11543371820))) (node (node (node (lf 112711552966797) (lf 17046683727) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 16711950553) (lf 3244303)) (node (lf 10330573011789929414664) (lf 136901614297257) (lf 129757943210180) (lf 3318163)) (node (lf 53330676293657) (lf 140200686117039) (lf 139104396091627) (lf 92369177608216)) (node (lf 56628540153895) (lf 876623) (lf 136904835801273) (lf 12080300084)))) (node (node (node (node (lf 11074084997) (lf 139650191573046) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 647239) (lf 141304358887615)) (node (node (lf 10805715085) (lf 16108011622) (lf 10805715085) (lf 10805715085)) (lf 132503030849705) (lf 12839366271999406604316) (lf 3408169)) (node (lf 102815008792731) (lf 104466222637210) (lf 66527500738633) (lf 3473785)) (node (lf 1335331) (lf 106115691421873) (lf 1957999) (lf 10469687324))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 132505178546321) (lf 141304358772929)) (node (lf 29139004497941) (lf 169328347742228) (lf 53332690001951) (lf 3522869)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 132506789388457) (lf 11274616839)) (node (lf 55528357437477) (lf 15369576645) (lf 141303419363537) (lf 125355600674856))) (node (node (node (lf 7379454313395251101828) (lf 138551887888456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6936768500368374268044) (lf 12617996333166656798742) (lf 3293443)) (node (lf 47830836387863) (lf 104465954168982) (lf 9445746397716005191840) (lf 3490121)) (node (lf 14966579351) (lf 69823350956079) (lf 15906726059) (lf 15301640199)) (node (lf 95119098552453) (lf 119311039013063) (lf 1040487) (lf 125355869110316))) (node (node (node (lf 647199) (lf 15435874390) (lf 647199) (lf 647199)) (lf 16040452263) (lf 16711884953) (lf 3490067)) (node (lf 119307817394327) (lf 136902151184565) (lf 1892455) (lf 3514795)) (node (lf 106113677910173) (lf 140200551866551) (lf 139104127639725) (lf 105563317338136)) (node (lf 100617059377319) (lf 6241787981) (lf 136904768684216) (lf 136351522422836))))) (node (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 100344827939109294114897932) (lf 25502392412)) (node (node (lf 1433745) (lf 125359358771296) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 1117015867454455960) (lf 3473689)) (node (lf 7969714099905612644488) (lf 136902151184553) (lf 1071984270166769830) (lf 3539301)) (node (lf 88521223381137) (lf 7084410014100092207262) (lf 139104396091565) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 136351925076026) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 1827023) (lf 140754602934462)) (node (node (lf 14027071633) (lf 16913399932) (lf 14027071633) (lf 14027071633)) (lf 132504104607917) (lf 123709890863261) (lf 3391789)) (node (lf 10478164982626875817996) (lf 106115557187757) (lf 136904835916005) (lf 3375485)) (node (lf 11476983971) (lf 9445602264933595545760) (lf 140203907735783) (lf 136349911810076))) (node (node (node (lf 40134926016521) (lf 15435874371) (lf 40134926016521) (lf 40134926016521)) (lf 102816082649251) (lf 8855446076609906966672) (lf 141304224686273)) (node (lf 99516071190661) (lf 103366442524820) (lf 139652943691934) (lf 3408193)) (node (lf 4228112407) (lf 139100905906333) (lf 132506789159081) (lf 12214919222)) (node (lf 55528894341157) (lf 1026932878649892996) (lf 132506789224625) (lf 139649252048936))) (node (node (node (lf 24740957888517) (lf 15301640271) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488437388) (lf 48934106505241) (lf 3514795)) (node (lf 100066162565254) (lf 101717107974313) (lf 1603340847951945796) (lf 3342667)) (node (lf 53330676293663) (lf 106115691405495) (lf 59930565189677) (lf 16643981319)) (node (lf 125906229502117) (lf 8560226109437932765320) (lf 712759) (lf 139649520484396)))) (node (node (node (node (lf 2483101701) (lf 12214517814) (lf 2483101701) (lf 2483101701)) (lf 57727649128487) (lf 14832738501) (lf 140754468831452)) (node (node (lf 927837191354318982) (lf 138553498501216) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416572945) (lf 1810525) (lf 3391773)) (node (lf 7969822190145161560200) (lf 9150449853405433495704) (lf 1908841) (lf 3342703)) (node (lf 123705863938193) (lf 35738356162593) (lf 130307497500845) (lf 139648178307096))) (node (node (node (lf 188423) (lf 13893107776) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 53331750363153) (lf 141304359002337)) (node (node (lf 1812127763) (lf 139654889193596) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 16980353181) (lf 3244337)) (node (lf 103914654638221) (lf 103916399599773) (lf 132506789404873) (lf 3473789)) (node (lf 29139809902627) (lf 581699) (lf 8855513644349823500462) (lf 100066832859176))) (node (node (node (lf 110511187370117) (lf 17046683715) (lf 110511187370117) (lf 110511187370117)) (lf 1053944579064430763) (lf 1810629) (lf 141303419248833)) (node (lf 10537312389) (lf 34638307581975) (lf 12986944728738332016672) (lf 3547567)) (node (lf 10805829783) (lf 35738356244535) (lf 8855486620552901755048) (lf 13422878792)) (node (lf 95119098552483) (lf 113263121064070) (lf 9445818464107209818288) (lf 105564659515436))) (node (node (node (lf 95118293082253) (lf 16643981391) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 66526963769369) (lf 3195149)) (node (lf 10330320810210796666888) (lf 106115288719513) (lf 13134568226422339960868) (lf 3408215)) (node (lf 53330676293661) (lf 106115691372719) (lf 59930162339885) (lf 17046683655)) (node (lf 30239321546787) (lf 647245) (lf 141303956185305) (lf 12080144436)))) (node (node (node (node (lf 4630683653) (lf 16107618358) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 15906480269) (lf 2089087)) (node (node (lf 5435957257) (lf 136354743648356) (lf 5435957257) (lf 5435957257)) (lf 106114751783085) (lf 68725987057741) (lf 3359011)) (node (lf 50029725442067) (lf 172627486793754) (lf 66527500755017) (lf 3408249)) (node (lf 123708011454609) (lf 1441187619047604256) (lf 9298240007368015970476) (lf 100066027552796))) (node (node (node (lf 1237127) (lf 126456722931776) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 132505178579089) (lf 141304358969537)) (node (lf 29138736029715) (lf 169328347742228) (lf 53332690034775) (lf 3424565)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 128108608430249) (lf 3383707)) (node (lf 55528894275619) (lf 55530505150469) (lf 141303419363561) (lf 13892911144))) (node (node (node (lf 110512261243017) (lf 126457259802696) (lf 110512261243017) (lf 110512261243017)) (lf 11068532859376786243596) (lf 14832836757) (lf 3195139)) (node (lf 30238247673875) (lf 105015642742935) (lf 141302345490593) (lf 3227975)) (node (lf 12819095707) (lf 35738356211759) (lf 7315742763) (lf 1106006)) (node (lf 125905692565667) (lf 44535120437257) (lf 991335) (lf 13892943916))) (node (node (node (lf 918820095555379332) (lf 17047347326) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226795) (lf 15101272217) (lf 3260687)) (node (lf 10330573015638421454856) (lf 136901614297241) (lf 129757943210148) (lf 3408225)) (node (lf 53330676293649) (lf 140200686117023) (lf 132507057873069) (lf 94568200896536)) (node (lf 96218610196643) (lf 12175328519692063703106) (lf 140754200363224) (lf 123157382692916)))) (node (node (node (node (lf 13221568645) (lf 13893058618) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 778319) (lf 141304358756543)) (node (node (lf 10805715081) (lf 136354877866086) (lf 10805715081) (lf 10805715081)) (lf 132504104607919) (lf 15101305037) (lf 3424553)) (node (lf 10604478619) (lf 855787295844155546) (lf 66527500738601) (lf 3506553)) (node (lf 2885984291) (lf 106115691389089) (lf 13503584176538181550126) (lf 123155772080156))) (node (node (node (lf 22541666164741) (lf 139650862661696) (lf 22541666164741) (lf 22541666164741)) (lf 102816082665643) (lf 132506252353681) (lf 141304224751857)) (node (lf 29138736029701) (lf 103916265447589) (lf 69825498701855) (lf 3359035)) (node (lf 2214846491) (lf 139101174472861) (lf 136904835899593) (lf 11275395112)) (node (lf 29139809902597) (lf 13490495621) (lf 141303419347177) (lf 126455112319016))) (node (node (node (lf 7379454317793297612932) (lf 139651399532616) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8707709976289488486564) (lf 1777753) (lf 3350935)) (node (lf 47832447000599) (lf 101167352037526) (lf 9445746397716005126304) (lf 3539273)) (node (lf 14966841503) (lf 69823350956063) (lf 16040943787) (lf 15301927012)) (node (lf 99517145063557) (lf 128106595131529) (lf 1040471) (lf 126455380754476))) (node (node (node (lf 647215) (lf 1966166) (lf 647215) (lf 647215)) (lf 16040583343) (lf 136904298930377) (lf 3227927)) (node (lf 119307280507017) (lf 101716973658265) (lf 131407277777063) (lf 3539297)) (node (lf 123705863954589) (lf 140200551866543) (lf 139104396091621) (lf 109961363914776)) (node (lf 127005875314855) (lf 7315529805) (lf 1153058409375531192) (lf 138550545711156))))) (node (node (node (node (node (lf 1335429) (lf 109963377180726) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 14027432133) (lf 208915598770268)) (node (node (lf 1302663) (lf 126458870415456) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 6376104027) (lf 3490073)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 127558852591782) (lf 3359083)) (node (lf 106113677893785) (lf 9371810785588751483038) (lf 132507057627309) (lf 16107372568))) (node (node (node (lf 7231862348606289805445) (lf 138550948364346) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123428) (lf 1958095) (lf 140203706269886)) (node (node (lf 14027202705) (lf 17047617662) (lf 14027202705) (lf 14027202705)) (lf 132503030833297) (lf 139103322218653) (lf 3457325)) (node (lf 10478164982626875768844) (lf 103916399665325) (lf 128108608659657) (lf 3391869)) (node (lf 93469629776035) (lf 9445602264933327044768) (lf 140203907735727) (lf 139648446742556))) (node (node (node (lf 40134926082057) (lf 1966147) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 1810649) (lf 141303956250849)) (node (lf 10268876933) (lf 101167217803412) (lf 1843297) (lf 3440961)) (node (lf 6375596055) (lf 7084401006900703232156) (lf 136904835670185) (lf 12483354682)) (node (lf 55528357404677) (lf 1630279) (lf 9445818464107210014928) (lf 98967589650476))) (node (node (node (lf 42334217805837) (lf 15435874383) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 66526426882073) (lf 3522821)) (node (lf 1253401) (lf 101717107974297) (lf 1603340847951945764) (lf 3457357)) (node (lf 35736342732825) (lf 106115691405487) (lf 68726792478765) (lf 16644104312)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 13798732086665336766518) (lf 100067638165556)))) (node (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 15906480325) (lf 140754468831420)) (node (node (lf 1187857) (lf 139653010145376) (lf 1187857) (lf 1187857)) (lf 11215841098488869093392) (lf 68725987057755) (lf 3490077)) (node (lf 1269787) (lf 9150449853405299277976) (lf 66527500755045) (lf 3482023)) (node (lf 106113677861009) (lf 1441187619047604256) (lf 139104127393965) (lf 92369446043676))) (node (node (node (lf 319495) (lf 12885606464) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 12396576851988690042896) (lf 141304359002305)) (node (lf 1234000593027235859) (lf 132504104607889) (lf 139103053652125) (lf 3309873)) (node (lf 121506840682637) (lf 139100906021037) (lf 132506789404841) (lf 3506557)) (node (lf 55528088969251) (lf 1613893) (lf 9372026984762365821102) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 13422477384) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 1810581) (lf 9482770506746634698944)) (node (lf 12147990677) (lf 4228309015) (lf 12986944727638820388896) (lf 3195205)) (node (lf 12819112095) (lf 35738356244527) (lf 9150634525732254580904) (lf 1105999)) (node (lf 99517145063587) (lf 1035941177416278150) (lf 9445818464106941382832) (lf 11543273516))) (node (node (node (lf 112710479126669) (lf 16644694136) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 66526426767385) (lf 3162383)) (node (lf 84628054144109948558278664) (lf 136902151184567) (lf 130307766132933) (lf 3244381)) (node (lf 35736342700049) (lf 106115691372703) (lf 13429720636300764741676) (lf 17046757502)) (node (lf 30239724216359) (lf 745549) (lf 141303956185273) (lf 12080242740)))) (node (node (node (node (lf 78582687194285503361908741) (lf 136351656640566) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940888539839889416) (lf 8707854109071898083468) (lf 8523604031)) (node (node (lf 3288604689) (lf 138553766936676) (lf 3288604689) (lf 3288604689)) (lf 132503030849709) (lf 53332555702301) (lf 3457315)) (node (lf 50031738724379) (lf 172627285327898) (lf 66527500754985) (lf 3424633)) (node (lf 8265006124671624773776) (lf 175926222913568) (lf 9298226494919463764140) (lf 109961632350236))) (node (node (node (lf 1368199) (lf 16107700288) (lf 1368199) (lf 1368199)) (lf 58826892337187) (lf 132506252353737) (lf 141304358904033)) (node (lf 29139004465171) (lf 20669964324) (lf 69825498701915) (lf 3473717)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 136905372803301) (lf 10201653272)) (node (lf 29140078370853) (lf 11953832472922519257092) (lf 132507192074449) (lf 11274993704))) (node (node (node (lf 6198790635083801870468) (lf 16107765832) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 130304007577765) (lf 14564237461) (lf 3227907)) (node (lf 47830433718291) (lf 855785096552431766) (lf 9445746397716005191888) (lf 3408201)) (node (lf 14966579355) (lf 35738356211743) (lf 1630363545496281130) (lf 15033171975)) (node (lf 125906229436579) (lf 48933166948361) (lf 991319) (lf 11543429164))) (node (node (node (lf 918828891648401540) (lf 15033172054) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 16711885001) (lf 3293455)) (node (lf 10330573015638421438472) (lf 106115288703145) (lf 127558718357668) (lf 3440993)) (node (lf 87046200935750735069642768) (lf 105015911309487) (lf 139104127639781) (lf 98966247473176)) (node (lf 100616656707747) (lf 1925325) (lf 140754200363192) (lf 126455917625396)))) (node (node (node (node (lf 11074117765) (lf 12482953274) (lf 11074117765) (lf 11074117765)) (lf 92919941079177) (lf 909391) (lf 140203773386943)) (node (node (lf 11879456905) (lf 138553901154406) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 16980386013) (lf 3457321)) (node (lf 12483543195) (lf 103366643761306) (lf 57731139051561) (lf 3539321)) (node (lf 1306066984232058915) (lf 141300197744817) (lf 132507192090855) (lf 125354795368476))) (node (node (node (lf 40133852209157) (lf 704579) (lf 40133852209157) (lf 40133852209157)) (lf 102815948431523) (lf 8855446076609906966728) (lf 141304224751841)) (node (lf 86321931657349) (lf 103916265447573) (lf 105785658223678075989245982) (lf 3440955)) (node (lf 2214846487) (lf 103915996946589) (lf 136904835899561) (lf 11543085063)) (node (lf 55528894308389) (lf 15369609413) (lf 132507057856721) (lf 16107503656))) (node (node (node (lf 7379454317793767399558) (lf 704591) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8707655931444491223180) (lf 66526963769431) (lf 3416479)) (node (lf 84023517546408279781031942) (lf 855785096552431766) (lf 9445746397715736690848) (lf 3195211)) (node (lf 1318945) (lf 69823216705591) (lf 130857723322538) (lf 15436144742)) (node (lf 125906229469349) (lf 128107668906121) (lf 1040439) (lf 16107536428))) (node (node (node (lf 9961593105864873607174) (lf 16643981398) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 123709622395033) (lf 3277079)) (node (lf 88520954912905) (lf 136901614280873) (lf 131407143297191) (lf 3391845)) (node (lf 106113677910169) (lf 140200551866527) (lf 132507057823949) (lf 10201251864)) (node (lf 100617059360931) (lf 7315497029) (lf 2072701) (lf 139650057355316))))) (node (node (node (node (node (lf 1335431) (lf 12214460470) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 14832771277) (lf 208915598770268)) (node (node (lf 1433735) (lf 16107962464) (lf 1433735) (lf 1433735)) (lf 26941055115281) (lf 6241869851) (lf 3522841)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 1071984270166769830) (lf 3309933)) (node (lf 123705863938201) (lf 9371810785588483047582) (lf 139104127590605) (lf 136349643374616))) (node (node (node (lf 1105927) (lf 139650460008506) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 1712209) (lf 141304359002361)) (node (node (lf 7674638256168252833928) (lf 138555109113976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 16980353229) (lf 3522861)) (node (lf 121506572230805) (lf 103916399665309) (lf 128108608659625) (lf 3416479)) (node (lf 1351717) (lf 9445602263833815416992) (lf 140203773485287) (lf 94569274638376))) (node (node (node (lf 79791760533807327459983364) (lf 16643981379) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 837765199746654370) (lf 1777861) (lf 141303956250817)) (node (lf 12147957909) (lf 103366241058964) (lf 12986944728738600517664) (lf 3506497)) (node (lf 6375858207) (lf 9298023808194401632412) (lf 9150666052579048063176) (lf 12886007872)) (node (lf 55528894275589) (lf 56630687899719) (lf 9445818464107210014896) (lf 100067101294636))) (node (node (node (lf 9887797121270329483268) (lf 1966159) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 66526963769417) (lf 3547567)) (node (lf 48930482233365) (lf 136901614297269) (lf 1603338648727093284) (lf 3178833)) (node (lf 53328528777241) (lf 106115691405471) (lf 68726792429645) (lf 16912449543)) (node (lf 8412490009117514285188) (lf 8560262142083443769480) (lf 2039929) (lf 102266661453876)))) (node (node (node (node (lf 1409392645) (lf 125356540198966) (lf 1409392645) (lf 1409392645)) (lf 57727649128457) (lf 13758931085) (lf 140754468700348)) (node (node (lf 2214731785) (lf 126459138850916) (lf 2214731785) (lf 2214731785)) (lf 11215908654132681342992) (lf 53332555816989) (lf 3522845)) (node (lf 32437673631771) (lf 1531963) (lf 57731273498697) (lf 3252619)) (node (lf 123705863905425) (lf 175926223028272) (lf 9298240007368016167084) (lf 94568469331996))) (node (node (node (lf 581639) (lf 123158187999296) (lf 581639) (lf 581639)) (lf 1400875) (lf 12396644407632502292496) (lf 141304358969585)) (node (lf 1220629) (lf 8855301943827497287824) (lf 1135030266232406172) (lf 3375413)) (node (lf 121508719763613) (lf 139100906021021) (lf 136904835915977) (lf 3539325)) (node (lf 29140078338083) (lf 55530505183301) (lf 132507192107241) (lf 109962437656616))) (node (node (node (lf 110511187435657) (lf 123158724870216) (lf 110511187435657) (lf 110511187435657)) (lf 26941055131661) (lf 1613973) (lf 9482761497348356702400)) (node (lf 12147925125) (lf 105015777091751) (lf 123710025212113) (lf 3227973)) (node (lf 14966595743) (lf 35738356244511) (lf 9150666052579047833768) (lf 1695879)) (node (lf 125905424130211) (lf 126457663250566) (lf 9445818463007429755056) (lf 109962706092076))) (node (node (node (lf 95118293049477) (lf 16913129596) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 15101272265) (lf 3211535)) (node (lf 10330573015638421454868) (lf 101717107875993) (lf 130307766132901) (lf 3277151)) (node (lf 53328528744465) (lf 140200686117047) (lf 132507057873125) (lf 85772107743256)) (node (lf 56628003282983) (lf 745551) (lf 141303956054201) (lf 13893009460)))) (node (node (node (node (lf 10000343173) (lf 138550679928886) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929608) (lf 663631) (lf 1720444884026638398)) (node (node (lf 5436219409) (lf 139653278580836) (lf 5436219409) (lf 5436219409)) (lf 106114751783081) (lf 68725987057693) (lf 3178789)) (node (lf 10404368998033204142098) (lf 104466222637226) (lf 57731273269289) (lf 3449251)) (node (lf 8265006124671624741008) (lf 106115691421881) (lf 9298240007367613317292) (lf 13892812828))) (node (node (node (lf 1630343) (lf 136352327729216) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 123709085524113) (lf 141304358904001)) (node (lf 15944596496389) (lf 20669964308) (lf 69825498701911) (lf 3506485)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 132506789388489) (lf 10470088732)) (node (lf 24741763391493) (lf 13758963909) (lf 132507192074417) (lf 123156577386536))) (node (node (node (lf 7379382255801213173892) (lf 136352864600136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 130303739076749) (lf 120960776175764) (lf 3252619)) (node (lf 30238650343447) (lf 104465954168998) (lf 8302034753247350751392) (lf 3424585)) (node (lf 12819095703) (lf 69823350956087) (lf 16040960235) (lf 15033491552)) (node (lf 99517413531813) (lf 99135754527527676485877768) (lf 991287) (lf 123156845821996))) (node (node (node (lf 647185) (lf 15301640278) (lf 647185) (lf 647185)) (lf 12819226791) (lf 14564270233) (lf 3326223)) (node (lf 88520954929289) (lf 106115288703129) (lf 129757741613220) (lf 3490145)) (node (lf 88521357631641) (lf 105015911309471) (lf 130307900350637) (lf 100065759117336)) (node (lf 127004935774371) (lf 15705161932) (lf 140754200232120) (lf 16107601972)))) (node (node (node (node (lf 13221601413) (lf 126456320278586) (lf 13221601413) (lf 13221601413)) (lf 101716705222823) (lf 1712335) (lf 140754603065566)) (node (node (lf 14026940553) (lf 139653412798566) (lf 14026940553) (lf 14026940553)) (lf 132503030833321) (lf 15101304989) (lf 3522857)) (node (lf 1286173) (lf 104466155389082) (lf 66527500509225) (lf 3187075)) (node (lf 11208532131) (lf 141300197744801) (lf 140203907735787) (lf 126454307012636))) (node (node (node (lf 40134925950981) (lf 15033172035) (lf 40134925950981) (lf 40134925950981)) (lf 129204227498147) (lf 8265082710607389065360) (lf 141304224751809)) (node (lf 99516339658901) (lf 846777897163456660) (lf 140202833862815) (lf 3277119)) (node (lf 4228128799) (lf 139100905971885) (lf 136905372803273) (lf 11543830572)) (node (lf 55528088969221) (lf 13758931077) (lf 132507057856689) (lf 136350717116456))) (node (node (node (lf 1155085) (lf 1695830) (lf 1155085) (lf 1155085)) (lf 8707709976289488486540) (lf 53332287348761) (lf 3449251)) (node (lf 100615985504407) (lf 104465886920854) (lf 9445746396616225063072) (lf 3244363)) (node (lf 35736342749213) (lf 69823216705567) (lf 1941613) (lf 1966087)) (node (lf 125905424130181) (lf 8560262142083443769540) (lf 843863) (lf 136350985551916))) (node (node (node (lf 1187975) (lf 16912449622) (lf 1187975) (lf 1187975)) (lf 26941189365801) (lf 136904298930329) (lf 3408153)) (node (lf 119309428072601) (lf 136901614280857) (lf 130857454854342) (lf 3424613)) (node (lf 123705863954585) (lf 140200551833775) (lf 132507057823917) (lf 123155503644696)) (node (lf 127005338427555) (lf 5167947789) (lf 208915598770268) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22b622e846b0ef9 0x22be43a8461109d 0x22bc22e84671099 0x22c60ed8008915f) (w 0x17e2459c1a10011 0x22d63de87f705fa 0x22de29681fb0455 0x22a458c1cd1161)) (q (w 0x1aa245cc18b02f6 0x1f4146866d0e3e 0x22f639386b09177 0x1c9c38948bf8e26) (w 0x197c35948c18e4a 0x231624e860a9187 0xfcc32a870f0dbd 0x20c1c148c78002))) (q (q (w 0x199c36448c98102 0x232e2c083f68d93 0x1ad4466c70d0e01 0x1952468c4e5119f) (w 0x19ba32ac0010cae 0x403e86530e42 0x18c088810f0caf 0x1b12469c1250242)) (q (w 0x235e38a88d58e2e 0x15042fa48d98722 0x237617e85f491b7 0x2246fc2e70be9) (w 0x10ec26d48e183a2 0x238e23c85f689b7 0x1c9c39248e585e6 0x180c474c6c311cf)))) (q (q (q (w 0x23b639386c291d7 0x2372477c8e90721 0x230c39448f18a82 0x23d60b8839091e7) (w 0x238a47bc1bd0569 0x13411548f985fe 0x15fc27948fb8556 0xad247fc53511fb)) (q (w 0x6d415a49018386 0x241624b84c69207 0x196e03e865b0ced 0xb1a33bc327058d) (w 0x31c1624907819a 0x1ac4393867e9213 0x2436232884c9217 0x2235cc6670d71))) (q (q (w 0xfda487c1d503ca 0x12ac30849118b0e 0x24462ba89109227 0x1c5248ac44b09ed) (w 0x1ccc39847158e2e 0x245e48782c48e63 0xe5248cc1e30581 0x1c9c379491b8d86)) (q (w 0x247626387258e4a 0xbfc48fc4790bf1 0x1bde37c86f69243 0x17d2491c8e90729) (w 0x12ac30749258a46 0x24a629a85f2924f 0x382495c44709e9 0x24b616b82db02ae))))) (q (q (q (q (w 0xfcc33787210db9 0x243c163492f80fa 0x24ce29185f29263 0x173249ac2e70bed) (w 0xbec3df49378552 0x11dc083493985fe 0x31c22b493b818e 0x24fe19a860e927b)) (q (w 0x2237fc7170dfd 0x10d426f49418e8e 0x25161dc84f09287 0x251e18382fb0ff1) (w 0x13d2476c8ed0d15 0x1c8435049498772 0x1cfe39f80088d43 0x224a5c8bd0d85))) (q (q (w 0x1c9c351494d8eca 0x253e2ab83f68d47 0xfda4a8c5830c19 0x73416049538ae6) (w 0x1bf639386fc92ab 0x1a924abc2970115 0x256639586a58e1a 0x1ad2347c6670d1d)) (q (w 0xdac16a495b8cc2 0x257e0fa82da92bb 0x9bc4b0c14d0115 0x259637c872c92c7) (w 0x22a4aec1f912b9 0xdbc310436786ce 0x25a631f85f692cf 0x89a4b5c50d09cd)))) (q (q (q (w 0x7ce0e5829103e6 0x1caa113c4750bf1 0x2564300496d8e1a 0x67c004495984a6) (w 0x25c61b782d892df 0x180227ec4fd0c49 0x197448d49738ad2 0x25d646b83948cbb)) (q (w 0x1c624bbc8b10589 0x197435849798cc2 0x1882358c2b90cbb 0x1624305497b8b46) (w 0xcfc160497d9146 0x26060fd822892ff 0x260e206840b0c15 0x8b24c2c38105b1))) (q (q (w 0x15724c3c1d7053e 0x18bc2f94989845e 0x1a2e393868a9317 0x1ed2393c8ed0249) (w 0x74416348ed8baa 0xfda4c7c33f131b 0x7e404549918ae2 0x8ac0cf822c9327)) (q (w 0xdc41b9808a932b 0x26662a28226932f 0x13224c8c5811321 0x183a264c489090e) (w 0x25da4cdc4ab0676 0xd04307499d819a 0x26861dc8456933f 0x268e23b80c10205)))))) (q (q (q (q (q (w 0xb624d2c5690c0d 0xcbc30749a786f2 0xd941b3432f8956 0xdec1be808a86cb) (w 0xdf60ee82c486cf 0xfda4d4c6270c1d 0x12ac30885790b1a 0x198e331868c9357)) (q (w 0xc5a346c55f0c15 0x1b741f949ad86ea 0x26be316860c8dbb 0xc6211dc23b1359) (w 0x22c4d6c11906ee 0x6f4449423b8476 0x147c2f449b18ff2 0x26d646782b49367))) (q (q (w 0x9d418b49b789ce 0x26e62ab85ad04f6 0x1e624ddc7170e51 0x10e404549bd8baa) (w 0xab414d808a937f 0x27061b7897a8537 0x22a4e1c56f09e1 0x167428042998532)) (q (w 0x271e06f808a938b 0x182a4e4c59d09fd 0xf2c27f49cb8af6 0xf0427a49cd8b46) (w 0x14944a449cf83be 0x26be19a89ae93a3 0x1afa4e9c8c10c01 0x1f41b086730e12)))) (q (q (q (w 0xa9c18083a486c3 0x22fc15a46bf831a 0x5c44918600917f 0x14d432385f493ab) (w 0x14440f8821293af 0x1804474838e93b3 0x11b42f449db8696 0x277e23385e893bb)) (q (w 0x18121e2c3c50a11 0x197e359865f0e52 0x1a124f0c8d50d01 0x3bc38d89e38df2) (w 0x54408e49e58bd2 0x27a6038826293cf 0xb5a4f5c3bd09ed 0x3dc11149ed83ea))) (q (q (w 0x27be29384f281ef 0x17a24f8c11d0269 0x11fc2fb49f3917e 0x11407a49f585e6) (w 0x27e629d85f293ef 0x8624fbc16713ed 0x1bf434c49fb8072 0x1a0a4ffc4eb13fb)) (q (w 0xe42500c69d0e1a 0x1b7c1f94a0382ca 0x235646a869a8dbf 0x281610c83938726) (w 0x23c2503c63d1119 0x14842794a098c76 0x283620784f69417 0x86234dc7170d35))))) (q (q (q (q (w 0x25d42f44a0f91aa 0xb5a508c16b12eb 0x198434e4a1383f6 0x25e64bc869c8cc3) (w 0x47250ac52f0be5 0x3341614a1782aa 0x286e06382c29433 0x238a183c30711c5)) (q (w 0x242c07a4a1d860a 0x22f436a42b38566 0x19be337807c8dab 0x1a02333c6670d0d) (w 0x259434246818e2e 0x1a1e23489f68d0b 0x17fc380c96d0e01 0xa84149808a8bff))) (q (q (w 0x25b60fa892c92cb 0x1a724fbc64711b5 0x34c32b469d92b6 0x11ec2fd40d381ae) (w 0x1c0427240d78a7e 0x256e05780f48e03 0xb7a50fc28512e9 0x274c2f44a218692)) (q (w 0xb6413b89609447 0x10ac1eb496185b6 0x127c2378456944b 0x28a62ea8880944f) (w 0x2292515c5e31101 0x242c15b4a2d8c76 0x1392518c0f5145f 0x14444ec89fd93fa)))) (q (q (q (w 0x28d6124831e9467 0x28de07989e10729 0xb7a51cc2e705b1 0x11ec2f94a3b83d2) (w 0xc941634a3d8a7e 0x29062ab85cc947f 0x242e15b890b01d5 0xfca521c0b91461)) (q (w 0xbd415f46e38dc6 0x291e24b8602948b 0x12ac524c48308ad 0x293651588189497) (w 0x293e44f85e11031 0x152528c5291149 0x5e04d801701fa 0x13fa07ec2e912b9))) (q (q (w 0x14c115495d8b46 0x1b3e38786ce94a7 0x194638f86510001 0x295603581830271) (w 0x96252bc23d0349 0x92252cc1cb047a 0x26ec3014a5b8ab6 0x22a4ddc2b70d66)) (q (w 0x15a44484a5d8e8a 0x109420f85cc94bf 0xdfc1c0808a94c3 0x255e153895694c7) (w 0x299639d851f0e95 0x14563d7851510a5 0x145428f85130f75 0xd421089cc8a27))))))) (q (q (q (q (q (q (w 0x168c290850112ba 0x70c0da87b88a2b 0x299e32f82b4939b 0x29a61b6836b0115) (w 0x17342e78411129d 0xb5c06f8992929f 0x15cc2e5499385b2 0x168c2e64a6b8b3e)) (q (w 0x16142e54a6d8a56 0x17542eb880a94df 0x29ce0de87d894e3 0x180a339c7090ce5) (w 0x169c31047099182 0x19b438f86909183 0x10ec2e5469180fa 0x29de0de889094eb))) (q (q (w 0x29e63b881bd0f01 0xc5a53dc59f0c41 0x297253ec32b0482 0xd416a481b9036) (w 0xd416f4a5d8066 0x8fc0d24a7f8066 0x2a0e11e83169503 0xa5615282950115)) (q (w 0x258a27ec4fd05bd 0x1ccc35d49638142 0x1c5c39486008d77 0x96a359c6b30abe) (w 0x146c448423f847e 0x194e329800084b7 0xe92339c67300f9 0x46a542c36f0c6e)))) (q (q (q (w 0xc400b4127824e 0x296e13a8a5a802f 0x130202dc03100b5 0x108c26144c18846) (w 0x16b621285ac8987 0x16aa102c0350409 0xd410345ab884a 0x38e01980e2840f)) (q (w 0x10f2070c03301c1 0x107c221443d883e 0x10fe20f843e8887 0x17220fc41f0881) (w 0xc402b405d8062 0x156018805480af 0x35a02cc03100b1 0xac06e40d78c8a))) (q (q (w 0x10be20b842e81bb 0x11a017c02f0791 0xea41da40478052 0xf2620d84bc876b) (w 0x166a216c4170859 0x10944dc4441883a 0x34e01580d2897b 0x264a2cdca61129d)) (q (w 0x16c42d6494f85de 0x24c9c6190aae 0x199400a40018cb2 0x1966338807c802b) (w 0x1f2332c66d00f9 0x19e4056407d8cea 0x19b634a819c815b 0xfca0cec6930339))))) (q (q (q (q (w 0x1b9420143f38dc2 0x155638285548807 0x6722f2c7110bc9 0x1ccc2aa419d8e66) (w 0x19b6386866c8aab 0x1b62201c70d0805 0x1be405646718df2 0x19d638b86d6815b)) (q (w 0x1a7a33cc6cb0d4d 0x1b2c00a46938d96 0x199638f8664802b 0x1b32335c7210cd5) (w 0x1c8432946958e42 0x1a7e39086dc8ca7 0x19ea353c70f0da5 0x1bc4000467b8e1e))) (q (q (w 0x1f6378807c8003 0xba1f9c6f107e5 0xf32017c4190756 0x10841e543ab8842) (w 0xf3621083ce8797 0x221e7c27b1325 0x1d3c1fb4419806e 0x1b2e39d80088843)) (q (w 0x22366c76d0011 0x1d7400446d38e6e 0x1b663a980088daf 0x2236ec7350011) (w 0x1d5c00446e18ed2 0x1bc63b080088dcb 0x97a11dc32b0475 0x159c0e446f992a6)))) (q (q (q (w 0x194432a86970dbe 0x1e340de879c8393 0x22c08c831a8ca3 0xc8c14982a106ca) (w 0xa861bc83168527 0xc6e08c83770635 0x1dea191c379063d 0x213a1bbc46b08ce)) (q (w 0xdde1bb877f08da 0x1a5e230846d0ef9 0x1a5e34b890d0ef5 0x22b443a84650efd) (w 0x1b7423286d88e0b 0x72c0fa81a48e1b 0x186c26b470f847a 0x169c2ae461b89be))) (q (q (w 0x10ec31a84de8e23 0xcac03582588e2f 0x1c860a880e28e3f 0x1cce441851b0f6d) (w 0x1cd624b816b0241 0xb0a39bc5a709fd 0x8623a7c33505f2 0x14a42f9475d8372)) (q (w 0x3d23cec63b0eff 0x157c27248ad93c2 0x20d417c87f6921b 0x264e118865692a7) (w 0x17d24dcc285071d 0x2a1e31d8a618a52 0x240a544c1d10581 0x1f72545c6c3117a)))))) (q (q (q (q (q (w 0x94a3e9c7d31196 0x852143c28700c2 0x9e42d648cb8076 0x202a546c4ff0a0a) (w 0xb9c1604a8f8bb6 0x2a4e17385f89523 0x1f5254ac52309e5 0xfda54bc8770372)) (q (w 0x5943cd48099012 0x55c0704a9982e2 0x16aa54dc2d705b6 0x3440784a9d8aae) (w 0x7a416282db015e 0x2a7e10c8217034e 0xfda550c1b909c9 0x1c0c27347ef8fde))) (q (q (w 0x2a9628884e49547 0x2a9e1ac835b0cb1 0xada554c1b50d61 0x1a7410c465d8cba) (w 0x29ce0da8a729557 0xfda556c94b071d 0xbb42fa482b9056 0x7a406882de955f)) (q (w 0xe8c1b689649563 0x4ca559c2ed074e 0xd445014ab5823a 0x2ae64a582b4956f) (w 0xaba55dc5750c21 0x21f2157c0890102 0x740f34abd8bb6 0x2b0623d89f8957f)))) (q (q (q (w 0x344561c3491471 0x7840e886e0958b 0x78415f4ac78fc2 0x2b2e2c486109593) (w 0x22923d9c7b307ed 0x20d2566c62d0c86 0x2b3e566883b0c52 0x2b46141834d071d)) (q (w 0x2b4e0b0834f0721 0x105e20b841b0995 0x221a2c4c5891121 0x223256ac62b0c52) (w 0x2b5656a88a50c82 0x3ca56bc2e10585 0x85256cc02b0052 0xd444dc4adb808a))) (q (q (w 0x2b7e0b5839095bb 0xb0251dc3491475 0x6b42724ae185c2 0x2b962eb87e495c7) (w 0x2b9e3ee857b0fb1 0xfda2c4c5830b11 0x15ec2c38ae990d2 0x160c2c68ae895d7)) (q (w 0x20ac2c0883495d3 0x21be43783f695db 0xe42577c36f05ad 0x235c1c74af182c2) (w 0x1cf43e6892e95e7 0x75439f4af58fa2 0xf5a57bc1e503c6 0xcf43ee4af9808a))))) (q (q (q (q (w 0x5b41ca4afb8f42 0x20fc497416d8516 0x211449747558eaa 0xfcc3834afd8ebe) (w 0x1ab414743f38ada 0x169c312407d80fa 0x15b606e80f2851f 0x1ab629582010a01)) (q (w 0xe3a350c6a10cdd 0xe42383c28306b2 0x1c1c497816106b6 0x2bfe2cf861e82c3) (w 0xd3c1c8813b0625 0x4f40a284c68277 0x2c060358138828b 0x27520b0c16d02c1))) (q (q (w 0x21843aa4b03850a 0xdbc31983a28eab 0x19d4394486185da 0x2c1e17382c4960b) (w 0x191421a847b09bd 0x2c2e13c82049613 0x2a82586c50509fe 0xcf45484b0f8ad2)) (q (w 0x69c1084b1183c6 0x2bc16d8b0703d2 0x3cc07a80d10423 0x23cc15a4b1385ce) (w 0x1cac3004b158c02 0x2c3c2b48b17919a 0x2c6e49186069633 0x29ee31a837914f5)))) (q (q (q (w 0x29ba58ec0c7147d 0x19a2537c2a50866 0x11ac02383b50d2a 0x195a023c3d5001a) (w 0xb6a06ac0d901aa 0x158c550466985ca 0xb6410189c68d2b 0x271e1758a6905ae)) (q (w 0x3d258fc0b9056d 0x137a01dc03b016e 0xfa2590c49b0862 0x19ac3374b23886a) (w 0x484092814100ce 0x2c9617685f68283 0x17cc294853f0755 0xaac14c43ab8c8a))) (q (q (w 0x9c40d182488533 0xe5400588ac8557 0x1882005c0bb0d62 0xe42358c27704f2) (w 0x19a0b1c35502c6 0x119c508400f801e 0x22b6507839480cf 0x17da507c8d5042d)) (q (w 0x18242fb4b278c4e 0x3ca304c2e70586 0x147402282191402 0x2ca6362838c9403) (w 0x18821bec2fd06f9 0x59c0774b2b8c4e 0x2cbe171896c965b 0x17ca598c1d51291)))))))) (q (q (q (q (q (q (q (w 0x11c42fb4b3388ea 0x2cde0a784c2966b 0x141259cc4710be5 0x1bf42724b3b83d2) (w 0x2cfe4fe8218967b 0x28525a0c1710729 0x53c2604b4388ea 0x2d1e4a582b6968b)) (q (w 0x13025a4c5310be9 0x28bc0774b4b82b6 0x2d363588382945f 0x1a1a552c1bd1549) (w 0x111c2784b4f8172 0x207c2ef881c96a3 0x2cce29f8b3296a7 0xe525a9c52916a5))) (q (q (w 0x155c5a84b5582e6 0x25fa5abc4ff151a 0x2d1c47a497f83ae 0x25964b283a096b3) (w 0x21841b7863302f2 0x80416f486185da 0x2b861988ae096b7 0xd825aec6331439)) (q (w 0x13925afc4b70972 0x2d8658381a70bfe 0x39c32a8aa70721 0x6ec0d582b70166) (w 0x1b2435c816d056a 0x14c428340e78e5e 0x24160b389048a0f 0x2d8e1c889e101e5)))) (q (q (q (w 0x180a40fc5df103d 0x176c413491d923a 0x2d9640e88210c5e 0xd661ac835b125d) (w 0x2c5e0de8b1709d5 0x17d25b3c5350be9 0x2dae1788b698a7a 0x6240bc8a6912c9)) (q (w 0x2db62db896692cb 0x194c5b7c0b3056d 0x257440f4b718cde 0x2dce45e82b4903f) (w 0x1d1440e83cb103d 0x20845a98b651666 0x207e17888da8e8b 0x2d4e05c81650565))) (q (q (w 0x1d1441385db1039 0x259c27d82d68e8b 0xa2c5aa481d86de 0x2d5629185f8904f) (w 0x58c1a98173125d 0x2a525b2c38f072a 0x123436f4b758abe 0x180c300840116ef)) (q (w 0x2dee246860296f3 0x23c25bec53d0bf1 0x18bc2fa4b7f8c5e 0x2e0e47386009703) (w 0x2cca5c2c0c108ad 0x14fc4c54b878c5e 0x2e2605780ea9317 0x17ca5c5c33d120d))))) (q (q (q (q (w 0x166c5844b8d8c62 0x6c02a809b013a 0x191421a83df07ce 0x14a44ae43e788f6) (w 0x7b40f586568b37 0x195e2a08b8083d7 0xa342b2c5650c01 0x180c24684930dc6)) (q (w 0xd5432d86650d52 0xa7c2e346a986a6 0x187c0ad86209613 0x14844ae4b8f8b46) (w 0x29b45c789be9723 0x2e4e2bf8944937f 0x27a20bcc1790115 0x6240bc49e9853e))) (q (q (w 0x12b42c0861082f3 0x2e5e29084f0972b 0x25ea0d9c1b30ca9 0xbbc16b497b8c52) (w 0x3445104b9983f6 0x25c0a386589443 0x2e6e13384cd098e 0x14025cec6290c15)) (q (w 0xbbc4c04b9f8b46 0x13942af88c49303 0x2e8e24886029743 0x26ea5d2c70112e5) (w 0x188a5d3c4970172 0x37c16e462d8c5a 0xa5c534808b05bb 0xb6a153c301054e)))) (q (q (q (w 0x12d42634ba983f6 0xf2c4ae44b5891e 0x2eb62b086009757 0x250a11fc573047d) (w 0x754160494388de 0x28362098a0c975f 0x2ec613982770349 0x2ece022846901e9)) (q (w 0x24424c8c86d1321 0x14c42fc491190da 0x2ede0118008976b 0x14123cbc79707ed) (w 0x77e0ef81cf0832 0x24b25dcc4971239 0x141401b83cb0902 0x24b629885f903f6))) (q (q (w 0x8a6112809d0451 0x3d25ddc59d0a11 0x115a5dec0bb007a 0x3825dfc0c108ee) (w 0x5c45d9415182a2 0x3b634280ec9783 0x108e21284230c3d 0x2292212c647110d)) (q (w 0x18825e1c6330c8e 0x17d25e2c3710b4a 0x8d42aa4bc78c4e 0x191c43d42358ca6) (w 0x18bc41a4555905a 0x20e25e4cbc31076 0x228a5e5c8350c76 0x2f2e5e586470c7e)))))) (q (q (q (q (q (w 0x22925e6c33315ad 0x1b325e7c8a30c4e 0x13ca5e8c1cd03b6 0x1c943034bd38abe) (w 0x59c24b8725899a 0x115622a84f497ab 0xb6a5ebc0cf0011 0x1c925ecc033006a)) (q (w 0x187a392c49702d6 0x76c3704bdb8982 0xcfc3064bdd839a 0xe841b8817897bf) (w 0xde43104179874e 0xb6c0ab82d697c3 0xebc1d888c697c7 0x2f965d68b78918f))) (q (q (w 0xf2a5f3c8e70c0d 0xf2c5ab4be9806e 0x7ec29385048797 0x2fae28784e496af) (w 0xfda5f6c66701dd 0x71c2734bef90e6 0x157c3034bf18762 0x36c22f8b2c97e7)) (q (w 0x2fd62bc860c965b 0x84a5fbc1db0589 0x1a7415a4bf98d26 0x254631d89508d3b) (w 0x208a5fdc1a3040d 0xdc1e648238e8a 0x2ff643683f6879b 0x2baa2c4c58915cd)))) (q (q (q (w 0x15e45744ae78aea 0x2bae2bd8b9695d3 0x28f23e9cae90fa5 0xbc44964a3d8c8a) (w 0x2f1631b8bc4972f 0xeaa5dac2f11769 0x14fc1f343ab806e 0x27a62c289e887cf)) (q (w 0x77a4b6c00712d9 0x2f644b041df8a4e 0x2bf64338afc92c3 0x352430c33710c1) (w 0xb40f540d58056 0x259619b896483d7 0x231a5afc41b16bd 0x17045b648c78752))) (q (q (w 0x2db620b8b9a8b83 0x163e2c783f50b2d 0x165e01a80370a05 0x402597c007165d) (w 0xc7a5cdc301009a 0x15041844bff8ab2 0x1572600c5f30bee 0x90612085730b3a)) (q (w 0x300e2c2857310dd 0x173c1f4827d13f5 0x2a94273855f075a 0x14440de8661119a) (w 0x1d7628e875c93f7 0x188a52bc1cb14ad 0x11bc30d4c058692 0x1a440ba4c07893e))))) (q (q (q (q (w 0x6ec0d5865482eb 0x19242388b248d23 0x302e29f82269813 0x159c606c48d125d) (w 0x303e5d686010c06 0x30462b384930c0d 0x22543dc80e70c05 0x1e0443188410eb2)) (q (w 0x1d662888b1881cf 0x376339867d01b9 0x13da33ec56f09e5 0x174440a48418ade) (w 0x304e0f282c690c7 0x98a60ac0451009 0x754163406f80de 0x230c394897284c7))) (q (q (w 0x30660f18b8a982f 0x306e2e684090b8d 0x288e2b4851b1445 0x289260ec8bd056d) (w 0x18bc4484a258086 0x18d44504c1f912e 0x308e45488891843 0x309630684110c1d)) (q (w 0x23da613c2fd1691 0x2fa24a5c38f1296 0x2aac15c4c298902 0x1e143fb8855008a) (w 0x224428e88549557 0x2aae3de8aab1857 0x2262616c293070d 0x30be3de88910a22)))) (q (q (q (w 0xfda616c26f1859 0x7445c54c318b16 0x97c2c286f89867 0x157413d83868df3) (w 0xfdc18e857302a6 0x191c31786f900e2 0x10f261ac23d0656 0x29c12f843d8812)) (q (w 0xcac1cf836500d6 0x21ec2ef8898873f 0x30e62f187aa986f 0x141461b4c3b8f6a) (w 0xd9c38f819f187b 0x1c61a839f0c9a 0x2fa4002805b047a 0xcac4d5439f8bea))) (q (q (w 0x1be421e80a69357 0xe6c1b2806b04be 0x1c195839f0612 0x16c4d58c33047a) (w 0x2fa461e405b800a 0x1ac38f86f9033e 0x16c18d83750116 0x16e11e80070656)) (q (w 0xc7418dc1530115 0x72c38f805703e6 0x1c002832b00b6 0x2ec418d4057847a) (w 0xcac0e5871f063a 0x157202dc23d000e 0xe1c5d8827b04ae 0xd9c18e81530476))))))) (q (q (q (q (q (q (w 0x1c403583f706ca 0x7ce11e80070656 0x9ee25e8be90a11 0x21ec18dc5e31025) (w 0x152c13d8379073f 0x96437c84ef033e 0xcac02b805b04be 0x20ba02bc1f3047a)) (q (w 0x220c3db87f31296 0x22444a58bc880b7 0x11142fb87bd0fee 0x15dc309829d0612) (w 0xfdc616808b052a 0x4e409884a902a6 0x7cc1a48c330656 0xa4c137896304fa))) (q (q (w 0x10f611e800700ae 0xc7225ec5771861 0x2152277c23d0656 0x1a043de87851782) (w 0x20b238fc38f0d8a 0x1c7c02d4c318636 0x30cc21e80af1862 0x8f4149827d0692)) (q (w 0xa54137808b053a 0x12f402b84ef02a6 0x80413d405b800e 0x17d416781a4887b) (w 0xa84326843d0a96 0xcac12a84bd00b6 0xa7411e82931356 0x54c14a826f0116)))) (q (q (q (w 0x16e02b800709de 0x10f643d85db1149 0x30cc1c78ab90fed 0x54c14a827d0692) (w 0x69c02b800709de 0x7cc11e805b04c2 0x54c14a88350656 0x1c02b829309de)) (q (w 0x162c4f54057847a 0x15c541405b83a6 0xa5437c40578656 0xc740a981f3000e) (w 0x1c7e11e832b062e 0x1c3c14e83671859 0x8f4195800714b2 0xb44390470f83e6))) (q (q (w 0x22c04e81030216 0xb460a9896304de 0x17cc2fc83050c99 0xc1623c827b0a96) (w 0x122c3fb8a671145 0x67c182836714aa 0x9642af84bd034e 0x1c7c38782d104be)) (q (w 0xc5c18e81f302a6 0xcac02b80c108f2 0x26ac619823d000e 0xf5c36a82b880af) (w 0x135c09c8427015e 0x1e1445c8463008a 0x6f440982f306ea 0x224444c85dd078e))))) (q (q (q (q (w 0x22943fb885510f6 0x2e342fc84c30f7a 0x127c238854b185e 0x9640cf827a85a3) (w 0x22a13dc23d04be 0x258c13784d7014a 0x54c00384c304f6 0x9ee11e8317063a)) (q (w 0x4e406083690611 0xdec1bc85f71172 0xc1624f84710c62 0xd9e0e984bd04c1) (w 0x127c182827b05a1 0xc740a98c330e3e 0x11c418b81f306ce 0xcac003823d00ae))) (q (q (w 0xa745d8808a80af 0x54c02b81cb14b2 0x1c18b831d03e6 0x69202bc23d0656) (w 0x26640e58a59043e 0x268c184427b847a 0x4e2168c2cf0e42 0xf84182c44f0896)) (q (w 0xb44113852f079a 0xa4c045809d014a 0x9645d881a512c6 0xc740a98c33000e) (w 0x8f418b81f304f6 0x9ee195805708ea 0xfa41f0852f0799 0x274052830505a3)))) (q (q (q (w 0x11d44b1826f0116 0x1b562ee8812860b 0x21ea387c5db10f5 0x127c26b49a38bbe) (w 0x1c7e38f8c3689af 0x14bc5a183cf0a01 0x54c182825f0e3e 0x7cc13d819f063a)) (q (w 0x1c11e832b062e 0x175c450405780ae 0x175c409425f9026 0x1ef453b87f684f7) (w 0xf3e14a87bc860b 0xcac11e86f90f79 0xf3c08c84ee93d7 0x295a1e7c00713d6))) (q (q (w 0x7cc54141f783ee 0xcac54141f38656 0x6f44fe821293d7 0x20da4fec8910a36) (w 0x1fdc4fe88931296 0x157c2778153052a 0x964130827d0526 0x8f41b381e9033e)) (q (w 0x15c619832b000e 0x1c7c0fb81f3079e 0x228a12cc9eb0692 0x13bc0a982951356) (w 0xe1a130c00713d6 0x2aaa1c3c30d1536 0x1c441fb8415076e 0x2bc0608127070e)))))) (q (q (q (q (q (w 0x49e0a981a5034e 0x122c41a88eb071d 0x9841a481270272 0x54c0458295014a) (w 0x9544b1826f09de 0x1c1b3827d0526 0x7cc02b8c330656 0x9640d289eb03ee)) (q (w 0x9ea093c23d0e3e 0x22842e888a50542 0x7cc09386f900ae 0x15202bc32b047a) (w 0x176c3f8409d813a 0x223c0de87f4824f 0x3ae4f080ea83e7 0x25ca0fbca330eed))) (q (q (w 0x2fa212ac38f11d2 0x9862828259844e 0x2a92137c2f512a9 0xb02149c1bd136a) (w 0x176c42f436785f2 0x5ac24b8b1a870f 0x13be4da84e4879f 0xb8c16046f98386)) (q (w 0xa04144866e8e3f 0x18bc21148e98d3e 0x2aba1c3c38710e6 0xe1c43444238c8e) (w 0x21a610382de870f 0x217a439c1e90a11 0xe1e1c3886d0baa 0x291242fc0cd1799)))) (q (q (q (w 0x764037486d83ae 0x19de066867680df 0xb0a475c2851681 0xd2c56f494b8652) (w 0x26ae17282c292c7 0x23924dac2e50589 0x59c52149eb8c5e 0x246e5b9891a93fb)) (q (w 0x2a6a52bc1a30409 0xbfc2fb4a77833e 0x31c17f8916954b 0x2aae1a08926922f) (w 0x17a255cc0bf1355 0x47c08d4af395e6 0x2f3635c88f69763 0x2250dc2f71435))) (q (q (w 0x2ae2616c2c5039a 0x18f42fb4ab98682 0x17e2618c47f185f 0x150444c4c3585e2) (w 0x6ac5b84c3d9136 0x5b4383835b0376 0x1ae436488f5056a 0x12ac25387968377)) (q (w 0x114059856c8e0f 0x19ec373842d1766 0x185455386650996 0x2b6420b88f506b6) (w 0x230c4f186f70d8a 0x176c2ee82b50d6e 0xd6e145828302e2 0x185426383f90995))))) (q (q (q (q (w 0x230c37b86c511ea 0xfe60b882b50d6e 0x15b63d184ab114d 0x26821adc3f906b5) (w 0xfe6426887708ea 0x185640b84ab0f25 0xd6e0b8835b1235 0x1cba33dc57f1415)) (q (w 0x1f443e6873d0376 0x282c2af857f0c02 0x21ec0ddc1b5034e 0x176c2ec887710f2) (w 0x224a39ec35b037a 0x226c3ef88a10cf6 0x2a542c4887e8cf7 0x19ec43b88790e7a))) (q (q (w 0x69c2ed85d90ba2 0xd6e1ad81b5037a 0x16243f0857f1145 0x13c422783f88cf7) (w 0x1804301855f0916 0x6ec15a88c30e52 0x184c49985230c9a 0x116c26283890bb6)) (q (w 0x13842fe835b08d2 0x6ee2ed85d910f2 0x180c0738bcd0e5d 0x21da073c5fd0412) (w 0x5821fcc2b5037a 0x2eb441e875110ba 0x230c362872910ee 0x39c249848d07f2)))) (q (q (q (w 0xd6c2ed80e50376 0x39e2ed85d110fa 0x21e443f879d10f5 0xd6c22d80e710fa) (w 0x39e2e885d90bb6 0x39c0b0c5db10e9 0x6ee34e821881cf 0x17cc1adc6450e1d)) (q (w 0x1c3a073c0e708e2 0x290a073c0e70a52 0x39c43c43f982ca 0x4e2073c5db0bb2) (w 0x39c43e444f8316 0x2aba073c5db0ba2 0x1a76405887b0a52 0x2dd22fdc53f0bf5))) (q (q (w 0x1774547473d834e 0x1f3633082148f2f 0x176c41649a18d6a 0x155434e88789487) (w 0x176c2ee85d91486 0x25403e40e781ce 0x1f607880f5027a 0x176c2e880e710f9)) (q (w 0x39e2ed87b4812b 0x176443c8b97012a 0x2ff204ac7970bb6 0xeb4525413d894e) (w 0x176c04a887c8d3b 0xe1c1fb40958ba2 0x32c1df845687ef 0x292e08e8130877f))))))))) (q (q (q (q (q (q (q (q (w 0x2fba547c2f11499 0x2a9e612860d0af2 0x2dd640085e31059 0x216a516c0951459) (w 0x116c51880451686 0x229261fc0b9012a 0x1e940b28c3f0f3a 0x2545168aa70686)) (q (w 0x2a9e2ef8880945b 0x1f0c5168c3f913e 0x1162516c0951076 0x2d7c3538143005e) (w 0x1ca41c88be506c2 0x230c36186eb0506 0x6f415a8b731236 0x5c422f8b93112e))) (q (q (w 0x212c3b5888d0c9a 0x254455883b10e2 0x135a017c3d109f2 0xbc0c584370986) (w 0x17b42f780951102 0xb243e18081011a 0x1db411d830f145a 0x3941588309012a)) (q (w 0xef45f7402f870e 0x9062bf84f10482 0xe44079814306c1 0x1b0c33f84598506) (w 0x225c0de8b731236 0x5c4234824109af 0x21c43b5888d0c9a 0x11418780951076)))) (q (q (q (w 0x1a9e32288a48483 0x234017885b0482 0xb243e1876d0476 0x28b407282b10612) (w 0xbe1c385ed012a 0x1aec394813b181d 0x230c36182830516 0xad45b9891b0d5e)) (q (w 0x21c4425876b037a 0x1b32120c171012a 0x13c454a83c103a6 0x193412088970afe) (w 0x254455883b111a 0xbc41186a70bda 0x25451687c30bce 0x74e1c388b8805f))) (q (q (w 0xd92045c3870115 0xe1c11d4365870e 0xa6e1c3829a8477 0xa52375c38712c1) (w 0xe1c4a74295870e 0x253e1c389969173 0x29a24b0c38714c5 0xe1c14c4997870e)) (q (w 0x271e1c389c68533 0x2182531c3871565 0xe1c4df4861870e 0x25961c38964937f) (w 0x15a153c387054d 0xe1c0bc4057870e 0x12f61c384bc82f3 0x30fa1c3c38712ad))))) (q (q (q (q (w 0x2232017c095005e 0x230c3228729148e 0x1e9405c82b7114a 0x25451688ab005e) (w 0xf2c2bf84f0805f 0x2d0c2918933088e 0x8ec04684d70797 0x1db4438876b061e)) (q (w 0x11a402281710592 0x2544468b4310b6 0x9041e5889689af 0x1db42f384d71046) (w 0x25461f8095111a 0x11c452885f28797 0xf2c26bcc3f012a 0x22321e5c0951076))) (q (q (w 0x230c3948a4709ae 0xf2c3d280b9056e 0x1f0c51688ab005e 0x25407282b10612) (w 0xf2e1768a4c805f 0x25451544d7812a 0xbc176881912af 0xbe04a8a8f012a)) (q (w 0x5c4353c6a71119 0x6d441d82851236 0xbc3f187c309ae 0x135e04a8a8f012a) (w 0x6d414281711235 0x20ea515c0950f86 0x1f8c04a8a2b0796 0x2545478095005e)))) (q (q (q (w 0x225c4e588a48797 0x157c2f9850b1542 0x23344628471093a 0xbc3f189030d6a) (w 0x135c04a83cb111a 0x114560885a9457 0x28b65878219112e 0xa14516850b1671)) (q (w 0x233440c82ed1076 0x1ad445589570cc2 0x1f0c0da89031456 0x135c1e5888d151e) (w 0xbe04a802f0fc6 0x115c1e5c3bd07ed 0x251442a8bb3015e 0x124c24683f30aa2))) (q (q (w 0x1804301855f0916 0xa145e78867108a 0x278c3628729072a 0x13840b886b71186) (w 0x69c5e989d489af 0x1a140794551856a 0x17942af80d90c02 0x17962f384f9152a)) (q (w 0x1d7c0008b71186e 0xa0c1458867108a 0x215402284690aa2 0x69c0d589491146) (w 0xadc15a80bb0166 0x17bc313809509ae 0xb24017862f0bda 0x117c43d44d782e2)))))) (q (q (q (q (q (w 0x51c21684cb0aa3 0x2eb434f8afd0dd2 0x12344338845183e 0xe4430182830926) (w 0x1b14394816d072a 0x25435b88c30dee 0x189c31781711146 0xc1415a45ed805e)) (q (w 0x2eb449745ef8562 0x12340a18845183e 0x105c07982830926 0xe541c8860315b2) (w 0x1ca4022846902da 0x17b44f186f70d8a 0x228c2f786b71186 0x189c04a817109ae))) (q (q (w 0x39415883090c5e 0x18bc443802f0c66 0x18bc3de802f0c62 0x135e04a8bc9005e) (w 0x17b640285e31099 0x21ea25ec4bd09e5 0x18bc1cf46858bc6 0x135c178802f12af)) (q (w 0x20342f1887489af 0x28b649585f29457 0x13b622b84ed0c15 0x13b438385751229) (w 0x273453987a689db 0x249e1a18926922b 0x21fa4e6c1a71255 0x2a62528c89d0bbe)))) (q (q (q (w 0x29a630588c50956 0x28b651685f109d9 0x194648a89270ca1 0x28aa516c1a7145a) (w 0x177c4054a2b88e2 0x131c245897c94e7 0x215414284690fba 0x5c429a89f90f7a)) (q (w 0x504008812492fb 0x1e8430580b90916 0x139c493855f07fa 0x224418287dd09ca) (w 0x4615888670ebe 0x182c0a0c4a707ed 0xff62f9859f0b5e 0x1ef4142816d0021))) (q (q (w 0x188c258897d07fa 0xe441a482671656 0x1bdc46686c5072a 0x1adc35a88c30cc6) (w 0x17cc285802f02e2 0x13b4328401189ae 0xad405780b9034e 0x135c2f98011056e)) (q (w 0x1ef414285888023 0x131c24589cb0c16 0xe441a486230962 0x230c37b86c5072a) (w 0x28b2276c4e10d6e 0xadc15a80af0172 0x5c426b802f09da 0x30ac27244ed88b6))))) (q (q (q (q (w 0x16263de8891060a 0x198e3ea85df0fb5 0x1ebc4becbeb0f75 0x245433182850f72) (w 0x157c2c4895d0b06 0x12c4263848b0c16 0xe541c883490c46 0x230c37b88cd0d8a)) (q (w 0x2fa415886b70d6a 0xad405c86508b13 0x13b42c48651856e 0x4422d85f108ea) (w 0x460b884d7005e 0x13b62f9852914a1 0x2fa42ef895d1139 0x2ccc27685f110fe))) (q (q (w 0x24cc61b44ed9146 0xc145d045898a6a 0x1eda4fcc8871122 0x1c1c331861b050a) (w 0x29a42de85710b06 0xe441c7815d02ca 0x1e741fe8b2b0692 0x230c46686c513f2)) (q (w 0x17cc2c4850b0d6a 0xac42f985890ca2 0x22121fec02f09ae 0x221c43a85df12ba) (w 0x17c4238847517d2 0xbc276801107fa 0x178444c401189ae 0x300429883fd9026)))) (q (q (q (w 0x114427844ed8be6 0x20442f188788c37 0x1c1e2f08a728ca3 0xe7c383895d0ca1) (w 0x17c423a8be90f3b 0xac400882f109da 0xe2426b802f01ca 0x21dc2ef888e8023)) (q (w 0x28b62ef887493f3 0x177c3da4a69910a 0x249c3ee4a738f76 0x6ec5a982850f42) (w 0xe042604a8f808a 0x30ac5474ab38c3e 0xac43de830510aa 0x14742888852951f))) (q (q (w 0x1ebc28787ba9583 0x2e45d94ac19582 0x21da5afc8530f3e 0x2f6a5c9c80f0bc6) (w 0x21e25d0c5a3171e 0x246a5e9c85308c6 0x1cf60b889d50e7a 0x162626b85890be5)) (q (w 0x35406581990de1 0x2bc5a980f10f42 0x122c43d845708c6 0x2fc42738603075a) (w 0x2334394828b0506 0x1ad446181bb13c6 0x215415a80450d6e 0x211444887bd060a))))))) (q (q (q (q (q (q (w 0xac4294852f10ce 0x135c2f9850b0022 0x177c42640f18b12 0x28844854bdb90a6) (w 0x2624188490b8722 0xde44b088230842 0x1c5c26f85b50c42 0x242c0ae838b1642)) (q (w 0x6ec10a8a6903d2 0x2bc5ed80451782 0x180c1d6848b08ae 0x1b14394855f09ce) (w 0x1aec4f18661119a 0x1adc35a88c311a2 0x27e40de82b50d5e 0x4401785e70a16))) (q (q (w 0x135c59985890be6 0xc240788c3714e6 0x3c61c480e50562 0x1e7a1c5c46310f5) (w 0x13b22c4c7990bbe 0x39415880f105e2 0xfca078c38909ae 0x124c246866d0aa6)) (q (w 0x3cc300860301aa 0x1ad446189e30e52 0x28c405d82b50d6e 0x42f2865887e7) (w 0xfcc0d381ab0d22 0xa2c142828303d2 0x254270873d0a0a 0x5c451880b30176)))) (q (q (q (w 0x3642468afc8003 0x159c2b080f30c06 0x36614582830e52 0x246c46188d10cfe) (w 0xc1461585ef16e6 0x5c402280011122 0x1ef4443887b10aa 0x257443388450ebe)) (q (w 0xac418482c917d2 0xfca0d5c38901ca 0xa2c14282830416 0x21e44e681711236) (w 0x11428b884310ca 0x28ea1f9c4e108b6 0x3cc10a839101a2 0x230c4f186610d8a))) (q (q (w 0x11415a86b70d6a 0x6d447e866289db 0xc241f984ed034e 0x30dc1c480e50562) (w 0x29a40b88a7317b6 0x17c423884750356 0xbc00880f108b6 0x13b60a18c0c87e7)) (q (w 0x139c1c886030752 0x158456c80f3082e 0x233436287290ace 0xa2c14189e30dee) (w 0x1adc35a88c311a2 0x2b040de82b51236 0x1140b883f313f2 0x6ac5398bdb14d2))))) (q (q (q (q (w 0x17c422d8011005e 0x46078847508e2 0x2fa400882f10f39 0xbc07885f108ea) (w 0x20a417685ec8023 0x1ed41768c3881e3 0xbb45c941ab8f5a 0xbb41cf43f39062)) (q (w 0x17cc0088529106a 0x177c41944d789ae 0x1c1c32845b5905a 0x17b62da82ed0bcb) (w 0x17b2336c4a71055 0x20d226bc01109ae 0x67c495473d85da 0x14145c8873d161a))) (q (q (w 0x17b42f8847517d2 0x198459d82148e7b 0x14740de82b50d6a 0xbc022873d07e6) (w 0x11d45f480f10356 0x4426b85ed0be2 0xbc41818b74805f 0x6ea008c011005e)) (q (w 0xa4a017c1b5050a 0x67c10240f18d1a 0xfce00882268357 0xfcc297853f186d) (w 0x135e0a8831887e7 0x17b631386311115 0x17b62f68a071155 0x17c6455863b179d)))) (q (q (q (w 0x18bc5e7468d812a 0x1162346c0950d1a 0x246c361867f0516 0x225c0de824116e6) (w 0x212c3b581710002 0x2542ef889f10e2 0x4412c88811792 0x216c23480450592)) (q (w 0x14a461f4241812a 0x1f0c04a8241114a 0x90634683f3012a 0x30ac2f783051341) (w 0x98402281e90002 0x21ec42a88450ebe 0xb241588c3710ce 0x4412c85f908b6))) (q (q (w 0x90431783f30f7a 0x604a8bc90d1a 0x3440f4834905a9 0x1b1407982150722) (w 0x1ad446189e30cc2 0x148c2f783050d6e 0x21540228469186e 0x5c428580110562)) (q (w 0x2540008bc90f7a 0x6120862f07e6 0x90600080950d4d 0x9863178631110d) (w 0x2934000c0010482 0x41cf4241812a 0x227a000c2410c5e 0x4444085df125a)))))) (q (q (q (q (q (w 0x30da120c0950002 0x40088657125a 0x50c07942418482 0x293432b839e8287) (w 0x9040008011012a 0x23444f180d88003 0x228c35b88c3115a 0x215454782b5008a)) (q (w 0x1ef443d83051122 0x5c422d850b0562 0x14c429489250a5e 0x4400085f70bea) (w 0x45b38c3681b3 0xe42120c0d90022 0x180c5d6841709da 0x139c1d483af14a2))) (q (q (w 0x1ca44938ad901e6 0x278c37b88cd0d8a 0x230c14582830cc6 0x6ec01786b70d6a) (w 0x6f45a98589056a 0x29cc5ed89f9008a 0x17dc22d85f50a16 0x9040b880110002)) (q (w 0x1f4a120c3f301b2 0x116630683f38ae2 0x90446d80d9186d 0x221a06cc0110002) (w 0x17d42948241966a 0x13b606c80110002 0x13b42f7cb3514d1 0x36606c80110002)))) (q (q (q (w 0x13b6297852910a9 0x14a4346c0951149 0x1a9e00080110bea 0x4400084ed0be9) (w 0x20c440e8b9289db 0x12ac5a787a08e7b 0x2334272855f0c16 0xad435b86b513c6)) (q (w 0x20743d5479d837a 0x1e743da87ad0bc6 0x1a36285868d0e7a 0x2e41d083370f41) (w 0xe7c3ee807d06de 0x228c587883510ce 0x233410a802d04ca 0x1ad413e89e30cc2))) (q (q (w 0x6f415a81bb0d6e 0x1a9c39e87bd008a 0x2494276868d0a16 0x116c06c85310a52) (w 0x4400085f50bee 0x9964b28a6280fb 0x13b603e80d90b69 0x17dc346c47517b5)) (q (w 0x1a9e03e80110002 0x1144fe899b0b11 0x42fb845b14e6 0x1a9c276807d0022) (w 0x1a9e358820689db 0x13b439ec8db186d 0x13b603e80110002 0x6d43318a5d10c1))))) (q (q (q (q (w 0xdbc1d0827d0376 0x30dc4eb89f88f3b 0x240c35a88cd161e 0x16243ce83370cc6) (w 0x17d4285804513fa 0x42fb868d08b6 0x294406c85b50022 0x179404a8c3f09da)) (q (w 0x1cf453944ed80fa 0x44000807d09da 0x13b659a888c80fb 0x28ac59a881d105d) (w 0x17d427680d90bee 0x254008800100fa 0x44000807d0bde 0x462d2808a8003))) (q (q (w 0x403eca291151 0x24444a240d9812a 0x9f459444ed8a4a 0x165c15a89bf1186) (w 0x168c295834906fe 0x1626450862912f6 0x16222cbc57917f9 0x226c40a84ed1362)) (q (w 0x21f40b885df0bc6 0x415888371112 0xee4575887a8b13 0x6f428d89f28bdf) (w 0x17bc39ec8770d1b 0x174c2ea870510f2 0x162606c80e50b12 0x16243cec8ed0f7d)))) (q (q (q (w 0x2e4445045898002 0x210e000881d97d2 0x1f7a430c6291395 0x22843148927005e) (w 0x26c428e8b530f46 0x11423488431126 0xac441b888910ae 0x2e4443d48658002)) (q (w 0x2152481cbe911fb 0x1754481490b8a3e 0x139a488c8651207 0x224418287a10d3a) (w 0x21545e080af0172 0x1c7438986670dfa 0x4158825b0bd2 0x214234ec0e506ee))) (q (q (w 0x23644d9468d8d1a 0x1a744bd83490d1a 0x1a36072837702e2 0x1a7641a857115d9) (w 0x21942ea868d1059 0x1a3606c85891222 0x18a4493802f0fad 0x1145a9879b110e)) (q (w 0x20bc4278733037a 0xddc488868d1106 0x162406c80e510ca 0x1f7c1a18aca8d1b) (w 0x27f401787a30ada 0x226c02284690a2e 0x441b888910ae 0x12ac5af402f8bfa)))))))) (q (q (q (q (q (q (q (w 0x18a438e89cb0cce 0x22140b888991366 0x174c1bb88531066 0x162406c80e5005e) (w 0x18a4078402f8d1a 0x11a45a9856d1142 0x226c44989b1008a 0xac441b888910ae)) (q (w 0x26ca078c5fd0002 0xddc42981f3117e 0x1a3401780f10ba6 0x162406c80e50562) (w 0x2c52017c0010f3a 0x27444a281a70abe 0x177c43e40f18a4a 0x3c42b6c89b03e7))) (q (q (w 0xeec06584568b13 0x15c265894d08b6 0x51c3748823085a 0x1e8c497869f0276) (w 0x2eb42458493091a 0x1ca43ef8603148e 0xa1414183910d76 0x1bcc35788c30516)) (q (w 0x2dcc15a891b0d86 0xf442c488931362 0x1d8c423886b0562 0x210c065c1710002) (w 0x441b80d90ada 0x7a416a88148d1b 0x8541a482cd01a2 0x19fc34c839101e6)))) (q (q (q (w 0x26c428e8b730d86 0x114234868d1126 0x229c0b880cb10ae 0xac418688371112) (w 0xbe01780e50002 0x3c448d82850cf5 0x14944e88945034e 0x17542e9887909c2)) (q (w 0x174c43c81711206 0x175406c882d0baa 0x32e01785d510ea 0x21fa166c3bb08ad) (w 0x11ac39e467b8baa 0x14ac4ae468d8baa 0x175434688748dd3 0x43ce80cb005e))) (q (q (w 0x23144c888a0805f 0x168c29585c48197 0x36431580ca8d1b 0x2a6a399c001005e) (w 0x5c4a148438402 0xfe43d1849f144e 0x11bc1dc8b230072 0x14542b643f98002)) (q (w 0x14dc1fc45158002 0x2544508c230a2a 0x20dc01784c501b2 0x5c1f443f98002) (w 0x122c1d6894308ae 0x1a342af860509d2 0x1efc28585111136 0x15b200bc43508de))))) (q (q (q (q (w 0x5c272855f0d1a 0xf141eb44e9886a 0x7a42af85cb084e 0x6ec10a84e504fa) (w 0x15b4022851d0b46 0x228406c84e910ae 0x131404a88931846 0x198435b8671005e)) (q (w 0x230c39486b5119a 0x1efc1fc89b1056a 0x439988a70562 0x215c231887c8377) (w 0x29b400c809c878b 0xfa41ef83cd13a2 0x2761dc84350a6e 0xfe622d80e5078a))) (q (q (w 0x233439484e90789 0x26c415a86b51186 0x228461183f91126 0x131406c82b1012a) (w 0x1ccc45387bf005e 0x2720ddc1bb0002 0x21e204ec87b08de 0x13ba1e2cbe911fa)) (q (w 0x157c1fcc1bd0a36 0x21e404e868d10ee 0x175443d84350c6a 0x175443d409d8ba6) (w 0x21dc5e6871c89d3 0x174c42683c51366 0x364072809d0baa 0x1a3228ac1bb005e)))) (q (q (q (w 0x21e443d8537886a 0x6ec072809c8ce3 0x175442680d9005e 0x1ed40dd851508da) (w 0x2702017c1bb0baa 0x6ee450809d8c6e 0x178c40a85df1136 0x12a41df446d90fa)) (q (w 0x22a4236802e877f 0x182a04ac001012a 0xfda236c4a70b0e 0x3c41e245158b3e) (w 0x27443d47338ba6 0x214204ec5d514e2 0xfda432c51f0a36 0x11b623688c50aea))) (q (q (w 0x21e22bac5a707ed 0x2542ea85d3013a 0x21f2017c02f01b2 0x22fe40a80958bc6) (w 0x2e7a47ec0011141 0x7ec47e89038a5a 0x177c2f1889b102a 0x6000802f10fa)) (q (w 0x36247ec3cb09e9 0xde416f40018002 0x7ec481887a9223 0x175406c802f14e2) (w 0x17542e988790002 0x175443c40018002 0x3662b6802f8ba6 0x14222b6cc171201)))))) (q (q (q (q (q (w 0x25ec43d49038b4e 0x14b42d18502925b 0x1df24b2cbe910f6 0x266e3c589898bb6) (w 0x21e24d0c00105e6 0x27062ec88798bb6 0x44cd49cd987e 0x8ee52a823a93f3)) (q (w 0x27e24fec63b0879 0x19344d08529123e 0x27e24fec9cd13fa 0x20ea4fec9fd11ca) (w 0x176c43f483b9486 0x22941ad89fc940f 0x11fc2fb89fd0c8a 0xd6e4fe89a113f2))) (q (q (w 0xd6c4d0cabd1151 0x2ed4614850486b7 0x27f61778ba893f3 0x2932510c5dd0eed) (w 0x20c2214a298f2e 0x17642ee88108887 0xd6c5144a2b949e 0xbcc5d0878486b7)) (q (w 0x28ee00086270bea 0x247a521c0010f09 0x1892527ca4305e6 0x60c0854a518982) (w 0x2976027808a94ab 0x22a52ac04f14a9 0xb5c16c820301be 0x1882531cbd912c2)))) (q (q (q (w 0x18bc5b38501059e 0x1acc3464a698b46 0x29e45f483d9056a 0x17cc179895d0f12) (w 0x18bc51d80011702 0xf661ad8a4f14d2 0x180c3d0848b1709 0xeb44618729148e)) (q (w 0x224418289b7056a 0x142c44382b1179e 0x184c2f585290a46 0xf642948a4306b6) (w 0xf642948a4311ca 0x1df42ef8782860b 0xf644f58c3687b3 0x20c0ca46b38002))) (q (q (w 0xd6c18286b2832b 0x28f45f4895c860b 0x18c44728a430a52 0xf62359c35b060a) (w 0x18c400086b311ca 0x1e12182c35b060a 0x2d2400086b38c5e 0x14c44fc49eb85e2)) (q (w 0x30da4f5c9eb03f6 0x22e24fcc9eb0c5e 0xc1a51dcbd912c2 0x44f583d913f2) (w 0x2282182c35b060a 0x126c22b43078c52 0x245fe83cb018a 0x1414327820108e6))))) (q (q (q (q (w 0x16245f487371722 0x43c3876506b6 0xc1c18288a701b2 0x8ea39bc30506b6) (w 0x5cc48d423b8656 0x2b4409d865b0516 0x1b8c060823b1046 0x15a4245848d0fbe)) (q (w 0x2eb430187a30ace 0x1ca409dca470c02 0x1abc46186bb0d8a 0xc1c45382b51846) (w 0x184c15888931362 0x1d943b1884710d6 0x18920b9c0010f0e 0x1484450423b859e))) (q (q (w 0x1efc06c81730e6e 0x5ce1ad8305106e 0x13b606c84ed1039 0x13b445385891039) (w 0x2e8445044ed81b2 0x22222c4c0d9098a 0x4ea065c5890196 0x1d943b1884710d6)) (q (w 0x1abc35d80010f0e 0xad446187290d8a 0x5c48685368277 0xa5453a8960802f) (w 0x157c2d18b8f0c42 0x147458784e50fbe 0x1efc3b2801710ae 0x230c39486b5119a)))) (q (q (q (w 0x228409d8889056a 0x224c4d880cb114e 0xac406c817309da 0xc1441b87bf06b6) (w 0x29605285c6802f 0x28ea065c4ab1709 0x27f406c413b85de 0x13b614c88b682e7)) (q (w 0x37c09d804d1142 0x364177876502e6 0xc1400b80010f0e 0x178c3be401786b6) (w 0x255c5a141738eee 0x166c1cf43058bca 0xc162f2830517d2 0x16260b58923148d))) (q (q (w 0xc1600b830506b5 0x2ff21adc1830115 0x2ff22f2c57d0ade 0x1f7c2c286af8ae6) (w 0x1cde2968b088dc7 0x5e00b8305117d 0x1552182c1611119 0x5c1c48bc30bb6)) (q (w 0x28a4472899a8aab 0x2abc0b9481d8002 0x14a43c241738002 0x20745ae800102e6) (w 0xf6600083d902e7 0xf640b98b5d1399 0x22a0b9c0170aaa 0x26821ecc18d02fa))))))) (q (q (q (q (q (q (w 0xa9c115455582e6 0x6ec2aa481d83f6 0x5cc45f8173002e 0x6ee0fd82a6802f) (w 0x5e0b9801701b1 0x5ce2ea85d11101 0x43be42a7802e 0x21fa2aac0170baa)) (q (w 0x174c1e285ef01e2 0x3c600b82a70baa 0x5ac1c883491259 0xeb436280cb0f32) (w 0x175415a89b71186 0x6f400b851b054e 0x122c5df88ae8197 0x291c30185e90f32))) (q (q (w 0x22f41d687290e26 0x21fc15a89b71186 0x146c2ea88750196 0x175443b81bd002e) (w 0x20b40788555002e 0x11b2065c0170baa 0x3c606582a70c56 0x157c07883f910ed)) (q (w 0x18ac00b85d5118a 0xa9a078c0cb054e 0xfe600b85d50e66 0x21341ea88730429) (w 0x157c2f4867117d2 0x168c31a86610e26 0x21ec35a88bd11a2 0x146c0de82b5136e)))) (q (q (q (w 0x17542e983f910ee 0x175443f8017054e 0x32e06580f1002e 0x1df42e984770789) (w 0x32c00b85d50002 0x32c22d873d054e 0x4e2065c0170baa 0x27415340f180da)) (q (w 0x1ed204ec0170196 0x5c2ea809d1732 0x9f455682b48197 0x14cc4c0822b034e) (w 0x8ae0fd82ef00a6 0x5c2ea80cb0ef9 0x8ac4b240cb8002 0xa9c41680cb0692))) (q (q (w 0x1ed40fd80010efa 0x2bbc00b85d5013a 0x1df43da82ef03f6 0xa9c00b85d50002) (w 0x36400b8a71013a 0x1ff2000c0170bce 0x1e6200bc001024e 0x176c426409d8bb6)) (q (w 0x1932115c85b0197 0xb9c54985f70a52 0x7340ed894c854f 0x3fc0c186ea878b) (w 0x80c1ba82de81ff 0xdd44d6808a86eb 0xfe61428aa887ab 0x17d2236c05f12b1))))) (q (q (q (q (w 0x5ac5dc45338c76 0x7540f2894c8aab 0x19c6061894c8bdf 0x534080801900b1) (w 0x16043f747338102 0x235c2f4473d8ae2 0x3e607c80fe8fdf 0x1b4a07fc6a10471)) (q (w 0x1ccc162423995be 0x1b4e14283948d43 0x81a399c4b70aa9 0x21ce16f831704e2) (w 0x22be16f81a3062d 0xfda468c03114b9 0xa14508490d8ae2 0x21ce45788729237))) (q (q (w 0x2fea047c08f02e9 0x2a2c1c7417584e2 0x11e443e48af850a 0xd6e0bb835a9247) (w 0xb62496c5811219 0x76c36c495785de 0x76c4a04959839a 0x6541c24965839a)) (q (w 0xa740454195829a 0x72e0e582230522 0x291a14ec5410a65 0x1444587498191ce) (w 0x26c62b783f69337 0x224dbc3250fc1 0x27e61e089eb83aa 0x20c08583db00b1)))) (q (q (q (w 0x2f8c16b8385032a 0x115c0118009033e 0x31c304894b058a 0x2ae41798bd91526) (w 0x656062894c80b3 0xf6e3c885550ff5 0x1fda304c54110f5 0x247e177891f0a82)) (q (w 0x41c16280331161 0x31c6164107818e 0xbbc08380490062 0xd5c1a887fe8063) (w 0x13fc0cf8b0a820f 0x145c42b47ff8a0a 0xf0a289c5131136 0x23bc301401f803e))) (q (q (w 0x27f60f082c69297 0x1d251dc1e11299 0x2d1c1c840758102 0x290e31d8928947b) (w 0x46a527c0c31591 0x125c4a5411b82a6 0x30cc51d415382d6 0x28ee3ef894b9716)) (q (w 0x46e18b811b0639 0xad218ec33f12a1 0x106c30b4a5d835e 0x13e41e6441d883a) (w 0x29ce2b88bee94d3 0x27420f5c04303d5 0x15a432f4a75921e 0x23a45b2465f9202)))))) (q (q (q (q (q (w 0x243430648e982c6 0x30d253cc63b172a 0x161c3084a8b8a8a 0x2aa617382c2951f) (w 0x1d7253cc34114f1 0xb8c4bf4aad850a 0x2ae617182c292ff 0x2a445ec80211165)) (q (w 0x2a3a459caa905ce 0x22cc18b4a8f895a 0x942459c7450652 0xfec2664ac1845e) (w 0x11428f821887f7 0xae01580dc9593 0x238206ec3251231 0xcf416082c30042))) (q (q (w 0x205c17187c091c3 0x2b2e0ea84f29233 0x1e9c0f081d10d95 0x7340ed873e8d97) (w 0x1b2e36581cd83ae 0x1f224dbc329136d 0x26de4db8825067e 0x79c2a5802305a1)) (q (w 0x2bb61e287be85a3 0x2bbe0ea81e50de1 0x2c260f081d11299 0x1832585c04d0215) (w 0x12843054b159322 0xf400a8aa29643 0x1bc200ac063038a 0xb041618baf0042)))) (q (q (q (w 0x1b2c160403d864e 0x716022821680c7 0x28fa10bc3a909c5 0x6fc32a46cb83c2) (w 0x11ec1d583e69547 0x30942ac88088757 0xd2408383170c1a 0x27864f08ab6820f)) (q (w 0x2a2a55bc2e7185d 0xa40474a8b88f6 0x23e55880f28053 0xe52148c2910115) (w 0x9c452b416982d2 0x7e207801e84e3 0x21b2207c5831805 0xcd4137486d8662))) (q (q (w 0x144e104851284df 0x14da52bc18d1735 0x1c0e545378c6a 0x2076174881c8397) (w 0x520abc1570d41 0xb442a440158762 0x5605b801485a3 0x1a861a483511165)) (q (w 0x2ea2459c1d7147d 0xb8c5094ab185c6 0x30c0f282c49647 0x2ca63228b348187) (w 0x13c24fac64513e9 0x16c62d8859d0796 0xa9a59dc58f0ab9 0x27d42ed89cd1246))))) (q (q (q (q (w 0x1c3c4d082a78c26 0x184c1c485fd1312 0x27d62388ab69247 0x26241c482a71145) (w 0x11e402c49239246 0x184c1c489231862 0x182a491c9890412 0x248c4d04ab79322)) (q (w 0xa9c3de49238c26 0xe242fe84790062 0x162153c9891246 0x11e401887c113ea) (w 0x248c3098389054e 0x16630989a11312 0x1e5a12ac28504a9 0x177440a405980b2))) (q (q (w 0xb9c17f8a20854f 0x262632289289247 0x248c3c382e5054d 0x52c070405980b2) (w 0x2aec54783f69247 0x2a3e322877e9443 0x16455dc613002d 0xfe01f81ea80b3)) (q (w 0x3fe142828b01fd 0x5a20f5c9890fed 0x38c08141698516 0x23f633e88fc968f) (w 0x3d25a7c0010ff1 0xc94057882313c2 0x1640b28a91160e 0x2d4e2b48ba493c3)))) (q (q (q (w 0x2c5a581c5691605 0x2c5e28e83af0ace 0x2eb45d1856706b1 0x344561815286b3) (w 0x11a423188749587 0x239c1ac860096bf 0x28dc079828b0cfe 0x2b0c1acc16516c6)) (q (w 0x21740228b5f10ea 0x21ec1738b290ea2 0x235410a4ac38fe2 0xb6c1a481e90722) (w 0x2a3a5afc2e71472 0x12dc1ed4a8f88e2 0x1fdc3fa8a8f0fe6 0xb43e6868287b7))) (q (q (w 0x2d7c068835901e6 0xb60b2851d008a 0x1f6c06788430e7d 0x69c0dc89e1160e) (w 0xd66173805901ca 0x219c2aa8b290ea9 0x1e41f583ef07e2 0xb4141828b0836)) (q (w 0xf6c1738359115a 0x14740228ac308c6 0xb602c8165023e 0x2ca42318733107d) (w 0x1fac422883d05ce 0x952016c059005a 0xcf441187d506a2 0x1e641738a19064e)))))))))) (q (q (q (w 0x176401685db0fe2 0x1bc2016c0cb0f2e 0x2e5c0734255819e 0xb601685d910f2) (w 0x28621acc5410be5 0xb43cb43db864e 0xb42ed8876805b 0x1a0e06786e0805b)) (q (w 0x28f2016c02d140d 0x173a399c1650172 0x401647558b0a 0x1e84173803c805b) (w 0x2dbc348403d8fee 0x283c1ca4691856a 0xf43ee8165050a 0x21523e6c2e701ba))) (q (q (w 0x1f3602c87cd008a 0x69c3408b89160d 0x26e41428a050d8a 0xf43ee804502ca) (w 0xb5c068834910aa 0x1ef43e681e905b6 0xb9c54980dd0a16 0x1fdc02c84711312)) (w 0xf601684711312 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(5,26598766346968594762637317),(7,9887797121270665052173),(8,9408924976504311513222),(10,31435797881070761627820037),(11,2080948),(15,125357748953229),(20,237708063293524588113074257929),(21,212949262803023434589264822288),(22,76171514141201020090253377),(23,1884281),(24,972878136974057625),(29,84628054184646193965113349),(30,343046002641712170039000064773520825524276),(31,1582208708279871308746537518120969),(35,36573585112554985096347657),(42,756688309946753156),(43,102815948365981),(44,69827041959960),(45,125907840114851),(46,900812294652559497),(49,846777897162473512),(51,36573843402999164513419293),(55,71333560125763489614766213),(58,918828892655034500),(62,17047683198),(69,95668115996806),(71,693303852728149318016837033992),(74,16643981367),(78,10470023196),(82,77380144857966264442298513),(86,1932058535269662739),(97,1031425481885556869),(101,13422813256),(105,1582191373794443236556237485244420),(106,1764762774112797123438590556241924),(107,1121528813467541688),(108,2031846),(110,1031427131354554541),(112,10604445847),(113,12215107735),(115,11275329576),(117,11842953824254979899400),(118,115153431089379335219609608),(120,66498484090639526938181777),(123,455615133428830169469295992983),(124,977381735259152537),(126,869295345141883030),(127,17613853133046236291952358486117171206),(131,633901771609000822713975562294),(141,103366643761308),(147,12080635956),(157,1148518521636069520),(158,1139547060871864440),(160,16980459741),(161,84628054283725385901481992),(162,12986944727638819987479),(168,10403119255),(169,563003284097843229),(171,495233748711255771530059260052),(176,15033426016),(177,1441205211435032607),(180,1441187617638162449),(182,1441187617638129681),(185,2080889),(186,126455314186407),(188,633902376256405123706953900166),(202,1116981778298609784),(206,1860009738398629923),(213,819750800968704165),(217,982954919004746136508650536964),(221,69822587350213336656715910),(226,89464347903039054343880729),(228,11419197076555677939049360733958707010131013451780),(229,55616971036922052972101768),(230,99517145063468),(233,1013405584475791494),(239,1040457419346722981),(245,9187509996731579662388),(249,16643981415),(251,3691774914281344386526094347763736),(258,819750800968704162),(259,1035923583082487970),(264,49186486619650446055040655561557450760),(267,1603340847951945795),(275,136904768561336),(276,8560118005452542083217),(277,17047289928),(282,68629366541749970632949400311722721284),(284,96720043016884332018540606),(285,9408911456361392824487),(287,72846451448269549845381283),(288,1153058409912139872),(298,131953543364757),(300,136904768544952),(301,1080989263015518249),(303,16644964534),(304,141304358969440),(305,1031427680908894356),(306,5192913411011999348847916925296774),(311,1139516820744904867),(312,100067035119783),(317,16107618425),(323,90673421170501635002310673),(327,1148547113099706558),(328,6530926617748053295238),(329,486445391383273513),(330,1085464828586475654),(332,1085464828318040198),(333,1085473624947933318),(334,1139547611097137321),(336,1148521271623344298),(339,136351656697976),(341,128654404575399),(343,1080969475564830879),(345,26598323548540835505274888),(358,990910678767403141),(360,326709790674996935387105156864494510817416),(366,7010591510957521100953),(386,17047486560),(387,1157565308947333240),(397,16107618391),(398,1139547611097112749),(401,1148520721598988442),(407,140754468429981),(428,1153058409979510953),(429,783714856385847430),(432,2555776747748960717202868393869318),(434,869299743993495686),(435,1121502422705283236),(442,1040434330542137494),(443,1008916277895307353),(446,1121522213444722836),(451,869292046204256390),(453,131947368620057),(457,1337604827618082848),(463,1966262),(469,9187564039926101377176),(474,1459208065542299652),(479,118761014403205),(482,1116992224732946552),(484,12913288357382577635358),(485,15705350341),(486,1884359),(487,4612172460517820334109),(490,571985124563274103195517976710),(492,869290396399902854),(493,102816686710941),(499,75264524615074624495222936),(505,139104396091436),(507,1917132),(508,2398315445104255696916),(509,106389493953195183352422432),(510,16108011702),(513,128452353245149422426816524),(519,132507057365116),(523,1585320401054588960),(524,13355991172),(526,210015244378174),(527,1080978823225868432),(528,15705145479),(529,1121528813937238199),(530,1157562008465842272),(534,1513254010118275088),(535,1513262256791060496),(542,2081008),(543,1008921229187940496),(544,1648386740300070958),(545,1080987069898653871),(551,68010194767478374821666956),(554,1044961022195302549),(556,1153060609002537004),(566,5202544838116364361764),(602,106390158035981287140098077),(606,127558718169252),(608,15034212510),(609,17047478430),(612,12986944727088527310875),(619,855787295844008087),(621,77380144799411771899379857),(628,1966201),(630,596756921190862108112477814918),(631,486445941139087396),(638,77077544396103195135762582),(643,9187550532425552830630),(649,1117019164847710249),(650,140203907735756),(665,1139547611097530552),(667,9408924974859943682249),(680,131947905622041),(682,4612122919274195460125),(690,208915598762029),(694,68726255165485),(698,140203773452492),(708,563003284097728541),(711,1135039063399366828),(715,9335169524310440517752),(717,1148554810352263366),(725,1080995317913796782),(726,1144046262788374702),(728,9482711952804116488421),(730,15436611648),(736,9408924973208125759665),(754,1117025214645706872),(758,1157562001888608352),(759,1117018613817319544),(760,1157564758922084476),(765,9445854494552153989304),(767,196271215050844),(772,136904835407958),(778,995395581528948764),(781,1062977070777999577),(790,1148557008100139198),(808,15436529766),(809,14499438098204019703812),(810,14647012050793696116740),(811,1148554810351878313),(812,14610172612439680614406),(813,15089787958356128956422),(814,292763116058705940),(815,563005484932964397),(816,3481897),(817,15436447788),(818,14351918195407746891782),(819,3547417),(820,824258248752439446),(821,3219725),(822,1139539363417817152),(823,14462598659850004201478),(824,9150400301163202388088),(825,14794640053176776130566),(826,3449161),(827,102816485245085),(828,3547437),(829,16912449657),(830,1085496718383685796),(832,3449113),(833,1135006622772535420),(834,1966135),(835,84628386370159656615223316),(837,3416349),(838,77380661380311127124738249),(839,3547421),(840,119997251088368065889640454),(841,3547433),(842,13134563722822712401961),(843,109961364316249),(845,3449129),(846,139104127287360),(847,14499618272979467206722),(848,76473745393432248791343167),(849,3416365),(850,3481901),(851,9445881510099382755490),(852,4237311745022750506392440503135045280143114246),(854,8892402627246401446051),(855,9150670558375953408120),(856,140754602549415),(857,1157565308678111256),(860,3547445),(861,3383611),(863,9445602264932320223377),(868,3547457),(869,842272647731642501),(870,139648849444990),(871,3252549),(873,1441187617906696224),(874,16107618431),(875,126454709911654),(876,10872717398),(878,89070643478552),(879,14610298737421724516418),(880,138549337817212),(881,1117025214644813868),(882,123156175028320),(884,1148550411634417862),(885,828762947555868816),(888,16107454596),(891,3514721),(892,486445941139087405),(894,3416421),(895,3449189),(896,1715930838636208164),(898,123155503849561),(899,1491047),(900,25301065820),(902,729666711377092697),(903,1966207),(904,1148547663124029610),(906,3449209),(907,77077913344507014825640081),(911,846777347407683748),(912,12215083159),(914,37782916796574630708518941),(915,11843224044081382588428),(920,3383679),(921,292768064196550681),(922,85838345315541998721253396),(923,77380144857966264374894761),(926,1139543212782157876),(927,94568872706092),(930,16711630906),(935,1139547607875887252),(938,77380144830929271703077037),(940,563006585048506409),(942,89464237222574612355031048),(959,1153058409979633880),(971,1491071),(974,16644374568),(985,128656552034344),(1001,139104127631404),(1015,176479737282648),(1023,8560329690579020873893),(1028,128656552149046),(1037,837765198806908986),(1038,574474000815766656490729963654),(1039,1153058409979240617),(1041,12483231802),(1043,1441205211434917905),(1045,128656552230976),(1053,17047224384),(1056,1085496718182088868),(1057,1040432681274597528),(1071,106115154485405),(1072,1148557009375502556),(1073,136351656697910),(1074,1026930674324283433),(1076,69520245214843587771252886),(1078,869294245496037524),(1079,138554170245244),(1081,69520245237368733740368022),(1110,31434469602905265302405128),(1111,292768064196681769),(1112,99517145063558),(1113,842272647731814548),(1114,9187559540175770386472),(1115,72846303856306410151551112),(1116,7010586999660439797894),(1117,193133457167108237248782532614),(1118,3416373),(1119,16644489336),(1120,1153061708111863998),(1121,3449141),(1122,140754468831457),(1123,2150185509078721673959301611405318),(1124,864796144299327633),(1125,89464347758918368374235141),(1126,3481957),(1127,2924853),(1128,905319193217540233),(1129,25942680003081725013854013281011702741382419578886),(1130,2629929),(1131,3088705),(1132,207262304419872),(1133,1153058409979248809),(1134,1153058409375244457),(1135,1153058409375260853),(1136,828761848849604742),(1137,140754199969945),(1138,140754199961753),(1139,3416445),(1140,435579043897361967706576557386363226660870),(1141,11806353092075116109849),(1142,11275280424),(1143,209461327675424),(1144,1153058409979224233),(1145,3121461),(1146,1441205211435089945),(1147,169331569106985),(1148,140754199945369),(1149,72846340749786860318040209),(1150,132506722279588),(1151,1121528813735747748),(1152,169331569106989),(1153,1148547113099509926),(1154,106390084249006641569308697),(1155,103366241058973),(1156,101167217803417),(1157,1080973869852729385),(1158,139104396091596),(1159,125906229436550),(1160,1148520721598955670),(1161,139104060145821),(1162,1026915284315185189),(1163,1121522213444591750),(1164,9297992278594801811496),(1165,299612925157436709688140177437),(1166,4612122919274464084000),(1167,9187302806406554656820),(1168,136904768397465),(1169,10805772439),(1170,1153058409308528824),(1171,140754468315293),(1172,1153058409979617496),(1173,127558718529700),(1174,16980517101),(1175,2150158270771006118235229424582662),(1176,1031427680908771462),(1177,1153058409308528856),(1178,1153058408301519029),(1179,77380144857964063808299177),(1180,833265447134494760),(1181,7416419879478747119752),(1182,990910678432129177),(1183,1153060607593291957),(1184,105563988983872),(1185,9445818456959310438560),(1186,129757943210185),(1187,833258850064728116),(1188,127558718398628),(1189,1116992225001316472),(1190,136350314561656),(1191,1148524020670529670),(1192,1139547611097170093),(1193,1121528261026250804),(1194,846777897163497635),(1195,855784545856987286),(1196,99517145063510),(1197,10330847766002486419464),(1198,1148550411701772486),(1199,828762948092846230),(1200,1148522920622030982),(1201,11806353092076055748637),(1202,864790645600198720),(1203,1153061708312879287),(1204,1139547609419489464),(1205,13134626772667739963428),(1206,828762948092846232),(1207,91820294979716),(1208,1148524020201087126),(1209,208915598712877),(1210,4464580488581832114208),(1211,828761848581095558),(1212,3088681),(1213,1148557009375518910),(1214,881482827404411049962123886628),(1215,1139511323186798761),(1216,229256563793949),(1217,140754468577477),(1218,1148519072331456662),(1219,72846340749793457857699976),(1220,1121528813736173784),(1221,1148554810352140489),(1222,846776247359135892),(1223,1139510223138218132),(1224,1139547061341757560),(1225,106179065807071620372715647736749119029252),(1226,8560118009301034098824),(1227,869299743725060230),(1228,136902688047273),(1229,13134644787066249257001),(1230,828761848581169286),(1231,1153060607593193629),(1232,17047683192),(1233,1966183),(1234,1711436584656273453),(1235,1148520721666203798),(1236,1148557009912299708),(1237,846777347407552660),(1238,846779546565075101),(1239,1148557009039663285),(1240,132507057823948),(1241,1693419986250965033),(1242,824258248618221716),(1243,851279843697311788),(1244,1441187619047579689),(1245,68725651185684),(1246,10469974044),(1247,633902378027486218912896761990),(1248,1884287),(1249,1085496718383685828),(1250,1085496718383702182),(1251,8523265057397478129798),(1252,1085496718383702214),(1253,1153060609002873052),(1254,2080998),(1255,127558718136453),(1256,127008962584740),(1257,25301065836),(1258,4612172460517820334105),(1259,1121528813735911608),(1260,89464311135655545251635236),(1261,4612172442925231693872),(1262,1693419987324706841),(1263,1693419987324903497),(1264,338951647215202804645303489572969178701832),(1265,3514649),(1266,36573843362444225194147860),(1267,12483518615),(1268,72845344643623477736407197),(1269,1031423831544217732),(1270,855785096552456355),(1271,1062976521021759652),(1272,66497856892333821625868436),(1273,544992735422488612),(1274,1139547610023387317),(1275,1121528811319918761),(1276,1031432628711235718),(1277,578522563950095689143619753083571020406825),(1278,846776247359012997),(1279,10957852425724612870180),(1280,2048741269480400219812491260272662),(1281,1441187619047448601),(1283,16912474236),(1284,1139547611097112745),(1285,1085497268072390820),(1286,125907840041101),(1288,36573843403007410850627613),(1289,1040435979876753577),(1290,1153058409308422345),(1291,14966800539),(1292,103366442524829),(1293,106115490029721),(1294,140754200043673),(1295,36573843362462368478339104),(1296,1139536614571606173),(1297,4612231009513542885417),(1298,812120101421584147896101838865),(1299,1013420430231576724),(1300,2080950),(1301,17047535798),(1302,15033229408),(1303,3246865665346995666964),(1304,3246865665346995650568),(1305,32644797613767974040444964),(1306,70729171052472615723876506),(1307,26598766324441800062976008),(1308,1121500773102297238),(1309,1116992223927271468),(1311,842272647731773588),(1312,77380144853462115059105968),(1313,1139547611097506008),(1314,7121289988698977632404),(1315,208915598680093),(1316,74961665948353913049776276),(1317,56826376431345803499569292),(1318,17047142526),(1319,6936804533563640979589),(1320,1148548761897123998),(1321,70125113957525223174881433),(1322,65289410679056260041703569),(1323,7121204404911619604625),(1324,56826413396899792099238028),(1325,131403183644834),(1326,169328347815971),(1327,1080989263283986477),(1328,1153058409979633848),(1329,9408879910273145839760),(1330,900812293511520361),(1331,563009333223661604),(1332,1630311),(1333,77380661380310575825158317),(1334,77380661380308376802107568),(1335,9445818464105129156753),(1336,1491065),(1337,9372085532657234575486),(1338,1040457421494329478),(1339,828762947824410776),(1340,1139547611097112733),(1341,9408924974309784903863),(1342,1058450378587480221),(1343,12752183431),(1344,1058441031329284259),(1345,855787295844180131),(1346,77077913200372033326022816),(1347,1139547611097522360),(1348,846777897163530403),(1349,1121520015763759273),(1350,9372026982013452738758),(1351,136905372786913),(1352,1121499673590669476),(1353,1121523865061089461),(1354,1121526065091354788),(1355,1026915278812160037),(1356,1008892082800304153),(1357,101167352037528),(1358,1080995318115123374),(1359,402940849146660120630203632305690672046088),(1360,13134568226422339772457),(1361,982954919004692093314195931142),(1362,1153058408301502617),(1363,17046683751),(1364,1121499673590669460),(1365,140754468380829),(1366,89464237222583958203867144),(1367,1153058409375342775),(1368,1040432131384615062),(1369,9445881514501187559607),(1370,66497782988262836897218700),(1371,9445872512800632045688),(1372,846777347407683732),(1373,1474687),(1374,16644038776),(1375,8412490009117514285197),(1376,11068816619138860818468),(1378,1121496924676415511),(1379,1135006622973657132),(1380,89464975092337560468619289),(1381,1062977070777671843),(1382,141304224292990),(1383,141304223744064),(1384,1441187618846269481),(1385,1441187618846138393),(1386,141304223744096),(1387,869298094457921684),(1388,1261056276323049479),(1389,89464347903035205851840537),(1390,11806488200064876781609),(1391,1441205211435089949),(1392,869295345544568996),(1393,13134568226422339739683),(1394,100067638714420),(1395,16980484325),(1396,16980484269),(1397,1139543212379906244),(1398,1116992224464142376),(1399,131956764745893),(1400,1441187619047464985),(1401,4464580488581832228912),(1402,425883413369146834369548369936),(1403,125906229436460),(1404,812120101089506725772310945817),(1405,1080967826564808732),(1406,72539460291987127899766800),(1407,1153061708514549982),(1408,66497856833787026402869393),(1409,37782658542144952042070041),(1410,3121481),(1411,1121496924677243028),(1412,1116992225001382008),(1413,65288783422205408773832849),(1414,8560329690579020873890),(1415,13134644787616005070889),(1416,9187509973639486611613),(1417,402940850465016744866971733904069310488584),(1418,9445872512800631783544),(1419,4612140924325849374761),(1420,563007134804320297),(1421,4612172457769041264672),(1422,842272647731773593),(1423,169328347684889),(1424,1153060608667295949),(1425,1040435979809628329),(1426,1153058408301600951),(1427,1148557009912266936),(1429,1148557009912447166),(1430,84628386433217747979804692),(1431,824258248953847960),(1432,1044961021121700003),(1433,140754200436937),(1434,140754200305848),(1435,17047478433),(1436,140754200363233),(1437,76171182144862937823936682),(1438,1878060425221546020),(1439,32644834507252272699047944),(1440,1441205211434975257),(1441,140754200355017),(1442,15034212513),(1443,65288709594695617777664136),(1444,1153058409308160169),(1445,15034212543),(1446,633902376219525147458331271326),(1447,16644472952),(1448,129757943210201),(1449,563007134804320292),(1450,1121523316177961144),(1451,1040457421293019305),(1452,3578961118363849531412),(1453,1040435979809480854),(1454,140204444229785),(1456,5050773132072998521560600861778012),(1459,1153058409979617464),(1460,1153058409173942441),(1461,1153058409173934249),(1462,8032705742153564118512365650313222),(1463,169328347652115),(1464,419240837358325359305714266051415610802180),(1466,12886392896),(1467,980486293957030778804621639746),(1468,119697676230352541602922562),(1469,208915598680155),(1470,1121522215793655977),(1471,1148554810351853737),(1472,1148554810352271544),(1473,27985420396),(1475,140204444623049),(1477,99517413490845),(1478,1148554809748234456),(1479,1153061708514517151),(1480,1148550411634647238),(1482,1139543210634739869),(1483,136904701305001),(1486,1148557009375559900),(1487,1148550411701772454),(1491,563003283292266521),(1493,9408924972660920221830),(1494,208915598762085),(1496,10604470301),(1497,84628386370159656816549908),(1499,108312969625734),(1500,4612122919274195189789),(1501,1085496718316322982),(1502,84628054328772927114387461),(1503,990902432094724249),(1505,141303955857534),(1506,140203907358895),(1507,1148557009912398008),(1508,141303955308608),(1509,141303955292224),(1511,1157562009539035260),(1512,1144013822497169534),(1513,1035937872303824921),(1514,37782916796574630708224025),(1515,99516675170438),(1516,12349530247),(1518,1135006623242428540),(1519,1153060608666935469),(1520,1153061708312830135),(1521,101167352037535),(1522,119697676230349792823853122),(1523,229256563884124),(1524,1638599),(1525,13134568225872584187940),(1526,15975276702193544249364),(1527,139653681873022),(1529,208923115102300),(1530,1153060608599883949),(1531,828761848581095557),(1532,15975348768584749072420),(1534,136355146989688),(1535,1067482317055287450),(1538,140754602934335),(1539,77077322972125015416504477),(1540,136904298733751),(1541,136905372541112),(1544,1711436584656314445),(1545,1031427680908771461),(1546,7379517314305567694857),(1547,169882935926829),(1548,125906229502109),(1549,9445818464106941358256),(1550,27984830484),(1551,1157562008733728868),(1552,1157565308611600504),(1553,1157561452132761696),(1554,140754468577468),(1555,1153058409308135593),(1557,1080989268317118505),(1561,99517413482653),(1562,1121523865061089449),(1563,1966310),(1565,12215189544),(1566,1049465168356900966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444776,get4 s2444776 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444776 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3623889890da9 0x2a7a01ec02d007a 0x1a0434d80450716 0xa1456e86c510aa) (w 0xe2c4f0483f85ce 0x1e8402c8855008a 0x20fc3ee8b1103c6 0x2a4c285882300b2)) (q (w 0x26243fb87bd005a 0x1f3401e8471005a 0xbf45be403d805a 0x11c40f541e388e2) (w 0x4016803d03c6 0x213c5238794807b 0x28dc361804511ce 0x78e1428a99072a))) (q (q (w 0x78a0f5c2e707b5 0x28e43ea81e381a2 0x1ed43f882e701ba 0x1e3a1c5c11f0bb6) (w 0xb9c06e8a3903c6 0x37622d87910f1a 0xe2c06e81eb024d 0xc1206ec45b0692)) (q (w 0xe4436188e7148e 0x5a0f1c61302ca 0x3740f1809d03d6 0x184c51480010c26) (w 0x8dc11980fe81bb 0xc443ea8b130462 0xb9c25d88e1008a 0x185c04e8ad9109a)))) (q (q (q (w 0x1a6c2ed841d024e 0x1b1435d87310d02 0x5840b888f50d82 0xd40f1800106a2) (w 0x148c27f85050b32 0x39c1a88be91382 0x116c06e88231452 0xf401680590c26)) (q (w 0x13fc2d8864c813b 0x1ea206ec5231266 0x3744e040ff8002 0x274309838917d2) (w 0x13c201ec03d005a 0x1154583409d8afa 0x37629e8c3503ba 0x25b45ec89cf0011))) (q (q (w 0x1e5c29e82f101ca 0x281c0168059007a 0x1994373842e805b 0x184c01689a0807b) (w 0x27a40ec894c805b 0xcac53e805717fa 0x78e0e18b5282c3 0xb14067896d1299)) (q (w 0x2a0c4a6423783ae 0x62c3754305819e 0xf6e067894c8717 0xca4083863b1025) (w 0x208c55d83570d42 0xaca083c02d06a2 0xe4c3ae42b38172 0x17843cf4351850a))))) (q (q (q (q (w 0x27d451443578f26 0xd443ea43938c26 0x2a642ed831d10ee 0x1c3c0738a79008a) (w 0x184c00b80cb0726 0x5e083802d00b2 0x1e5a065c9cb0f79 0x1c3c29a863b11be)) (q (w 0x5e01680171576 0xb400b8a090e1d 0x253200bcabd1576 0xb8c4bb80cf165e) (w 0x1141a8402d8eca 0x41e087831281cf 0xc7619383250f1d 0xc743c8832b0f89))) (q (q (w 0x35c17e83aa863b 0x1e3419e87a681af 0xe4e2ec889886a3 0x11ec2978a930da9) (w 0x39400b80d70726 0x14ec4a440d780b2 0x10762ee87e48727 0x3943fb83ab1516)) (q (w 0x406b801700b2 0x11d45498a2880b3 0x1641c4864d0a7e 0x16609380170c26) (w 0x184c23a89351455 0x16409380171686 0x14fc38740598002 0x18ec38740d7802e)))) (q (q (q (w 0x11d402c80d70be6 0x18ec5994017802e 0x9dc0708a3880b3 0x35e1738a9b0112) (w 0x382093c03714e9 0x25221d5c873135a 0xf7c04f80550032 0x11d429d83b907ca)) (q (w 0xf7e0a0860e813f 0x2af21f2c0010fed 0x75c185442f802e 0x183c5fa813c88ab) (w 0x14fe02989868977 0x14fa2bec0030db9 0x195229fc2fb0a86 0x8cc188459994ba))) (q (q (w 0xf241f6842c8b63 0x21f45bf87b487db 0x185e2ad82aa885b 0x193641e8751125d) (w 0x27f2350c0c91825 0x128c07840c98192 0x9141fb81d30116 0x12fc00840f18486)) (q (w 0x4631a86230c42 0x266c0dc8bf90e05 0x2dfc3d542438a22 0x83c2f442459026) (w 0x199c38a839501e6 0x1b5639787290d92 0x1d52326c85d0c99 0x292a152c433054a)))))) (q (q (q (q (q (w 0x12b43054433832e 0xd2c40b44ad8b02 0xb1c22a82c28dbb 0x88410f85ce88ab) (w 0x87e16c82df061a 0xb6416f82210619 0x260c2c384f08443 0x16362c6860a8b0f)) (q (w 0xb8c39d44a18942 0x75c38f470f97b2 0x1c7e47786008e2b 0x81a398c37905ad) (w 0x62c4b040d781ae 0x182c256890c8eab 0x1e3e2c08b20895b 0x423c8ca7b17f9))) (q (q (w 0x13ec1f1401192c2 0x13ee16f862509fa 0x423cac0e501c1 0x15c43ee47178e2e) (w 0x4d23cbcae90fa6 0x2cea3e6c1370132 0x51401547d38c32 0x51611082a48057)) (q (w 0x2e320d9c1c70365 0x1fcc3fb84710a82 0x224452f86f8838f 0x142c2a0853d1146) (w 0x204c2a08b388443 0x98412042a5901a 0x1be63188b348483 0x30ec17e8b7f0481)))) (q (q (q (w 0x8840e34241917e 0x18c459c85410fba 0x88400087f28443 0x1edc18486f88443) (w 0x39445f82410442 0x233c5f542218712 0x2dc2120c1c31202 0xad40d782b50382)) (q (w 0xd4c14486a911e6 0x19545bc435386aa 0x15940d781c10166 0x22f447382b5056e) (w 0x29420d7cb410d86 0x241c0d0811914b6 0x208c19383170632 0xdf208cc3490696))) (q (q (w 0x1ee21bec7b5019a 0x18042b48a5f16fe 0x1b0c47385e306fa 0x131408c81710722) (w 0x1f045bf88a28233 0x2dfc3ee41198232 0xd6208cc1190f4e 0x178c3f8437d8c5e)) (q (w 0x1fea406c0010cab 0x464406483f8002 0x1f1208cc221117e 0x2cc2cc42218002) (w 0x43f2484f856e 0x464122c24510e7 0x12ac2564119917e 0x46445f86850c4e))))) (q (q (q (q (w 0x21e64308812895b 0x2e3c1c182770a0d 0x2fac408897b0b46 0x204c599880517d2) (w 0x70c15a86b5119a 0x182c2af8879101e 0x1eac30a87e5065e 0x17f408f8389095a)) (q (w 0x46445f86271556 0x1f1c2f187d48233 0xb8c4ce41198232 0x4643df8b4f0eca) (w 0xbc4387899c865f 0x195c1f2832f0232 0x12b608c832f05e2 0x14d4283c8df01fd))) (q (q (w 0x25f230ac7bd0c5e 0x2e0437f87af0a52 0x1ef4394862f1666 0x33416281a70c02) (w 0x18543dc856905ce 0x46425687c101fe 0xd2438f44ad865e 0xbc432b87dc8c2b)) (q (w 0xcbc08c84ad0f4e 0x1fdc1208c3c895b 0x182c2af889110aa 0x15143138b490956) (w 0x2dac40f87dd178e 0x32a120c62705e2 0x2fa42cd40cb8c4e 0x2ccc3d78beb0f76)))) (q (q (q (w 0xad435a88cd0f7a 0x157c06587b9122a 0x9043d484ab0c16 0xcbc25686271556) (w 0xd4c56f40cb8232 0xadc46186c5035e 0x34c07941198172 0x1c9427181b107a6)) (q (w 0x11a42878beb002a 0x59458d82810512 0x1ca437f872f0cce 0x562b484970c0e) (w 0x12c4482845f10f9 0x150459c879a835f 0x268c61e42418f42 0x21d2197c5410a62))) (q (q (w 0x116c1be43539672 0x5941a980db01de 0x2e415b86b713c6 0x3bc59c888681df) (w 0xa9419788dd038e 0x1e62077c2610482 0x32c0e3c7930bc6 0x215400a8c3c8483)) (q (w 0x204c42288671122 0x15042a2853d0a62 0x217441e8118854b 0x2032197c7f10ea2) (w 0x24ac45a435396fe 0x1fda1bec2b103ba 0x2114433837d0232 0xcba1a9c3530ebe))))))) (q (q (q (q (q (q (w 0x8d2197cb7f0bc6 0x23a405b80b10882 0x10a42598b2d002a 0x2f54482887b10aa) (w 0x19bc22d84750e16 0xa0445a81630cb6 0x1b2433386f70512 0x1cbc3968b1b0232)) (q (w 0x219c44886070e46 0xcbc52f875f108a 0x125c0b8861306a6 0x3bc12082a5048a) (w 0x88200ac0cb117e 0x22fc00a87dd16fe 0x228c5bf883e802b 0x218200ac8bf002a))) (q (q (w 0xff2077c57b0c36 0x4663138b7f184e 0x21ca0b1c0010fe1 0x5445f8119101a) (w 0x166c2f087ba802b 0x18bc5998be90233 0x543df87ab0f7a 0x2761e5809c802b)) (q (w 0x54072802d169d 0x4f455b402d8f7e 0x207c5cb8c368443 0x2fb211ac02d002a) (w 0x28e4057872f01a2 0x125c30a8b610c0e 0x5417386f90f6e 0x32c3c68165005a)))) (q (q (q (w 0x1ee407f87a70ad2 0x2ccc3d784630a6a 0x8d43da85070a16 0x8d43de8015005a) (w 0xb9c3538a9a8483 0x67c2248b06848b 0x1eea152c2e71536 0x1645f4859b0bbe)) (q (w 0x9043e087bd0f6a 0x2d8211ac02d046a 0x95452f84970a1e 0x1f7444c8855183e) (w 0x184c45182610f42 0x2e5c06e862f0c4e 0x32c11a896d1332 0xb400a82f101ca))) (q (q (w 0x5431783e4802b 0x18bc3de802d046a 0x54a00ac02d046a 0xa44112402d8696) (w 0xc1451f40cb8452 0xd241a58823064a 0x394171823681bb 0x5861bc81608453)) (q (w 0x28c411ac45f1111 0x22ec04680910022 0x1d8c00a824d0cba 0xd3c1a6886b0eca) (w 0x12fc0358ab48123 0x188c008849f03a6 0x4ca035c6210b4a 0x5540a78bfd00e2))))) (q (q (q (q (w 0x45c35d831480e3 0x275434485530d82 0x22ec339892f1682 0x124c038808b011a) (w 0x117c48e848b091a 0x2bc059806b1112 0x167c2d284b10122 0x1d8c12686210c46)) (q (w 0x1fe4423886b0eca 0xd341a4887d0452 0x1e8c0b08823069e 0x1ae00a87bf117e) (w 0x12fc5fe80e10289 0x188431180110b3e 0x2ec0e440718eca 0x66c2a980a9090e))) (q (q (w 0xadc15a86030c02 0x22f447383110626 0xe4436086c30d76 0x18745378bfc811b) (w 0x62c21d84db14d6 0xa7c3b280710022 0x1ac0464071893e 0x208c038888902e2)) (q (w 0xe2407287a302c2 0x211c4358763049a 0x1efc45f82290ff2 0x1e5410f406b802a) (w 0x12fc3c8843b0b0a 0x1d941c480e50022 0x2412038c6230452 0x222422f8c1d0de6)))) (q (q (q (w 0x244258882300e2 0x59405c887d0c46 0x22fc11487f900d6 0x229c1a480150f7e) (w 0x1fe4399806a80e3 0x543df88bf0452 0x1ae45088a700e2 0x1c625085971189)) (q (w 0x1ac09e858d17f9 0x17c12e408d802a 0xae4092827d034e 0x1b2435c868f072a) (w 0x182c24584c70df6 0x117c04685790ab6 0x188431184b110fa 0x1e8c05c81650692))) (q (q (w 0x1fe40388889124e 0x1efc45f806b12fe 0x1c44448b59002a 0x249c3fc87a30172) (w 0x5445f806b12fe 0x75c06e406b8f7e 0x236610806a80e3 0x76403789e90d5d)) (q (w 0x1e8c1958057129a 0x36c22f8a2f0172 0x2224327829f10fa 0x208c03887f9011a) (w 0x1efc00a83890696 0x1e8a037c81500d6 0x30844448b8b148e 0x75c1c886c311ce)))))) (q (q (q (q (q (w 0x540378b4f114e 0x308a037c06b0f7e 0x1ac037861302e2 0x280c01c80ea80df) (w 0x2f8c06883490396 0x25340fa895f13da 0x1e8c05780cf02ca 0xb8c0eb8b8b058a)) (q (w 0x543df806f169e 0x1c624b89ba80df 0x1ae037830700d5 0x1f92037c1d7160d) (w 0x2dfc1cf408d8caa 0x21ea048c06b011a 0x95403740a981b6 0xbc432b896d0fee))) (q (q (w 0x1ac00a80e50122 0x178c43f406f8002 0x1eac08c806a8123 0x2ee0378be90f7a) (w 0x2ec23a898b0f79 0x18a05dc06f00d6 0x3fc126832505ce 0x1bc03580150176)) (q (w 0xb9c1a88a1881bb 0x25c45d40eb823e 0x23d45a084cd069a 0x1cb425c86c90dee) (w 0x125c523891d0e5e 0x1e343db8a9908be 0x93417380eb0df2 0x1ce43d8806b002a)))) (q (q (q (w 0x1ed43e080dd1046 0x1bc07f80bb00de 0x2bfc5a58b2a8177 0x231425387b30b3e) (w 0x1ef431385830c16 0x5403580bb00de 0x213c0e082b4802b 0x1be2eb881680d7)) (q (w 0x50a06ec35515e1 0x6f410c40eb827e 0x45e17082d681ff 0x301a08cc19f05ad) (w 0x8740534125886e 0x25840cf81e70436 0xaec16c82db17b2 0x4cc09c89e7067a))) (q (q (w 0x2f644b782da8287 0xb8c3878976828b 0x66e06681618412 0x1c1443e82350f0d) (w 0xe040a588688383 0x169c11d41c98112 0xefc1fb80d91206 0x1fc04080090982)) (q (w 0x72e50c848317d2 0x2431283bf0ae9 0x2141c0814f0392 0x4bc0118a4883b3) (w 0x65c03f81cb0012 0x33442f848303b2 0x1c441fb41cb8336 0x91c2cd858f082a))))) (q (q (q (q (w 0x86e04180a3040e 0x86c0cb814b0dd5 0x4bc09580090046 0x2f6454d8341067a) (w 0x7ac1738aa9160e 0x4ae0cd80cd10be 0x7ae167828f040d 0xc00281d30395)) (q (w 0x86e1bf82e505ce 0x2fa410fc90301b1 0x292425483f70453 0x3340f3800703a6) (w 0xdfc17282e70336 0x72a11ac21b059e 0x8d461982e505ce 0x8de46c89dc8397))) (q (q (w 0x1d2c3a3876514ca 0x30cc0e581d30afa 0x66c0ae885f046a 0xdfc1a482e505ce) (w 0x8d608e81368397 0x72c00f83c30952 0xde415d80cd0436 0x146c43b41cb8702)) (q (w 0x86e2f485d511da 0x224c3ef8b03114d 0x2bb411dc7871112 0x17544164241906e) (w 0xe4446b821a851f 0xcf40644291851e 0x1efa15ccc330832 0x8ee14888370476)))) (q (q (q (w 0x8ec25583410469 0x5341bc89610132 0x289c42f815d0692 0xdc23a845b019a) (w 0xae407c89231562 0x13f204cc3cd024e 0x289c1e68099168a 0x26607c8923019a)) (q (w 0x8d6051809b09f5 0x152431285b30c45 0xf8c260819b046a 0x217c0cb809b0146) (w 0x248c23a80cd144e 0x193a11ac09901f2 0x8ee25584a90a2a 0x7241f1800500a9))) (q (q (w 0x2042d185b90b66 0x67c12b8abe800b 0xd044838611026e 0x115c04c80050c9e) (w 0xb7c31286230476 0x5dc0a4814f1472 0x334513885f0296 0x8ec31140058336)) (q (w 0x130455480558c4a 0x1411a8457025e 0x160668a2710be 0xfa41f0852b0799) (w 0x10cc327809b0146 0x4bc0968aa91356 0x289c42f84570956 0x1ba406c412d819a)))))))) (q (q (q (q (q (q (q (w 0x4743e683410c9e 0x11d404c8197088a 0xde442f812d01f2 0x2660668a270702) (w 0x279c0aa81eb05bd 0xe044d681d90262 0x127c02a412d8112 0x292c0ae829080ab)) (q (w 0x1541a483790482 0x704222812d0982 0x217c0f083f7003a 0x2aa4254849f0956) (w 0x33455c89071356 0x175436c412d9432 0x2aa4096894d026f 0x140406c412d819a))) (q (q (w 0x157430f858f0b76 0x5242d380d88293 0x12ac0968c330342 0xb3c25483f7120e) (w 0x2aa424f84c100aa 0x4b650c885f019a 0x1a840ea81370bdd 0x3345548907025a)) (q (w 0xb7c00e896e825b 0x53c0aa81590262 0x4b4042838100aa 0x241c0668aa910be) (w 0x4b6475878880ab 0x2f62098c2e317ed 0x4de4a6800905ce 0x5261688443040d)))) (q (q (q (w 0x5243888203048d 0x18bc085858f1536 0x24d4549801903ca 0x52609882e7160e) (w 0x640f2810b0481 0x21044494155858a 0x5de3c38b031142 0x229c0aa82e50576)) (q (w 0x20dc3df88890fbe 0x4c609b81310292 0xb9415d81770f7d 0x240c44d414985c6) (w 0x224c52a875917d2 0x7541208aed12c2 0x5241628119033e 0x20dc44487df114e))) (q (q (w 0x11141fb8131000e 0xc9c19e812f0896 0x12ac24f84a900aa 0x1f4a0a4c0cd10be) (w 0x4640d081d50c5e 0x5241738b07126a 0x12ac42f80cd0262 0x4bc19e8327093e)) (q (w 0xfdc222844b00aa 0x295411441318952 0x4640cf89611536 0x1f020a4cbd90bce) (w 0x180c44587e1025a 0x1c7438986c911ce 0x556147821b025b 0x2400c810b0382))))) (q (q (q (q (w 0x243c5ec85e70292 0x3341628bd912ee 0x127c255848b10be 0x111402a812f067a) (w 0x4be09884a907ee 0x155c3278ab30c41 0x5540a4c4f70ade 0xb8c17282bb0382)) (q (w 0xfdc09885e7025e 0x12a402a833d0896 0x217c24584ab093e 0x1ed4581877c80ab) (w 0x21d443b887f0faa 0x2b4457a412f8baa 0x2b4c0b68493091a 0x1dcc3eb87e10f92))) (q (q (w 0x1e0447588828263 0x2eb42b287d882ab 0x4be097828e82ef 0xb94171885f1716) (w 0xb94171812e8383 0x24440cb89f08393 0xcc01a807f010a 0x72461980c90012)) (q (w 0x217c06681c10576 0x1f5a064c2e500aa 0x5520cbc7731682 0x1a4c10981970372) (w 0x21942f4871d0d92 0x1edc2b489d482ab 0x1ee43d387710f82 0x25e4564415582aa)))) (q (q (q (w 0x20a40dc851b13ba 0x1f2c41887ad0ef2 0x146c11b415582aa 0x1f643d387cf02e2) (w 0x8da0cbc7730fae 0x1ebc3db81710a32 0x2bca0e0c7b90ee2 0x65c0e08865050a)) (q (w 0x14644e989dc832f 0x1dc43e087af0ad2 0x5dc09841c18f72 0x1c4c09686c911ce) (w 0x1f3c28d89dd0e3a 0x1dcc3f087d90f4e 0x4c64f38132825b 0x25d40f4815d05be))) (q (q (w 0xd24432828502aa 0x704147812d032e 0x250a096c28f025a 0x18040ae8a5f0c6a) (w 0x1c4c36488e70da6 0x556476821b0e3a 0x297c2b48537111d 0x2c6443b41778abe)) (q (w 0x57438b825b0baa 0x180439786c90da6 0x1ed20bbc5d302ee 0x1c0bb877108ca) (w 0xeec23781550e1a 0xb8c02a80cd144e 0x175443b415585ca 0x239c300856902ef)))))) (q (q (q (q (q (w 0x23b443285e90e26 0xb9417181550d2e 0x217c064828f0cf6 0x65e2ea87d482ab) (w 0x72c09a415582aa 0x240428a7f023a 0x87a0e0c055019a 0x241fb82b9006a)) (q (w 0x7840e08a27076e 0x5546198b8b067a 0x55606482e7019a 0x241ea801d089d) (w 0x29fc1d580f102a2 0x19dc18b8319135a 0x3240aa832706f2 0xb941718055019a))) (q (q (w 0x1a8453f89ea8193 0x3c619383790cee 0x4a4040805d0049 0x13443124129823a) (w 0x1720aac5a71182 0x70609980250316 0x441fb81550a9d 0x4a40e08069141a)) (q (w 0xb9417382e3144e 0x33422b86a101e2 0xf040f284f500aa 0xfdc506802482ab) (w 0x13d4241814907ba 0x1a40e041498782 0x289c0aa812912c2 0xf040f284570292)))) (q (q (q (w 0x217c06680090d42 0xb9417382e300aa 0x2e44378412981e2 0xc01b85d30dae) (w 0x92a0a4c0c90252 0x694481850904ea 0x3644e8820117d2 0x3c40a4815583aa)) (q (w 0x32617380c91832 0x120a4c3411441 0x292409c80058132 0xb9c066840d0826) (w 0x18ac1a0861105ca 0x26602a8149133e 0x4e408e801d00e9 0x145244075826a))) (q (q (w 0x5244cf862b05ce 0x15e42ac82a100ea 0x26430882e507ee 0x33402a8341120e) (w 0x258408e87cc800b 0x1c0cf82df0702 0x248c002802303ce 0x15e42ac82a100ea)) (q (w 0x18440a4809907ee 0x1540668341120e 0x902002c2e505c6 0x2edc0cf82df0eaa) (w 0x188203ac7651612 0xb7c13c862509a6 0x22240c581d312c2 0x1d45c587df1606))))) (q (q (q (q (w 0x20dc17187bf1246 0x1e1c453876510be 0x324173889305ca 0x2c0c51d4075800a) (w 0x1e1c17187bf1112 0xb9442f8837114e 0x1406482e71126 0x52619e8b008133)) (q (w 0x7c0cf812505bd 0x4e401181e702a2 0xb941718907026a 0x33402a81490132) (w 0xc9c2368ab4824b 0xa140dc8569024a 0x33404081490fbe 0x20dc17187bf00aa))) (q (q (w 0x324453889310be 0x1d603a800505ce 0x26403a80111141 0x1406482e70eca) (w 0x1d745c186988023 0x22245138857008a 0x1f7c14285691606 0x33444980111296)) (q (w 0x229c3c382e30f7e 0x217c00280c9106e 0x4a2008c2e505ce 0x4460c80f102aa) (w 0xb9c00280c90eca 0x15a44ff875c800b 0x4628e82850372 0xd6c12083770259)))) (q (q (q (w 0x79c08c837f03a6 0xf0c20281430336 0x2f6402a885f003e 0xb0c19e8341064e) (w 0x33400282c50046 0x111c52a80e080eb 0x67c1c0896105b6 0x2f6406682c50232)) (q (w 0x1d45db8099800a 0x33400282c517b2 0x266404c81e680eb 0xb1401182c3067a) (w 0x1d603a80cd000a 0x52c070837f06b5 0x66c0f381450232 0x7c1e184050286))) (q (q (w 0xc9c5ec805500ea 0xb1401182c3067a 0xb144fc80cd000a 0x1d60028bd9019a) (w 0x4cc0a889850239 0xc9c37c84790256 0xcf40f3801d08ae 0x1d448789770586)) (q (w 0x141628bd900aa 0x5440994099819a 0x4ca064c17b130a 0x32408e80e10716) (w 0x4c408040c98906 0x26406440f181f2 0x6400e80f117d2 0x243c4bb833d03ce))))))) (q (q (q (q (q (q (w 0x1d422b82c517b2 0x15400282c3064e 0x4bc1204099819a 0x3c404c8475144e) (w 0x217c0f38019003a 0xb0c19e8341064e 0x1d4487845712ee 0x141628bd900aa)) (q (w 0x87c1fb4099819a 0x11e40788be900da 0xb6c54d80fb177e 0x26408c819f12c2) (w 0x2f64193807508ae 0x15400282c3058a 0x15a42724005819a 0x1b63cb861080ab))) (q (q (w 0x3d203ac9810d85 0x1b5401580998162 0x13343d38097041e 0x1cb433386f71646) (w 0x291c3ed87c70e5e 0x17a42ea85d30bae 0x1d45a0849702e2 0x2e9c3e287d108d6)) (q (w 0x99c24b83490e12 0x1c4a015c0751682 0x93c09140c99302 0x1bbc1e48489062a) (w 0x1a3c56c867306c2 0x106c0a386bb0cce 0x291c2aa87230e5e 0xac14485d50bae)))) (q (q (q (w 0x99c24b85d102e2 0xae23580751682 0x26cc37786e707d9 0x25c45d86730cca) (w 0x199c37b8ad9099a 0x1cbc396841b028e 0x5c42ea8a470aaa 0x2d0413384970ba2)) (q (w 0xac126846b00ea 0x2c3a015c4970e12 0x43f440758a3a 0x8c413f8250812f) (w 0x19e414388d301e3 0x15a4302872f0d1e 0x2c9a07cc167092e 0x35c54d412588f2))) (q (q (w 0xedc1fb40d785ce 0x4ae2e8842e8253 0x238a096c4390b99 0xbfc41d86131792) (w 0x20d4317883a825f 0x50e0b38bb88263 0x24a20a2c5170389 0x20d2077c53501de)) (q (w 0x2cb20a4c5b514c2 0x5bc07941558172 0x168c5f0416f8082 0x1fa41738b748337) (w 0x15720a4c1490002 0x4c40a441c184e6 0x22020a4c8370263 0xffc27541c5802a))))) (q (q (q (q (w 0x1d020e4c56b04a6 0x17543f841cb8002 0xce44a841d38002 0x7ae5ae843c83b3) (w 0x1d4107c5690bfd 0x7ac3238a1c80eb 0x43c088899283d7 0xd9210dc3130622)) (q (w 0x87e1d383a1031a 0xaca107c20f1335 0x6cc15a422982ce 0x8d600087f48367) (w 0x1b4c36186fd00a9 0x2c3a11bc51b0372 0x9ac014423b8dfa 0xe3c1098219027e))) (q (q (w 0x1e0a014c6930d92 0x227a09fc5e7002a 0x2262120c42f002a 0x227c17388e30c5e) (w 0x3ca127c5e7085e 0x1b243338a03158a 0x2f4c0228a470e5e 0x22643178b3310a6)) (q (w 0x1e7c0b5824f0f06 0x179c217889f000a 0x223a127c7bb113a 0x302c4eb885300ea) (w 0xb9c24b88331132 0xccc198879f0fb6 0x22743dd824f1066 0x94e23c8030849f)))) (q (q (q (w 0x95e44f842f1065 0x22644fb82411065 0x93c10482530f06 0x912120c5e705ce) (w 0x2c9c09f82a50412 0x10bc44f8627024a 0x179c12083351066 0xd7c083413f85ce)) (q (w 0x302437c8256820f 0xb9c2f3813f110a 0x31c53b86d6827f 0x4fc16082c30042) (w 0xac0a9413f85ce 0x4fc017889a8057 0x3e60dc80f8805f 0xe9c1d1836d070d))) (q (q (w 0xbe0178650827f 0x9062b482851635 0x8d2122c6910cb1 0x114159402f805e) (w 0x14d4211423588d2 0x94e1768264849f 0x18b212bc33917e9 0x4ac4a0425b86de)) (q (w 0x1c00182df06c6 0xcc01a89110eda 0x21c042807f1036 0xe1416f407f8e86) (w 0xcc33481ca84cb 0x2de2135c0350e86 0xd454d42758aa6 0x180213fc26b0e86)))))) (q (q (q (q (q (w 0x239c188869104ea 0x1b0436186bb117a 0x1d243a6802711ea 0x9d41a48a7e84eb) (w 0x91213ac07f0e86 0x1ae4569816d15a2 0x1d243a680270d92 0xf1c2318af8848b)) (q (w 0xf9c547874b005e 0x1d340138761007a 0x1d5c003857d006e 0x142c569816d15a2) (w 0xc36686311672 0x9d43ab85e7085e 0x180430184010db6 0x1c2be82450e5e))) (q (q (w 0xd24189403d80fe 0x1bb424c82df090e 0x22f415b86910172 0xf436086c30d76) (w 0x1cbc30086030802 0x2ec3a08275048a 0xcc13f82e705e2 0x1d0c01a8749004e)) (q (w 0x15f43b4807f0ea6 0x179c21786cd04d6 0x1d92013c0070006 0x9e3a980270baa) (w 0x72c3a182e117b1 0x9e0138747007b 0x182c3c785710841 0xd0c11c41cb893a)))) (q (q (q (w 0x230c306873f0d8a 0xa4c47b855f115e 0x2d9c39d802f0eb6 0x189c01b881f0b36) (w 0x1c3b281370e82 0xb541a480270006 0x1d843a18033006a 0xde00180071282)) (q (w 0x189c01b8b350ead 0x1d8201bc0270eca 0xc36686270396 0x3bc3b041cb800e) (w 0x129c21042398c4e 0x1d842c1859f0c16 0x1b4c1a4873f0c42 0x23dc46186c50722))) (q (q (w 0x1b940b882390eb6 0xbc42be873b0396 0x4dc3a0803705e6 0x25043a187650c4e) (w 0x9c00380030d9a 0xc2ea87528007 0x1e1a48a028007 0xcc001861304c9)) (q (w 0x1d0c0438085006a 0xe01e807f061e 0xa013c30313ed 0xba001c7530bc6) (w 0x13e42a74033924a 0xde294802e806b 0xba01ec521005d 0x13e42a3407f916e))))) (q (q (q (q (w 0x21e27c8548810b 0xba09bc5a3005d 0x141401741cb89fe 0x916280802e8473) (w 0xba132c503005d 0x13e42d5426b8a12 0x81e27c820684eb 0xba13fc52b005d)) (q (w 0x14bc01742918a4a 0xa9627c854c8543 0xba159c531005d 0x14b401742b78a4e) (w 0xb46291802e8573 0xba16dc4f90a95 0x167401741fb83f6 0xc162d3802e85bf))) (q (q (w 0xba183c5a9005d 0x80c01742018402 0x7fe0ff802e8407 0xba187c9d1005d) (w 0x29b4017431592ba 0xcbe356802e8633 0xba1a1ca95005d 0x2c340174351938e)) (q (w 0xd6e2cd802e86a7 0xba1afcb55005d 0x2d240174361971e 0xdb6575802e86c7) (w 0xba1bbc97b005d 0x282c017437d9686 0xe2e4e2802e870b 0xba1c7cb5b005d)))) (q (q (q (w 0x26fc01743ab951a 0xeee5d5802e876f 0xba0efc1df005d 0x13e40ba43bf9776) (w 0xf2640e802e82eb 0x27321e6c68d005d 0x13b401743d589f2 0xf8e39b802e87bb)) (q (w 0xba1f3c4f90cc5 0x13e406c43ed9426 0xff6531802e81b3 0xba1ffc843005d) (w 0xdd401741bb8376 0x1006543802e86eb 0x144a202c7ff005d 0x29d4017441589f2))) (q (q (w 0x106e5ab802e8833 0xba210cb23005d 0x1dfc0174433942a 0x10f64e4802e886f) (w 0x2a721abc4f906ad 0x2e7c017444189f2 0x49e093802e8887 0xba06bc4f901ad)) (q (w 0x2984017444f93de 0xbe0cd802e88cb 0xeaa004c0030011 0x13d20cdc6470bd6) (w 0x9b4102448385a2 0x22e001808a840b 0xa6a1b2c00306c9 0xc14a429b8006))))))))) (q (q (q (q (q (q (q (q (w 0x121e00188b8852b 0x265a244c003129d 0xc14c44998006 0xd4600183508533) (w 0xeea1dbc003076d 0xc45843bb8006 0x5e600181788943 0x245a1c3c003070d)) (q (w 0xc5eb44a98006 0xf2600183c8895b 0xf621eec00307b9 0xc0dd43d98006) (w 0x12ce00189768377 0x106225cc0031261 0xc06544198006 0x87e001821e8197))) (q (q (w 0x243a268c003176d 0xc12944d38006 0xe001813e84a7 0x1e1209fc4e91141) (w 0x50a26dc8a103d6 0x15c08d4143896e 0x2840454057847a 0x2861d1826d0296)) (q (w 0x2da208dc2611665 0xc0c1b1423d8606 0xd8e24084328607 0xe1a240c0df0115) (w 0x12de180839d05ba 0xe92175c2eb1509 0x13424c44ed8932 0x57c1c844f987da)))) (q (q (q (w 0xdac243415f869e 0x121a1a7c3d9031a 0x86a1b5c04d0932 0xb7c2ae421b8b62) (w 0xa46148894489f7 0x21d2132c2b904c9 0xb9406144fd8baa 0xe162bd83848187)) (q (w 0xa6a27fc25707bd 0x29dc0f3417d82fa 0xd9c3a7802105f2 0x82400a4501866a) (w 0x1416269892a8a07 0x221a283c23b0d31 0x18bc4464509806e 0x1094417842f110e))) (q (q (w 0x2232212c5e70bea 0x20bc2178887062a 0x2fa42f3842505f2 0x17e2212c50908ea) (w 0x10da284c4250a12 0x10bc446888704c2 0x109428482f9105e 0x1882212ca2d0bce)) (q (w 0xc045294509826e 0x102c20383e88a27 0x13c40e784d0880f 0x102e29c856f0cfa) (w 0x145634c86fd1335 0xc8e1918151134d 0x121a290c2a10bf1 0x2222243c36f0d7e))))) (q (q (q (q (w 0x43f9842509fa 0x13f606384b2884b 0xc84161452385ee 0xd8414d83b68a4b) (w 0x9fc5f443b7978a 0x14a617d84b28a4f 0xb1a0c6c18d1615 0xb121cbc2c5072e)) (q (w 0xb8c162452b85c2 0x14be2e982b88a5b 0x3f203fc4f900fd 0x3de1ec81f901ee) (w 0x2fba27cc0cf0d95 0x14d425384511386 0x1332228ca431396 0x13c2298c4290926))) (q (q (w 0x14de0e583ab0aae 0x22920d9cb6f0365 0xdf45f44539885e 0x2db42498b768a7b) (w 0xaa42894417882e 0x144e31784368553 0x109223dc47b0849 0x18f4212446f88de)) (q (w 0x11c623884248a8b 0x10922a3c6390849 0x190421245498c92 0x11fe23f84248a97) (w 0x109224ec49d0849 0x1914212447388e6 0x153e32584248a9b 0x1092252c4a50849)))) (q (q (q (w 0x61c212418b8316 0x127e24f8424830f 0x10922a9c6350849 0x126c21244a38946) (w 0x10c621884248937 0x109225fc4bf0849 0x10d421244cf899e 0x10ee21d8424886b)) (q (w 0x109223ec47d0849 0x60421241918322 0x5fe0bf84248303 0x10920bdc17b0849) (w 0x63c21241938326 0x137e26f8424831f 0x109226ac4d50849 0x137421244d989b2))) (q (q (w 0x130626284c0884b 0x12ba21fc4c5087d 0x18ec07744af898a 0xe174800281df) (w 0xaa20c6c3010319 0x11a40b742a98a86 0x1fe180807e82df 0x114207bc30101ed)) (q (w 0x18cc0cd40ef81de 0xba62ea885c8337 0x17da180c0370775 0x28c26a43bb88fe) (w 0x126c26a40a389b2 0x31c29444518862 0xa845498806898b 0x43f685df0bc6)))))) (q (q (q (q (q (w 0x1ec03c80770c9a 0x11d41f883ef07d6 0x21c2150c2e910d6 0x21ac2ed8be906b6) (w 0x1e403b864d05d2 0xfc41f783eb00f6 0x1932150c2a110ce 0x1e403b82a10bbe)) (q (w 0xfc41f783eb00f6 0x1e638d85e880ef 0x137a03dc63f0479 0x67c103423d8862) (w 0x34e03b80d28543 0x1b7a174c0770cb1 0x1dc33743eb80ee 0xfc603b865a87df))) (q (q (w 0x24ba26ec0770d3d 0x1dc06a455980ee 0x15d603b86a881ab 0x2f922bec077118d) (w 0x1dc474458580ee 0xfe03b803e8b1b 0xa207cc07701f1 0x1dc10d402980ee)) (q (w 0x1de03b8b788437 0x139a23fc47f1549 0x26322c7c6c30dfa 0x1b3c1f54597818e) (w 0x179c00b459b876a 0x275a00bc30b0f5a 0x266c3e1459d85f2 0x1bfc4908541006e)))) (q (q (q (w 0x22ac2b486010e52 0x150644b88a50c76 0xd045ca8a731225 0x44405881208b47) (w 0x15740d084d08163 0xb7c33e89c30ade 0x15be14c85cc8343 0x94a2d3c5c11509)) (q (w 0x64c0454253866e 0xa542e541818302 0xae414f82248327 0x75e0eb82e303f6) (w 0x5e2112cbe90395 0x23540a241798666 0xcde0c5808a828b 0x182a1f0c43507c1))) (q (q (w 0x24b430545a9893a 0xf722d8c49d0b57 0x1b321eec1fb17c6 0x131429680cf12da) (w 0x16ce5e88a4d05c6 0x14b40678b2f0011 0x16e623889348b6b 0x20620efc1df061d)) (q (w 0x11c421b430f8bc6 0x42d187fc8b77 0x6fe0df88ca8b47 0x17fe45580591149) (w 0x1192300c3d90215 0x2cdc26a46118c8e 0x1856238849d09be 0x107c04084c30145))))) (q (q (q (q (w 0x127430a860b0812 0x22ac1e885ed08e2 0x17cc2de860a8147 0x12742a286150146) (w 0x3fa051c4711156 0x42a021c0430516 0xfda145c05308ee 0xa5c1ec44098822)) (q (w 0x107e01e88fc852f 0x137a261c4350b89 0xba22a2c46f086a 0xd122f6c2890502) (w 0x5fc0454345849a 0x7ec1224615831e 0x18765f4841a8c37 0x88c07b804d09d9))) (q (q (w 0x1fc09f44ed85de 0x1fe1e482b30376 0x1fe03f804d06a1 0x31409fc5d90d99) (w 0xace2e9807e8377 0xe1c11685eb01b1 0xbbc4ab80df01f6 0x65452b40fb80fe)) (q (w 0x8b40fa82d30bd6 0x12641ce804d0446 0x3ee15982ef01f6 0xbbc25b836b0445) (w 0x63424081048447 0x220c6c3d905de 0x3ec0c681f5018a 0x121c062c22303f2)))) (q (q (q (w 0x3de14b80f681f7 0x4fe07d813f00fd 0x37c16986bf0115 0x6ec09f80490202) (w 0x1fc17781f903ea 0x12606280f701f6 0x13b41c3839905b9 0x31407b800305de)) (q (w 0x126416a40038092 0xc177821d009a 0x4044af81948093 0xbbc07e83d90092) (w 0xf64024810908f2 0x212024c2ef01fa 0x1fa042c94d039e 0x37c1c382eb07aa))) (q (q (w 0x2144ca40c58092 0x1fc06281eb129a 0x12406f838707a2 0xc177810b0042) (w 0x36423c836b069e 0xaa4450402180fe 0xd3c1454049833e 0x216010885705de)) (q (w 0x215c04280490329 0x2662001c0030042 0x191c42a404985de 0x84001804911ca) (w 0x644239810a8007 0x1fc2e980028043 0x20b409588808093 0x25640b140498092))))))) (q (q (q (q (q (q (w 0xbbc43d8299045a 0x12409d804d0102 0x124304887c8093 0x134297887a809b) (w 0x63c08440498092 0x4540878558809b 0x247c2ea87f880ff 0x11dc08240858092)) (q (w 0x31c16c814d02ae 0x22062c2e501be 0x1f8c06fc1e103a2 0x23940638b070a82) (w 0xeb41f040f78952 0x21e270896b010e 0x9dc04588d10099 0x134422b404d85a6))) (q (q (w 0x3f65f4826a81f7 0x110c09b810184fe 0xbbc47d813a820b 0xc41b842f1152) (w 0x228406c81fb0572 0x5445440038f7e 0xf6c2964109885e 0x59c0768a46821f)) (q (w 0x1efc0018b2e81db 0xe57687bf021e 0x2d3a087c45f0285 0x43c43e40038006) (w 0x153c0c083a4821f 0x4fe0ac89708277 0x255457683db1489 0x1f2a0a1c7bf05ea)))) (q (q (q (w 0x18bc32387e3085e 0x55e23d8432829b 0x5363ee814d0fbd 0x17d20acc15b0981) (w 0xda0b1ca850b82 0x1e5c306418d8bc2 0xdc29e83148323 0xbe41f38464832b)) (q (w 0x1f743ef80010f8a 0x73e2ef81948377 0x6ec3e5842f0fc6 0x6ee3ea87df0fba) (w 0xd0a10ec4750a41 0x72c1d584050aae 0x12e415d82268447 0x6ea116c53b0726))) (q (q (w 0x154c284414d829a 0x13623e804c8377 0x1b203cc9e300f1 0x65c0a6406d889a) (w 0x31c4b684ac829b 0x65e17184a1058a 0x3840a880891469 0xa5e2a9831884ef)) (q (w 0xe82154c14b0115 0xcd456b40a18142 0xaee28f8ada8567 0x164a169c1590c41) (w 0xb5627a84f7007a 0xa2a16ec55b04d5 0x3d2145c0c705f6 0x4e1da8013001a))))) (q (q (q (q (w 0xbdc063804f0c01 0x18841b984c081eb 0xc40a42eb8c3e 0xc562eb880085df) (w 0x3f218cc5d1159d 0x6921a7c201065e 0x2fa401a820105ba 0xf2c1dc83c10012)) (q (w 0xd626984f309ee 0xcda052c0a5087d 0x18bc2f842dd82f6 0xcde5e5842f179e) (w 0xb4e2cf82d315fd 0x2aaa1b5c049102d 0x1e2c3ba876f0c52 0x132a1c3c7850f12))) (q (q (w 0x13721c9c4cd090a 0x17da1ccc5630ad6 0x191c2fd439d88e2 0x90e1428242874b) (w 0x18bc3f4842f0ff9 0x1fdc1d5c5e70c8e 0xed628a8aac875b 0x5321dcc5df0fe1)) (q (w 0x17840ca42a38546 0x18bc0e743c98c5e 0x51456843d18fe2 0x1fda0a2c28303de) (w 0x4fc26041ef87a2 0x88e1688222827f 0x24a21e8c5570395 0x2abc20e43d588e2)))) (q (q (q (w 0x1fdc1d583b9006e 0x7bc3fe842f0fd2 0x185421243ab8bce 0x2a2425682c28773) (w 0x21fa1f0c2f90662 0xf9e2f18799005a 0x1de220ecc150f55 0x1acc3c5412f825e)) (q (w 0x4be2f3812f085e 0x10bc40c8b871025 0xf8409844338bce 0x28fc02b84ac88f7) (w 0xbf44844481864a 0x11ec1f08503025e 0x2c1a1f0c0df0bce 0x179c05d4485889a))) (q (q (w 0x121e17f89088177 0x11ec1f080bb0ee2 0x543b840bb81be 0xf8606f8b8a802b) (w 0x31c583802d1025 0x10bc3c28bcf0f42 0x12043a2862f0bce 0x12a61f080df08f6)) (q (w 0x1b0c1a188e717e5 0x204a25bc9630bc2 0x1d1424584b7090a 0x6fc32944858902) (w 0xb5c088850b03d2 0xfbc0908a930332 0x2bc22982550692 0x209c56988f515a2)))))) (q (q (q (q (q (w 0x1a3c34982e7160e 0xb439788130d92 0x1e842428c1f0c06 0x5c45e7875f108a) (w 0x1d1405d83e10952 0x37c245862f0902 0x2ee2f3847b085e 0x302c057868710b5)) (q (w 0x206433382e7160e 0x1f0c301802d0e5e 0x4462f3842f0b66 0x28da05dc0bb0299) (w 0x6660b880db08be 0x20c20dfc5390261 0xc221f0c897085e 0xdb2093c259024e))) (q (q (w 0x18dc1db43098796 0xede2538b9c86db 0x1fe222fc0850fc9 0xee223dc3ab03a6) (w 0x13c1f443b9886a 0x18bc60244398872 0x12062f3842f0f16 0x54c24084b10aa9)) (q (w 0x5320a9c7790f0a 0x77c5f444818afe 0x1dd20efc1fb0836 0x152c2d8441b832e) (w 0x12a604e83f6890b 0x53225bc5d50ef9 0x16041db44cd94de 0x160c5ef43b787ee)))) (q (q (q (w 0xcfc0a644dd829a 0x35e53b80d6867f 0x11d416d42c18582 0x9e40d1820685b7) (w 0x81e3988be10646 0x13fa09fc13f04b5 0x175c3bb425b8672 0xce625e814c8647)) (q (w 0xcc452785970dc1 0x12440544bd85ee 0x200402487ac89c3 0x13b60b382348093) (w 0x1fda279c1e31145 0xe7e1cf8001032e 0x532198c3310299 0xcac0a6433d867a))) (q (q (w 0xa7e14f814c8657 0x5320f0c1e10299 0xc940a641d183a2 0xcb6196814c864b) (w 0xd1a27fc5730299 0x162c0a64347849a 0x97612e814c8a13 0x91a125c24d0495)) (q (w 0x9341244247849a 0x79e12681e68493 0x165228ac24d0b21 0x15dc0a6451f849a) (w 0x14be2bc814c8a43 0x53229cc24d0b25 0x28fc0a6453b931e 0xa5614a814c8a83))))) (q (q (q (q (w 0x2a5a2a5ca590299 0x2c740a64555849a 0xaae12682aa8ab7 0x5322b9cae10299) (w 0x16c0a6423f847e 0x15de541814c80b7 0x5322bccc330299 0x21b40a6440f881e)) (q (w 0x160647f814c8aff 0x5322c1cb090299 0x93430b453f8a7e 0x32e065814c8b17) (w 0x5322c8c7150299 0x11540a644bb8976 0x7660ec814c88ab 0x5322c9c98d0299))) (q (q (w 0xf8c0a645959502 0x95e12b814c87c7 0x14022cbca890299 0x15c0a64501849a) (w 0x13e627c814c80af 0x5320ebc1d70299 0x2f7c0a6425384a6 0x64e0c9814c8b83)) (q (w 0xb522f5c8b30299 0x93413b42d5849a 0x37e06f814c849b 0x53212dc25b0299) (w 0x744268414d897a 0x12f606f8b0684ef 0x179c2a68549037d 0x13e402b80088be3)))) (q (q (q (w 0x17ee17c813080af 0x6fc0c6c18d1031 0x17ec21784710be6 0x17c42f382e705f2) (w 0xe722f8c5f1073a 0x222fdc5f104c2 0x164e2c982c703c2 0x17c4238851310f5)) (q (w 0x182626683f68c03 0x185e2fd82e70e0d 0x144c18d46018c02 0x17ec23882e70c2e) (w 0x205a18dc6010be2 0x24440b45138bc2 0x5022f8c6270123 0xcfc0c841418a5e))) (q (q (w 0x26a2048c5f10122 0xcfc31385c10282 0x15e19280568283 0x12b416641919046) (w 0xb1a166c4750012 0x2fa40f0835b15f6 0xb341adc009095a 0xb342bc81c6859b)) (q (w 0x10cc1808812838f 0x71c048831b005a 0x6420e3c5e70322 0x179c0ca8813005a) (w 0x17f418d81c70176 0x15e41ad41918122 0x2ec0ca837d0f42 0xc6c0e380910bfa)))))))) (q (q (q (q (q (q (q (w 0xffc00440918322 0xb9c2438b07019e 0x204a048c09101be 0x2b7a0c8c82307ce) (w 0x71e0b584970e4e 0xb12166c8f1073d 0x2a6c22486b10542 0xa8647c82e7126a)) (q (w 0xcf4180c0cd0b25 0xb34150870686b7 0x64418d42a18122 0x179c150862f0282) (w 0x125c3d0419180ae 0x1b2400342cd8636 0x291c258872f0c4a 0xc6c0b887a1123a))) (q (q (w 0x2f3a003c62f059a 0x972166c5e7085e 0x38404082af00e6 0x9d422082d907ea) (w 0x1ce54d81750c32 0x1e31780070599 0x1c3c481530edd 0x7f403981410636)) (q (w 0x2c1c0678a9b095a 0x18bc0c882e701be 0x1e1c480910542 0xc6c00385510f09) (w 0x4ba003c2a10c5e 0xd6c1c480070a06 0x115a003c2a10bce 0x31c23c848704ee)))) (q (q (q (w 0x50415080bb000e 0x78416340078636 0x14ec0044073819e 0xcfc036833f00e6) (w 0x2204548830e80db 0x1c2f3842f01be 0x246016831a80e7 0x24440c84ad0979)) (q (w 0xc94411833d0f4a 0x10bc03688ab00e6 0x6fa05dc0070bce 0x125c2f383890222) (w 0x3dc3c580bb03a2 0x208c3d280911032 0x22ac0398325067a 0x179c217800700da))) (q (q (w 0xcc41b340078636 0x1e06f80070262 0x179c21780f71031 0x1ce1cf87bc80db) (w 0x93c29a809d1011 0x524127881905a6 0x20640e7880a8123 0xa4a05dc81f013b)) (q (w 0x8a43d282530ad2 0x33e0de8469008a 0xbb406788e30f15 0x302c176846510b6) (w 0x33e17687c3112e 0xbb44b8892302c5 0x108c1ec85a681c3 0x33c4b380e10b4a))))) (q (q (q (q (w 0x24404e82ed0176 0xf2440740918292 0x1784048409d86de 0x184c2f38471032a) (w 0x203a05dc3890c5e 0x2c9421b80cf8bc2 0x4ea05dc0bb0c5e 0x33c5e282ed027e)) (q (w 0x27405d889506ee 0x33c31780e0813b 0x2740f782f90c22 0x125c107409d96ba) (w 0x1c28983570177 0x3dc2ef842c81ef 0x7bc17c861101c2 0xe742f3862f0002))) (q (q (w 0x5e42ce809d135e 0x18bc00081ef05f2 0xbe45c085b716ba 0x10ea04ec00103de) (w 0x122414d85cb05d6 0x18bc04e862106e6 0x16bc175839c813b 0x7bc17c8b81013a)) (q (w 0x7ba04ec62f0002 0x16a442c40e18002 0x6e451982430abe 0x24a4402885103e2) (w 0x6541ce847105ce 0x27409887af050a 0x3de317800716fe 0x144a088c62f0b61)))) (q (q (q (w 0x18bc0ca839d05ce 0x1140fb41118222 0x33c0dc83b50ad2 0x18bc0ca84711252) (w 0x4c42f38015050a 0x1c5bf82e7013a 0x4441ce862f08fe 0xd62067c62f01ee)) (q (w 0x33c07040f788e2 0x18bc16940cf8236 0x652088c3b7019e 0x2d4208dc62f0e0e) (w 0xb9c103412f8902 0x46c40f802f01c2 0xd1c160411b8c5e 0x38400382e7000a))) (q (q (w 0x274317881f032a 0x352002c11b0222 0x6a40db8675144a 0xf1c51b88ad0d8a) (w 0x145c0b888eb028a 0x200c405841d08d2 0xa142f088050eee 0x2dfc0038195002a)) (q (w 0x2e1c067809d0262 0x142f3811b1046 0x382002c0e10c5e 0x16317800511f2) (w 0x4c421788e51031 0x27600285e7143a 0x1b4067c0010755 0x1404e86470262)))))) (q (q (q (q (q (w 0xe8c0be821e80db 0x87c1568364813b 0x2484067409d813a 0xde03685e1006e) (w 0x2eca036c3210139 0x1a0434d88190422 0x28dc362819901a2 0x1f0c02288eb050a)) (q (w 0x5c42f3842f0b66 0x16642b28076813b 0x2c05988bd11ce 0x23ac14283f90d86) (w 0x16641f5400b82e2 0x2dec2b28bbd0a62 0x239c34086f716de 0x1b0c36286c7117a))) (q (q (w 0x20642ef83ec80ef 0x1dac46187290aea 0xd2414487c31096 0x544155831e8167) (w 0x1d1416c840b05ae 0x17b406e8ad31032 0x23d41a480b300d6 0x2c3e180771682)) (q (w 0x212c3b5809d0756 0x116c4408c0b10b6 0x14d429988ab0bf2 0x1e2c5b3854d02e2) (w 0x1401b85e7085e 0x2e29a85f9025e 0x236c2d981b30759 0xdc3c5884b0ed6)))) (q (q (q (w 0xe2400583e1085e 0xeaa035c0050bce 0x11455680070d22 0x22f434d806b0f86) (w 0x212c3b586c30d8a 0xdc605885b0f16 0xe2400583e1085e 0x1002035c0050bce)) (q (w 0x179c21788ab154e 0x15341ce4077800a 0x3ac5bd8558813b 0x15844f187290506) (w 0x230c5a088f502da 0x1a4458b84ef0d6e 0x23ac00383ab037a 0x1dac022851d00ee))) (q (q (w 0xe2400583e11096 0x216c3c5809d08d2 0x179c21780371816 0x2062035c06b000a) (w 0x16cc06740b387da 0x179c217806b0f86 0x374059406b800a 0x1dac0f185ed0a1e)) (q (w 0x161458283d68167 0x20641f6850f078e 0x105a06ac3491096 0x1a0447386f5175a) (w 0x35406d816f0cfe 0x2cc14680410856 0x2d0447a834904ce 0x11a40b8884b0ed6))))) (q (q (q (q (w 0x1612020c7c30d56 0x220402086c311ce 0x236c2d983370756 0x216c3c5884b0f86) (w 0xf8421780371816 0x142f383890016 0xba2020c06b013a 0x23d40b680eb0506)) (q (w 0x1cbc36486671682 0x10bc425876b0b0a 0x10402280770bce 0xf8404e846900d6) (w 0x1e2c605885b0016 0x142f38389085e 0x14040c6400b806e 0x10600281d9006e))) (q (q (w 0x6e402082290755 0x7643d2885b008a 0x225c2ff87c308b6 0xa7429989690b46) (w 0x143c588ab13ae 0x1060058131006e 0x1842035c4750749 0x10400581310bb2)) (q (w 0x1de0da84ec8083 0x191c2fb804108e1 0x4c2020c00b0262 0x8aa04ec00b0c22) (w 0x2c098806b000a 0x1d624b807480d7 0xeac003885f0f4a 0x1f0c2f0818d0122)))) (q (q (q (w 0x179c30885f5004e 0x225c03580410c8e 0x14005813113ae 0x2c0988647073a) (w 0xf52005c09d0bb2 0x153407b40278a9a 0x1f0c0f882428083 0x4c41f0842f1032)) (q (w 0x41d582e705f2 0x10400580050bce 0x15342dd4027804e 0xbe40674027804e) (w 0x216a035c00b0083 0x4c421780a31666 0x142f3802700d6 0x1c06740278a9a))) (q (q (w 0x2c0c3e14027804e 0x41d585b3000e 0x4c4217878b1156 0x10bc2d180370bce) (w 0x1ac09880050bce 0x6644404091804e 0x2064116885b008a 0xb9c06687c3050a)) (q (w 0xf8406785b3000e 0x10bc3c5800b0122 0x4c400280370bce 0x1622048c02700d6) (w 0x280204ec007050a 0x22040dc846901b6 0x3bc02c83e110b6 0x206404e88ab0c76))))))) (q (q (q (q (q (w 0x2c00382e7050a 0x9c01b878b02e2 0x4c421780910f4a 0x27600285e700d6) (w 0x2e4013817107f1 0xdc3c5809d0756 0x4c421780910f4a 0x28e00285e700d6)) (q (w 0x9c02c80711155 0x1e943c583ab0172 0x179c098842f0122 0xdc035809d000a) (w 0x6f42c083e080b3 0x16442d8235034e 0x5c404e83ab0146 0x1e9401380370f16))) (q (q (w 0x1ac098842f0122 0x71202cc0050bce 0x2c7c35b89e302aa 0xbf417883ab1032) (w 0x2443d280590f86 0x1ac098842f0f16 0x1401b800b004e 0xb7c1e540058bce)) (q (w 0x1403e400b89e2 0xb0c2cb84ac804f 0x29c24c40378616 0x1ae2b48be680b3) (w 0x26f43d180050f41 0x66c1e8834280e3 0x88a03ec35f0066 0x111c29b409197d2)))) (q (q (q (w 0x9841dd409d84b2 0xb44002809c8147 0xd542ac409d86be 0x2ce0638592814f) (w 0x2e601e81a10951 0x3d2018c4770061 0xbe41ce40838106 0x9e01388a481ab)) (q (w 0x1c206dc30100e1 0x1403940cd819a 0x38624f807081bb 0xe7a060c0c100e1) (w 0x39426d40eb800a 0x39426d883481df 0x9c2f3842f000a 0x3de00288a281eb))) (q (q (w 0x1c2088c42f0291 0x10d414b411b830e 0x4c62698948825f 0x1efa041c08306a1) (w 0x506476813f81ba 0x5c3d68015004d 0x562f382e705f2 0x2b9200bc42f106d)) (q (w 0xeac3fc41458002 0x54e002899082a3 0xc44189823100fd 0x5562b184e480ff) (w 0x13420b1c5a10381 0x80c154416f8232 0x308a0bac2d705b2 0x5e6002854f002e))))) (q (w 0x12a20bec0e50d2d 0x10641124187887a 0x4ae0958026831b 0x2152041c4770105) (w 0x147444941918a2e 0x656615800510ae 0x6540ccc0050bc9 0x1a182e6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,136351723749416),(2,2040049),(3,16711589932),(4,1327236),(5,8892407133596888637542),(7,9887797121270665052173),(8,309515537891821253384846254088),(9,802269773511268712308472545305),(10,9187311814155498094632),(11,136352327786616),(15,125357748953229),(16,7121271958905895845984),(19,2080894),(20,71946574880161485753076496610791489560),(21,4612231007312975994905),(22,4612122903329330618397),(23,9445881516147971907686),(24,905324142563500185),(25,1153058409173942374),(26,74962256316237807839781032),(27,614076294861685644914402197548),(29,84628054184646193965113349),(30,132506789388390),(31,180759195041015678651917811721),(32,16711688377),(33,732891939054826204498636382225),(35,36573585112554985096347657),(36,7084238822330750910504),(38,497709628789835538729289326688),(42,13134644787616005070884),(43,12550840364),(44,515041394060995091872334577800),(45,125907840032812),(46,900812294652559497),(49,846777897162473512),(51,36573843402999164513419293),(53,1878069770868981805),(54,77380144655277339954290841),(55,138550679928953),(56,1277980),(57,1966120),(58,37782658542149350088581149),(59,29319144589005041095122969),(60,154489504727128),(61,1139547610291904681),(62,616564265711157629992312275046),(63,52174348958162770623602810949646548998),(65,7416460412976784154726),(66,824257699197952052),(67,32521177040196266930756984002881891498125219856420),(69,11678236816),(70,12215287860),(71,693303852728149318016837033992),(72,628948804444712779973511151718),(74,16643981367),(75,12886376512),(76,84628054144112147782852616),(78,1144051209919201382),(79,9187509983536232071320),(80,77378373754336014710923415),(81,1148554806526419040),(82,5192893617573557357046250717380705),(83,17614096549201299612075528565802795014),(84,131945086525463),(86,1932058535269662739),(88,85837127659278206108901395),(89,103366240968748),(92,16175112294),(93,37782732347153237575802909),(96,10268876828),(97,1031424932129742981),(98,824258248886706329),(100,207266331238429),(101,70124486700667224745820204),(102,12147925020),(103,2039988),(105,163424709612943488351884935172),(106,1153058406757998688),(107,616549756904145224722101239911),(108,2031719),(109,103366240075804),(110,2039848),(111,12148056108),(112,14831845404),(113,12215107735),(115,250085953230210760012963512345),(117,2039977),(118,309514329519228298589714415624),(119,131954348597368),(120,90673421233555328924459044),(122,17047691417),(123,16913473660),(124,1393934065102628239501694128520255545387679750),(125,990910676351598740),(126,130855306838118),(127,89464348029142593159110664),(128,1085498367717720166),(130,140203907137638),(131,1414200105942376477),(132,1116958682647953433),(135,74958086852117661686669337),(136,12885942392),(139,869299193969549478),(140,855785096552423587),(141,88520954478620),(146,1148557009912004761),(147,41376927454870847589478084065042301030),(148,15705120965),(149,2080833),(150,77380144857964063338397841),(151,9408924955614798200928),(152,127558718398645),(155,140203907735654),(157,72844901930778955745706080),(158,1139547060871864440),(159,11275272232),(160,1376296),(161,9150454358654260805672),(162,12215287929),(164,12885884992),(166,9298028307393767505964),(168,12080578612),(169,139104396091512),(170,13134563722822712401956),(171,1153058407294222432),(172,14966841441),(175,1441187618846138397),(176,100617462030484),(177,1085497268340514991),(180,1441187617638162449),(182,1441187617638129681),(183,887313592546156709),(185,2080889),(186,7010591510957185433702),(187,15301812324),(188,141303418388576),(189,88521357631584),(190,109959283679257),(191,88521357598816),(192,106114550341728),(195,1085495068914663526),(197,88521223315552),(198,1071984270032412774),(199,88520954880096),(200,1080973868778971177),(201,77380144857966262831267884),(202,1026930674257174569),(203,12282405033),(204,132507057823864),(205,77682671442750254937022566),(206,1860009738398629923),(208,9372031487260199034921),(213,819750800968704165),(215,871584749285534693342904033305),(221,1148550408882143328),(227,37782510824075523948445708),(228,881503981245039526144649830436),(229,130857454583910),(230,99517145063468),(232,99516876611628),(233,1474681),(235,8892154901776957227052),(239,125906363687014),(243,8412471993069535789101),(245,16711688345),(249,16643981415),(253,100616656707686),(255,96218475946086),(256,100616522457190),(257,100617059360870),(258,819752450236145826),(263,4612149944720518651945),(267,1603340847951945795),(269,6368840042372337305821100747309060),(270,136902688047206),(272,9445872512800632160376),(274,130857454600294),(275,136904768561336),(283,37783396429922298933616672),(284,127556637737062),(285,15385147564608570368041),(286,77380144776890474221011040),(287,72846451448269549241393196),(288,37782658519626953905217568),(290,130857454321766),(291,837765199679471661),(292,1053937981793255469),(293,1053944579064422445),(294,70729171052466017311842349),(298,131953543364757),(299,1153060608599924780),(300,136904768544952),(301,140754468479020),(303,16644964534),(304,141304358969440),(305,1031427680908894356),(306,8892402609102311964774),(309,130855172620390),(311,1139516820744904867),(312,100067035119783),(317,16107618425),(319,132506789159014),(323,90673421170501635002310673),(325,905323042246492313),(327,12885893184),(328,129757741654118),(330,132503030710316),(332,132503030800542),(333,132504104607902),(335,132503030800428),(337,132504104607788),(338,9150634524630863642727),(339,136351656697976),(345,1139516820879220884),(347,128108473950310),(348,132506788896870),(349,89464975092333711976595481),(360,136904835899494),(362,623992510409806742201983352877),(365,75264487757630118777127015),(366,95668317429856),(367,132507192090726),(372,1783450743219552262),(373,1153061708312879201),(375,136347495350312),(385,1153058406757900390),(386,140203773485158),(387,140203772993638),(388,1139543212581232742),(394,105565331071040),(396,141304223703104),(398,851283137400242204),(401,100065759666200),(402,103916399665196),(405,103916399468588),(406,139100906020908),(407,8892402610752518905958),(408,106115557138476),(412,127558718095404),(414,103915996815404),(415,139100905971756),(417,1121526064956604518),(418,7084401006900703100973),(419,9298023808194401501229),(423,1085498364362252390),(425,8560181062994285052006),(432,1153061708513927270),(433,1153058407294640230),(437,9297920205607601356854),(438,1148550409621086310),(442,842273747377504358),(446,140754200109158),(450,1139543212245155942),(451,5608377720133963186200),(453,1085496718383169638),(455,855784545454309478),(457,12986944727089064575008),(459,869299743591006356),(460,14499631789826468495405),(462,140754199969888),(463,1966249),(469,16711581748),(476,633898146086073738915277381728),(479,1085496716101468262),(482,1116992224732946552),(485,15705350341),(486,77380661380311125581176934),(487,4612172460517820334109),(493,1116992224263053432),(494,8892159406476096503910),(495,140754468815036),(497,77380144857966260213563436),(498,1966260),(503,1765436344710070278),(504,1841997538375368710),(505,139104396091436),(507,1917132),(509,106389493953195183352422432),(510,9408668240538890272870),(511,828762947690102886),(513,128452353245149422426816524),(514,8560181062994285076582),(515,8560284664479895593096),(516,15906717917),(519,132507056963628),(522,1117002665797935145),(524,125907571744870),(525,824251650742321176),(527,132506520420454),(528,855784546662424678),(530,9445732883617782431840),(535,8523808833),(536,132505178579040),(538,132505178546272),(540,72846340893919642593206417),(541,132505178087520),(542,1085496718383431782),(543,941364485729419361),(545,1148550411701239910),(551,1062975417483559014),(552,9445818455309774594144),(554,614076294861685644913328422956),(556,1153060609002537004),(559,810740851927334964),(566,5202544838116364361764),(567,14564270176),(568,16711884896),(569,14563876960),(573,1474612),(574,119310501748832),(577,1121522214451314790),(578,16980516960),(589,14832738400),(590,16980353120),(592,12148088997),(593,121509793472608),(594,139103053258848),(598,12148031637),(599,1135028615823720545),(601,101167217844372),(602,106390158035981287140098077),(603,10201538584),(604,125906699329684),(605,9445872512797074456620),(607,140202699120736),(608,14966571105),(609,77380144857966264442232928),(610,12148088985),(612,12986944727088527310875),(614,9445818464105128927276),(615,122610379268192),(616,13221798050),(617,15369412773),(618,9445732885817342951520),(619,855787295844008087),(620,9445732885817342558304),(622,1153060609002479660),(623,9445723876418527690848),(624,92919000907830),(628,1966201),(633,9298239934241566007341),(636,102816484991020),(637,1085497268340342886),(638,101167217844377),(639,132507057872940),(642,127558718529717),(643,10957928986918277980201),(644,130307497500716),(650,8855504637150434525229),(655,9298226494919463764013),(656,130307900350508),(657,106115020169369),(658,869297544769216660),(659,132506789142630),(660,99517144965268),(661,869295345544495252),(662,824258248953856148),(668,9298240007368015970349),(670,140754200092774),(671,8892235966570250313772),(672,842272647127662636),(674,9445818454209255964768),(675,141304358510688),(676,141303955857504),(677,56826413396897592673140780),(679,141303418986592),(681,141304358903904),(682,1026867997060702245),(684,262470491963644309505084358662),(685,842272647127703596),(694,68726255165485),(695,77380144857964063808102558),(697,869295345544495148),(699,855787295844098092),(702,262473817026188621641226010630),(703,869294245227429932),(705,1116992224464142380),(707,1153060608398893261),(709,131403116503085),(710,53171270007002193249724695823788646406),(711,1445712661769125924),(712,846777347407683628),(713,103366240927788),(714,1058437182904361004),(717,32039854976034099578814468),(724,140754468831328),(725,140754468872412),(726,1144046262788374702),(730,824258248953856152),(732,1153058406086910048),(757,842272647463206956),(759,1117018613817319544),(772,9445818464107075084332),(778,95668317397088),(781,1071984266945306726),(782,1031434278112927846),(809,14499438098204019703812),(810,12080046132),(815,563005484932964397),(816,3481897),(819,3547417),(821,3219725),(822,1139539363417817152),(824,9150400301163202388088),(828,3547437),(829,16912449657),(833,1135006622772535420),(834,1966135),(837,3416349),(839,3547421),(841,3547433),(842,13134563722822712401961),(845,3449129),(846,139104127287360),(849,3416365),(850,3481901),(860,3547445),(861,3383611),(868,3547457),(871,3252549),(873,1441187617906696224),(878,9297978736455878959163),(881,1117025214644813868),(891,3514721),(894,3416421),(895,3449189),(896,1715930838636208164),(911,563009331411796000),(912,12215083159),(922,85838345315541998721253396),(926,1139543212782157876),(940,563006585048506409),(974,16644374568),(1015,176479737282648),(1041,12483231802),(1045,128656552230976),(1055,16912908412),(1073,136351656697910),(1074,1026930674324283433),(1079,138554170245244),(1110,31434469602905265302405128),(1119,16644489336),(1121,3449141),(1124,864796144299327633),(1126,3481957),(1128,905319193217540233),(1139,3416445),(1141,11806353092075116109849),(1142,11275280424),(1147,169331569106985),(1148,140754199945369),(1152,169331569106989),(1156,101167217803417),(1157,1080973869852729385),(1158,139104396091596),(1164,9297992278594801811496),(1165,299612925157436709688140177437),(1168,136904768397465),(1173,127558718529700),(1178,1153058408301519029),(1179,77380144857964063808299177),(1180,833265447134494760),(1181,7416419879478747119752),(1182,990910678432129177),(1183,1153060607593291957),(1187,833258850064728116),(1193,1121528261026250804),(1194,846777897163497635),(1197,10330847766002486419464),(1201,11806353092076055748637),(1202,864790645600198720),(1209,208915598712877),(1210,4464580488581832114208),(1229,13134644787066249257001),(1232,17047683192),(1233,1966183),(1234,1711436584656273453),(1237,846777347407552660),(1240,132507057823948),(1242,824258248618221716),(1243,851279843697311788),(1244,1441187619047579689),(1260,89464311135655545251635236),(1261,4612172442925231693872),(1262,1693419987324706841),(1263,1693419987324903497),(1266,36573843362444225194147860),(1273,544992735422488612),(1277,578522563950095689143619753083571020406825),(1280,2048741269480400219812491260272662),(1281,1441187619047448601),(1286,125907840041101),(1288,36573843403007410850627613),(1291,14966800539),(1293,106115490029721),(1295,36573843362462368478339104),(1297,4612231009513542885417),(1305,32644797613767974040444964),(1312,77380144853462115059105968),(1314,7121289988698977632404),(1315,208915598680093),(1331,563009333223661604),(1332,1630311),(1336,1491065),(1352,1121499673590669476),(1353,1121523865061089461),(1357,101167352037528),(1360,13134568226422339772457),(1361,982954919004692093314195931142),(1366,89464237222583958203867144),(1367,1153058409375342775),(1373,1474687),(1374,16644038776),(1376,11068816619138860818468),(1378,1121496924676415511),(1379,1135006622973657132),(1381,1062977070777671843),(1382,141304224292990),(1384,1441187618846269481),(1385,1441187618846138393),(1386,141304223744096),(1387,869298094457921684),(1388,1261056276323049479),(1391,1441205211435089949),(1393,13134568226422339739683),(1395,16980484325),(1399,131956764745893),(1403,125906229436460),(1406,72539460291987127899766800),(1409,37782658542144952042070041),(1418,9445872512800631783544),(1420,563007134804320297),(1432,1044961021121700003),(1438,1878060425221546020),(1439,32644834507252272699047944),(1443,65288709594695617777664136),(1446,633902376219525147458331271326),(1448,129757943210201),(1466,12886392896),(1469,208915598680155),(1494,208915598762085),(1496,10604470301),(1505,141303955857534),(1518,1135006623242428540),(1521,101167352037535),(1523,229256563884124),(1524,1638599),(1534,136355146989688),(1535,1067482317055287450),(1544,1711436584656314445),(1547,169882935926829),(1549,9445818464106941358256),(1553,1157561452132761696),(1554,140754468577468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444776 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8920d4c2710ab9 0x1420a81a10016 0x2e0b981950a16 0x52404e82ed0121) (w 0x22840ca812b0412 0x2e005819102e6 0x142c11380410291 0x2e00581730256)) (q (w 0x2682020c00102a1 0x208a005c00b02e6 0xbdc03640918a4a 0x208c120855a80db) (w 0x27624b802d02d6 0xee425f88d1168d 0x20dc04e81790c2a 0x31c44982c505ee))) (q (q (w 0x7fc0cf84771662 0x142c1978443102a 0x4ae00588a1026e 0x81401783471355) (w 0x5e41e686e30886 0xbe338812f086a 0x26d41fe84d10871 0x12c203412f85ca)) (q (w 0x134422b8009095e 0x8241c4802f013a 0x4c4449811f0bfa 0x19c423b812f102a) (w 0x142c00588a10256 0xbc1b68836805f 0x2052005c8a10016 0x160c4da402f805a)))) (q (q (q (w 0x13c0c7810a813b 0x4ae09c8070809f 0x272027c47d009d 0x19c4162409d818e) (w 0xd845a68104825f 0x9c0bc83890376 0xbc4534105885e 0xc9419f80711046)) (q (w 0x744484402f867a 0x40a097c583025e 0xa9409b41038e42 0x308c21d81930b9e) (w 0x4c64508081004e 0x2e288800b0329 0x41209cc6e31141 0xc9401788a10bc2))) (q (q (w 0x4bc17b88370166 0x1712017c09d102a 0x141c556409d814a 0x2052052c837008a) (w 0x942082c83713b6 0x8cc571819d0416 0x18dc175412f8372 0x29120b9c027026e)) (q (w 0x14448418f83b6 0x154c01341919126 0x8344ad82c6833b 0xc9c03841a1834e) (w 0x6d619580708367 0xb8408b80a105b1 0x211c00288448143 0x1e1c0028784836f))))) (q (q (q (q (w 0x6fe07b88a68377 0x1d7a0e0c5e11029 0xe320e2c763000a 0x1c20e7c283069a) (w 0x1442a41d985ba 0x44c05641db90ae 0x44e239893c815b 0x6520f0c41901f9)) (q (w 0x1c017419590ca 0x78e0028952805f 0x13ea092c12501e9 0x1c2c141ef8ae2) (w 0x5617e801483e3 0x1b8a051c0a301e9 0x1458a40f5800a 0x7f617183dc83ef))) (q (q (w 0xee2026c2cf0099 0x146c47641ff88fa 0x1f6168807c840b 0x1152103c3a90b35) (w 0x1c01b420b800e 0x8463138026806f 0x9a10fc629004d 0xde401342238c6e)) (q (w 0x4de09b8026844f 0x9a114c59f004d 0xdbc013422b8b4a 0x8c61b48026845b) (w 0x9a119c307004d 0xdfc01342358702 0x90e1b880268483 0x9a127c373004d)))) (q (q (q (w 0xc14013425386f6 0x986130802684bb 0x9a133c547004d 0x18840134275897e) (w 0xa0e30f802684ef 0x16b2013c625004d 0x2fc038428d8c26 0xa4e1998070817f)) (q (w 0x1c214bc33b00e1 0x12ac038429d8682 0x6160c280708543 0x1c20c1c18300e1) (w 0x2f403841898312 0x1a60348070817b 0x1c2154c4a300e1 0x62c03842ab894a))) (q (q (w 0x5ee0bd80708317 0x1c2156c33d00e1 0x4cc0384135826a 0x4ce08f834680e3) (w 0x4a208fc11f0689 0x13540a782991482 0x53e21a85450a86 0x9da157c5df026d)) (q (w 0x13fc0c942c18456 0x5660ac8282859b 0x155c56542d384ee 0x72c1a98279051a) (w 0x8e616880050472 0x35e54882e701ad 0x42a13cc25d01f9 0x492025c04b017a)))))) (q (q (q (q (q (w 0xa8430740bd85e6 0xa361138026824b 0xb7606080e108ad 0xc7a173c22704ed) (w 0x155c11242eb9762 0xbc613f84c2844b 0x4b2132c13704c9 0x1304242412d84fe)) (q (w 0xfbc1cc84e285e7 0x49614b812485fb 0xf42c382df0139 0x27624283090af6) (w 0x7da14bc1530c15 0xc063218151066a 0x125403283af0805 0x174418040658ad6))) (q (q (w 0x306c48643058002 0xbcc14143078b8e 0xc1409b8277049e 0x11341cb42f38c86) (w 0x88c13b82430356 0x93c13b41ab826e 0xc1609b82230536 0x6ac00285d11579)) (q (w 0x10d413f83e88613 0xc3e11682768617 0x15ba188c4111361 0xa0c13b84cf02b6) (w 0x153c49b431b8572 0x22a193c543086a 0x1022121c24f0486 0x16409d432b8aae)))) (q (q (q (w 0x80c2df85bd0302 0x845f48a9b087a 0x2400c801d0616 0x112c222834f058a) (w 0x102419582e1089a 0x6ac2ee88628033 0x1421e83bf0572 0x149c00ec0190812)) (q (w 0x2fa419383088043 0xcac00e8021048a 0x762ec80198032 0x702010c4ff07ed) (w 0x122c10780598006 0x121400288a70032 0x5440e18a668277 0x157c2458017003a))) (q (q (w 0x229c0cc889301ea 0x3d200ec485000a 0x140cc88930276 0x9e209dc00102a2) (w 0x6e4142821303d2 0xc6a0c0c20f032a 0x6ae3df80030382 0x2ff42ab81790302)) (q (w 0x1cbc349801d0822 0x3d409d88370c0a 0x1445381991126 0x6062af848b090a) (w 0x2ff42ab81790355 0x6ae002801d0822 0x1340dd816501c1 0x9d41a48383071a))))) (q (q (q (q (w 0xa0c13b824504da 0x83c142827f0b9a 0x1b240c084350356 0x157c24586050e5e) (w 0x10445fe855702f2 0x20dc00e81991126 0x1445380f50276 0xb9c45f404d890a)) (q (w 0x2ff42ab801d009a 0x76208800502f2 0xc6c3da404d8baa 0x7402685d3033a) (w 0x1214208851f0aae 0x8207ac4110042 0x26e441640218822 0x2f9c3f886c30032))) (q (q (w 0x9dc1a4855514ce 0x155c0ce855f0916 0x174c24284110a3e 0x7407a8021009a) (w 0xc4400e84850cf6 0x8612082768033 0x6600c85d10039 0xd7410d83b300fd)) (q (w 0x142e888a6803b 0x7a407e404d890a 0x68c173824681eb 0x9e42ae816304e2) (w 0x67418d82f104ee 0x126c43782df009a 0x229a026c019090a 0x108440b40fd8bae)))) (q (q (q (w 0x6060cb88168277 0x164a0cbc01f0255 0x25d20ccc0cd055a 0x4c27341a388d6) (w 0x6ae2bb84ac8027 0x7060b286d300e5 0xb0a10dc485073d 0x6ac2f54247819a)) (q (w 0x11404782ba8357 0x65e0cb82dc811f 0x2ec2136c9550d05 0xafa138c31f0102) (w 0x9da13cc331158e 0x9aa15dc1370446 0x9da0d4c25d0352 0x423d42df826e))) (q (q (w 0xc4636e88248613 0xea032c42900c9 0xc940d5403b80f2 0x24ec0a580e280f3) (w 0xbec02980310516 0x14e05f82be8063 0x38e2ea85d706d5 0x13720a5c2430575)) (q (w 0xd2403c41ab843e 0x7d45f180ca80f3 0x734171852d095a 0x234412081188197) (w 0x12e025810b03ce 0x60c045824102e9 0x4662c582d68217 0xb620bac24105ad))))))) (q (q (q (q (q (q (w 0x13c0454183844e 0xb940b78112809f 0xbaa0b7c0c7136a 0x1cbc33c8251045e) (w 0x5de0bb819083cf 0xa0c13b824f0981 0x7d62a480d48323 0x282123c293048d)) (q (w 0x178409b40a1845a 0x40608082448517 0xe8c1d3824f0535 0x88c17b8293030a) (w 0x9161be8194830b 0x1302118c23104ed 0x93e13b8283046a 0xa6e00f8a1700e1))) (q (q (w 0x38423980c1032d 0x7fe13a81fe832f 0x4b6111812d0295 0x22c0a5c2530581) (w 0xb060ca8072857f 0xe52051c2ff0145 0x1c0c014c6c90052 0x8a4178899b0a22)) (q (w 0x137c154801917fa 0x6e408d847d086a 0x3944508179050a 0x13640d9829a8553) (w 0x38423981970226 0x1efc45081790552 0x2fc01780a3106e 0x46c0bb800102a2)))) (q (q (q (w 0x40c11480208537 0x10ec00d882b0116 0x136426f83c304ea 0x1c441a819d047a) (w 0x304070811b003e 0x151200dc47305ba 0x38400d8835033a 0x474038401b8236)) (q (w 0x7c13a81b50207 0x6742a284d9032e 0xb7406080e10236 0x4760cc83e508e6) (w 0xa14014870300a9 0x8140a080298372 0x5dc14d801b023a 0xa74307401b81ca))) (q (q (w 0x47656a82ab00ab 0xf9200dc01b1145 0x6c56a82ab00aa 0x22c0a58a168037) (w 0x7c21d827500e2 0xb742a284df09b2 0x67407080c108e6 0x10200dc11b0036)) (q (w 0x154020401f8332 0xafa038cad50556 0x137c26c843b04ea 0x6643fd40c1833a) (w 0x7c0cc81d28237 0x6e4236812a832f 0x4ae0bb8569050a 0x228440982610b71))))) (q (q (q (q (w 0x6d62b4828513b6 0x94c3518ac1062d 0x62c1ca808b0d86 0x6cc095815d02f6) (w 0xa140dc81b51046 0x33407081770ad2 0x5240008151032e 0x8611580208257)) (q (w 0x5dc0ca80a510ad 0x8440a40a5800a 0x5ec0c585e30116 0x38443e80a50a8a) (w 0x4ac00281790376 0x1c40df81970036 0x862010c28f0037 0x1b0c34c86d301d2))) (q (q (w 0x6e451180290476 0x228a014c2850a36 0x6c01483e5023a 0x1c60108177032e) (w 0xa403884850cf5 0x5dc0cb801b0042 0x2240ff401b8282 0xa614781488043)) (q (w 0x1822038c2270aed 0x46418f4089859a 0xf0a074c2e7044e 0x22a027c241009e) (w 0x9846114119846a 0xbc4206851e823b 0x4dc13f830b0716 0x2e00581768257)))) (q (q (q (w 0x84a0aec40f0325 0x4020bcc1b90a0e 0x28cc09b817903d2 0x5e601785690372) (w 0x26ac0998bb101d1 0x3a606382e5018a 0xa1407481791029 0xbc00588a11846)) (q (w 0x6c0bb80410146 0x74c0bcc5fd0052 0x62e06f89b482f7 0x1562074c0c701d2) (w 0x3a4538419395a2 0x67427441978bfa 0x5e40bd8197036b 0x121445041798036))) (q (q (w 0x544051817b914e 0x572051c1790002 0x118442c84350042 0x27cc0ce848510fe) (w 0x27ec534808682bb 0x7a442c84350256 0x3fc10984610072 0x1ad433088cd13e6)) (q (w 0xabc0ae88f7050a 0x6743fd81bd10fe 0x5e423983e5090a 0x28c28d80290bce) (w 0x6a4437403982ee 0x10d42188be9054a 0x21e0ce85cb0b8e 0x21bc2e185d30879)))))) (q (q (q (q (q (w 0x84228842517d2 0x21c14a817f04ea 0xb242f38473081e 0x302010c28b033a) (w 0x174c026814b0c2a 0x402043c19d08e6 0x44c16384d1033e 0x21c09985e1009a)) (q (w 0x84451828b018e 0x5e405180391146 0x121434240218036 0x67407440218042) (w 0x13a026c8a3102e 0x3144da816f0046 0x204c089840d05ca 0x2b54242849d0b52))) (q (q (w 0xe40638021009a 0x252010c01b02f2 0x29a011c309000e 0x1a54248838d04d2) (w 0x1ac362828704a2 0x1a6c1d786a30dfa 0x11455680110d32 0x17cc0ab850b03b6)) (q (w 0x5940e281b708e2 0x15a414281b91466 0x5dc0dd8023012a 0x4600d80290042) (w 0x90414a81310115 0x4dc1788277046a 0xc2400388a10272 0x126c22b4023823a)))) (q (q (q (w 0xe623783f70252 0x222026c00701b1 0x90411a808b0876 0x134011404f84ee) (w 0x8e1848007102a 0x13645085b91025 0x11bc178801901f5 0x4cc25680a5058e)) (q (w 0x17f409b82e7069e 0x1440a80230376 0xc2408e8011009a 0x1406c801b0042) (w 0xc2408e8011009a 0x174c09b804e8023 0x8e0088a7109d2 0x8c11b8165096d))) (q (q (w 0xa401081770022 0x4600881b50036 0x13200dc4631401 0xc2445f80050d0a) (w 0x16e40bd4021823a 0x441848021023a 0x19ec24284e88043 0x374008c0110042)) (q (w 0xf8a008c0110f3a 0x7ec1324021826e 0x17542eb80488047 0x7e40ba40498292) (w 0xbec1568052809b 0x251c27e404f839a 0x14e008800102a2 0x1ae15680cd0415))))) (q (q (q (q (w 0x5613080150739 0x252043c3c5058d 0x53a044c209002a 0x54200cc46f0032) (w 0x4402980010112 0x54400a82ee8113 0x82402980890002 0x131400840158022)) (q (w 0x52029c01503a6 0x420d40898bae 0x29609b861a8147 0x14c04480a30eed) (w 0x2f7416340538022 0xab42c840a38366 0x29e23d806b80d6 0x8a400c816304ed))) (q (q (w 0x151401c845703b2 0x67406680e108de 0x174c0118a708033 0xc241cf801917d2) (w 0x29c200cc0150022 0xc2407281cd0b6a 0x1c7c1a484208047 0xc242e9803994e2)) (q (w 0x640b280230ad2 0x5402981770022 0x6043fd40158052 0x440008089002a) (w 0x1e1a008c0110436 0x35200ac007005e 0x66008804104ce 0x252011c0150081)))) (q (q (q (w 0xcc4050402f8032 0x22840f982ba80a7 0x440178815045a 0x9d45d840198032) (w 0x2262e982ba805f 0x13a2060c22d14e1 0x6400880c10112 0x6608681348023)) (q (w 0x183461285570a29 0x3060d983168113 0x205406ac0051025 0x3a647b87e481bb) (w 0x1ae407488f70ca9 0x8bc06040e98e3a 0x19e44dc82510692 0x6e44b9872f0d92))) (q (q (w 0x3061428569079e 0x208c4ed80d50209 0x5414285690182 0xa4008817714e2) (w 0x79c4d240c18612 0xa1411381b3092e 0x11dc02540d58ad2 0x3ec0ca8b1881f7)) (q (w 0x35409987590216 0x3140088177002a 0x69c17280291356 0xc2406080c7136a) (w 0x3ee063818a81ab 0x119c085804b1099 0x174c1e7845b08ba 0x3ec14285691446)))))))) (q (q (q (q (q (q (q (w 0x31c17289b501aa 0xa40088177018a 0x6ea025c3090182 0x6fc025c04b096e) (w 0x12e0a0804b0cf6 0x146c23580c90bd1 0x5dc581801e8183 0x3a42f4401f8022)) (q (w 0x135a06ac46b0a36 0x39418e8183044e 0x2b4c0c940e98002 0x5b45bd8bad1822) (w 0x1fac06a80e90fce 0x179c00080e5061a 0x1c4c47386c91446 0x17a438e866715b2))) (q (q (w 0x66423581710a36 0x5dc00f846b1446 0x7e02580290022 0x2b8c5518701148d) (w 0xba439486ff036e 0xac0e2816d02be 0x1a3c05886c915a2 0x5c424b8a470e5e)) (q (w 0x48c007873481ab 0x15842b38559022a 0x291c397868f092e 0x9a007c3ef0cd6) (w 0x3542888137035e 0x57c5688349001e 0x1b2437b8a0302da 0x208c523872f0e5a)))) (q (q (q (w 0x6dc00388a100ae 0x5440b88177038a 0x3e00080110056 0x3c1428569079d) (w 0x440bb8029003e 0x408d400f8096 0x229c28d81a2803f 0x5dc00f828501ee)) (q (w 0x12c41c801102e2 0x258c4db401f801e 0x35641c8817006e 0x146c2f48b3d0e25) (w 0x4c24a83fa81d3 0x1b3c009c0e9011e 0x2b441a482e90342 0x2b7c0af897502da))) (q (q (w 0x5c43b38057104a 0x1c7434986670d92 0x1c6c37b87130dfa 0x5dc28d846b0bd2) (w 0x1fec00388a70022 0x5c400940578002 0x1bf438e86930cce 0x17a438d86f70e26)) (q (w 0x194a009c51b08d6 0x4c0d6820d0132 0xd2417483ef0d9e 0xe440b68ad315a2) (w 0x35402b89b712ea 0x17a438e86c90cce 0x229c28d846b0076 0x1d9c0728177000e))))) (q (q (q (q (w 0x1fec00881711092 0x3c02588390002 0x11ac48d403b803e 0x228c00288a70a36) (w 0x3c41c801f0076 0x504025801102ee 0x19b4114824e801f 0xc6441a869d0c16)) (q (w 0x440a4801f96ea 0x87c450403b801e 0xcfc06d404b8422 0xcfc059878480af) (w 0x23e00783090356 0x87c000873d0c15 0x26600782a107ca 0xfc57e80b50159))) (q (q (w 0xd5416581db0086 0x7241c6836303da 0x276407f82130d2a 0x198435288cd0d8a) (w 0x240435b86b51186 0x2f42f988130a16 0x6e4142800508f2 0xb7a01fc04b036e)) (q (w 0x1b144ec838d0692 0x240435a88c30cc2 0x4f411482e7102a 0x7dc08f81530c16) (w 0x6ec025803f1142 0x5dc0dc828502a2 0x2640e9801102d6 0xfe01d808f001e)))) (q (q (q (w 0x10e02582a100a9 0xfa02ac08905a5 0x29c2021c00f0086 0x10c06683871356) (w 0xfc15885fd053a 0x56416f4043801e 0x7bc1104099826e 0xa0c0ad838304e6)) (q (w 0x20542f0813705be 0x2b60fb832911f2 0x4f426082290505 0x2b406282970167) (w 0x4401f88f91142 0xfe007804b0376 0x24c24784c90245 0x1a54023820700c2))) (q (q (w 0x1bf437b800d0392 0x1b1c2c7868b0d46 0x19c36988ad0d86 0x5ac01f851b1236) (w 0x23c14281b90086 0x3600881770076 0xee19f80070975 0x76c23480a91401)) (q (w 0x1784002817706fa 0x6e4142801102e2 0x40a8804b0076 0x2b14073403f82ee) (w 0x11d443d81db0036 0x1401f8813126a 0x6e4142801102e2 0x40a8804b0076)))))) (q (q (q (q (q (w 0x8d413b401b82ee 0xa5c09e80b30452 0x228404a88150022 0x3c0a4804b0036) (w 0x6ac04b401b801a 0x1b44009403b906a 0x5a41f883490342 0x73c5698adf1422)) (q (w 0x1c743338ad90d92 0x11ac0b8851b0bd2 0x13e403880088027 0xdc02b80131042) (w 0x423d81ab067e 0x3c00881770076 0x4e00680e50036 0x4c00f8171143d))) (q (q (w 0x3400d851b08d6 0x36007801102ee 0x3600688ed027e 0x3e3bc82090091) (w 0x1c4c4738a4700d5 0x52423580e50bd2 0x14340eb83148027 0x3c1cf80970026)) (q (w 0x440bb81491072 0x175c22f400f801a 0x17542eb84e08027 0x33429683228037) (w 0xde24b8606803f 0x277a009c0010025 0x13c009403b8192 0x73400f40138076)))) (q (q (q (w 0xec00980010eea 0x150c06583228027 0x400d87750ef6 0x4e1cf80230026) (w 0x43bb80cb0ee9 0x14fc402401b8bae 0x42eb845f0196 0x6c28c850b073e)) (q (w 0x5dc00980230a16 0x32009c00d0022 0x38c00988a701d6 0x4e00680130f12) (w 0x2bc2a5805f038d 0xc9427c85410012 0x1ac016882300f2 0x8240a882ef039a))) (q (q (w 0x29200dc00101ca 0x175c3f285d30572 0x6c01580a6803f 0x341cf80eb053e) (w 0x4c008800101ca 0x1c07e400f801e 0x6e00087fb0027 0x6c40b85d303ad)) (q (w 0x1fec00388a7073e 0x3e0068001001e 0x6e21f88c904ed 0x6a011c459073d) (w 0x8a42e385cb0a86 0xcb430584a7027a 0x3ac10480030046 0xe7c1f9821f053e))))) (q (q (q (q (w 0xfcc10f80210ba6 0x34008800f073e 0x12345d6858c8007 0x197c36287290926) (w 0x3e0a889011186 0x3c49c80bf0965 0x714453820905de 0x52400680eb036e)) (q (w 0x6e0bb80110006 0x21a010c34b0e3d 0x33401088230366 0x3c00d81bb02e2) (w 0x71445382ef0ad2 0x5dc0a480eb036e 0xc00682090022 0x6e042808c801f))) (q (q (w 0x14b2010c0bf0a51 0x3342eb880112ca 0x3400780010fd2 0x84000801a8047) (w 0x400f401b801a 0x10840288118803f 0x5c401c402183fa 0x15a400f85d3096e)) (q (w 0xb240518310805b 0x1b241c883490276 0x14642e989dd0e3a 0x43fd80cd02e2) (w 0x1342e980208073 0x21642eb88171232 0x1e2400087fb0072 0xe7c011801b005a)))) (q (q (q (w 0x8240088177001e 0x16aa007c003001a 0x1cc00782a1043e 0xe7a007c00d0412) (w 0x6e0068041003e 0x7e00d84c50019 0x82407581090375 0x3ca010c00d003e)) (q (w 0x8e0d883d301a6 0xe7c2e9821f0131 0x34018801a805b 0x19ec01584b68063) (w 0x3c006802d0062 0xc1a016c0110042 0xb7c141815b0532 0xe7c10f82b9026e))) (q (q (w 0xc601085d3001a 0xae42c802b0ef5 0xbf40aa83b10045 0x131c265848f0b1a) (w 0x205c1aa80270962 0xd243b387890842 0x19456f8217006e 0x199c37e88e70dee)) (q (w 0x1c4c38d87190d92 0x17a414082890e3a 0x119c28c816b00ce 0x51c2ac40238ba6) (w 0x2b7c21384cb0726 0xa2436486f70b92 0x1c7438d827d0502 0x21243c489dd00ce))))))) (q (q (q (q (q (q (w 0x15ac2b485630ece 0xae409b80230abe 0xac28c84670ba6 0x5dc1cf801f0062) (w 0x3c001816b001a 0xb400880210036 0x2b3409240038052 0x3e1498a1a801b)) (q (w 0x10200dc2b10601 0x1402a401f8ba6 0xc19a8acd0022 0x8e15a81508043) (w 0x7a014c00509e5 0x63a015c0030036 0x50c2fb800908a6 0x24fc09f82f504de))) (q (q (w 0xc00f8335159a 0x17d416d85f6805b 0xc1c488a103c6 0xb4104802b0063) (w 0xc00f8acd0562 0xb60c482428057 0xe9a015c5d30055 0xb614983a1005a)) (q (w 0x37201bc00500b1 0xa4c05080398bc2 0x229c01b80bb0446 0xc0088177000a) (w 0xc2015c02b003e 0xac03982090562 0x2f0c450401f803e 0x174c001802b003e)))) (q (q (q (w 0x7c1798072803f 0x34001402b8006 0x8c60b88a6801b 0xac0bb81510386) (w 0x8c5e183028047 0xa011c01f0006 0x8c09f402b83d6 0x229c24b865e8047)) (q (w 0x229a018c1770022 0x91401440378ada 0x3401b8bc302ee 0x5dc00f81510046) (w 0xbcc450400d8006 0xde00f80030053 0x4dc01dc3050259 0x54401b8030807f))) (q (q (w 0xae0158031801a 0x6ec03b837d03b5 0x34011801f0022 0xc40018bc302a2) (w 0xc3c0a2400d8056 0x7c0018223026e 0x3600087f7001a 0xbcc011c0890321)) (q (w 0x42015cacd066a 0xc6001801f02e6 0x84450403780e6 0x3400f800305e6) (w 0x1fc1a482ba8043 0x1a5401f885700ca 0x1aec33c86ff050e 0x1c8c39787290e56))))) (q (q (q (q (w 0x125c00588230c0a 0x14111818500da 0x3400f80030022 0x5dc2b480370372) (w 0xc01081bf01de 0x6fa010c1c5036e 0x7c00180110056 0xec0ca402b801a)) (q (w 0x7c09b8003006e 0xe6c00c83128077 0x181424582bb0692 0x5dc2b486bd0e52) (w 0x3340018293003e 0x3d410a4019801a 0x10602281b90d36 0x215c02080190585))) (q (q (w 0xec14980cd007e 0x140bb800d006e 0x88c09b82311046 0x6ec0158003003e) (w 0x1bfc55040198042 0xfe24b86050e52 0xdc008803b0032 0x660bb802b0ad2)) (q (w 0xfc016827d167d 0xdf428581db008a 0x22845e182f90bea 0x6ec01585690032) (w 0x7c00180110042 0x5dc01b81b9001a 0xc179867a8033 0xcd40114021803e)))) (q (q (q (w 0x4401088a3159a 0x8600c800d0006 0x7c001808314e1 0x288a00fc00d0032) (w 0xdc00f878508d6 0xc4008802102ee 0x2b5c13d401f8032 0x215403a8293019a)) (q (w 0x640108031003e 0xdc00680030022 0x2b3412d400d82ee 0x6641f800d0006) (w 0x2b3412b833107bd 0x15fa00fc00d0006 0xcc43e082f504da 0x3400c801f0006))) (q (q (w 0xc0a687888043 0x8e0068019003e 0x1ba015c33101b5 0xb600388a705c2) (w 0xc601680cd04f1 0x59c4f280af0585 0x8b416c80d10062 0x11ac0168013102e)) (q (w 0x229c010851b0046 0x640038331003e 0x34001801102ee 0xc2401580028027) (w 0xcc450d4019801a 0x341848015096e 0xbd40a040158006 0x34184833100c6)))))) (q (q (q (q (q (w 0x13345fe401f8006 0x74411f85e1026e 0x90c2c9800707b6 0x14c06e82a30662) (w 0x8600388a10446 0x228411180530071 0xc0068309000e 0x2284111802105be)) (q (w 0xc0068309000e 0x360f885728007 0x7c00180c10031 0x5dc0088013002a) (w 0xa008cabb0007 0x3c0a440138ba2 0x3e0088003085e 0x10bc0a4801b0021))) (q (q (w 0x148c09f40158006 0xc21781490022 0xc00e81768033 0x13ac0aa80c70122) (w 0x640dc800b050e 0x4417b81c5036e 0x15a4002842f0292 0x1cbc33c87230d76)) (q (w 0x125c30187290dfe 0x540df800302ee 0x2c58c4019801e 0x540df801905de) (w 0x440bb8005001e 0xc217814901de 0xac418081be8017 0xc21781490022)))) (q (q (q (w 0x2b5c2ee80dc801f 0x5240088293019a 0xa00ac003085e 0x6ec0078015021e) (w 0xfba007c0050016 0x3e405b865301e2 0x59c09781070162 0x1a3c39186bb092e)) (q (w 0x6e414387290dfe 0x25cc39786790ad2 0x91a00ac1770006 0xc217814905f2) (w 0x66008800f1142 0xacc06b83ff04a9 0x6fc19a868501ba 0x4445082f9073e))) (q (q (w 0x3c001842f0292 0x2ac2be401b8016 0x13ac09080ed096a 0x114234815515c6) (w 0x1bdc0ed82c1015e 0xc84161868f0dfe 0x1cbc394872d043a 0x54523820f1046)) (q (w 0x59c00d8569092e 0x1cc17c81b90032 0x2c0dd800f1142 0x10bc0a481b7038a) (w 0x1744008800302ee 0x176c001400b8006 0xc2e8800510fa 0x5240fa88a0801f))))) (q (q (q (q (w 0x440058003085e 0xa9a005c013001e 0x40a88007001a 0x2e00180130016) (w 0xc00580130221 0x2e2e881108007 0x2282006c4b90005 0xc1ed81d5083e)) (q (w 0x46475828e801f 0xef409b825d0a71 0x77422784f50396 0x61a009c003056e) (w 0x2fa412f8003007a 0xce200ac0030832 0x660018af7056e 0xc20c8be90025))) (q (q (w 0x5600a847a8027 0xc01e81370319 0x7620c80028037 0xf92006c1b30019) (w 0x14aa00fc0030172 0xc2e8800f0bde 0x8627b8002801f 0xa011c3c10005)) (q (w 0x1424001402b877a 0xc60ea8002805b 0xa01bc1e50005 0x1484001403989ea) (w 0xf657380028077 0xa01fca0d0005 0xf2c001404180b6 0x11649580028087)))) (q (q (q (w 0xa023c09f0005 0x134c001404996a2 0x13624180028097 0xa019c0330005) (w 0xd0c001404f85a2 0x14e577800280a3 0xa02ac3850005 0x30c001405780f6)) (q (w 0x16e282800280b3 0xa01ac0350005 0xb54001405f8522 0x18e30e800280c3) (w 0xa032c1270005 0x77c001406780fa 0x1b6131800280d7 0xa037c1e10005))) (q (q (w 0x27400140718472 0x1ce01880088007 0x3e00a800f003d 0x6c12a80530a55) (w 0x14e11681170402 0x14a03ac0370011 0x3e00a801f001e 0xde01180370071)) (q (w 0x3201cc0630281 0x70441a400d819a 0x1042ca83f680a7 0x16403989b48083) (w 0xb40104059818e 0xd2010c04307ee 0x37c00c80210076 0x1fbc00840198036))))))))) (q (q (q (q (w 0x740be80391216 0x26c04081028023 0x86011802500ba 0xb3c0458275004d) (w 0x18412e826b0406 0xb14010803f00d2 0x38400e8be902c2 0x240258023019a)) (q (w 0x9c402e400d801a 0x104c1ba80250492 0xa32010c3f7049a 0x8412e8bff005e) (w 0x89c01a80090046 0x740b082c70266 0x4403a800d0036 0x1e14256801b0032))) (q (q (w 0x6c450800b0036 0x97412540098016 0x1b40d9806f0466 0x1b24029400d819a) (w 0x50448585e90e3a 0x3400e817d02c2 0xc40d280410036 0x135c1c7400d8402)) (q (w 0xaf4119824b044e 0xc40d283ff00de 0x97403740118402 0x804020800d0022) (w 0x228400d87850062 0x164005801b0012 0x2600a801f001e 0x2f0c03384a100e1)))) (q (q (q (w 0x13c17c803304b2 0x13c03280468017 0xac1128538801b 0x34002804d00a2) (w 0x1c2f381110026 0x1cc02789210016 0x2a4a003c04f006e 0xeac027800700b6)) (q (w 0x5a003c0010012 0x262e880070052 0x52001c21f0005 0x12c02a400b8002) (w 0x1fda006c06b006a 0x1c02f800d0006 0x1c01e800b0012 0x101402240018002))) (q (q (w 0x66c2ab80488007 0x2abc12c85f90396 0xa004c04f05da 0x2431f85f30a7a) (w 0x1c000804f00ae 0x84402d85f28007 0x1c0018111019e 0x600085e7009e)) (w 0x144d1400381b2 0x10006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h56 h58 h59 h64 h73 h105 h107 h109
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2444776 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4035,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,(R u37 Z1913 37),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4146 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1184,Z2269,Z3434⟩,⟨Z593,Z1437,(R (R Z2642 u113 113) u123 123),Z3780⟩,⟨Z794,Z1598,Z2793,Z3954⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4061 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1005,(R u101 (R u71 Z1997 71) 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z368 71),(R Z4162 u56 56),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1222,Z2369,Z3519⟩,⟨(R Z675 u30 30),Z1527,Z2674,Z3868⟩,⟨(R u65 Z843 65),Z1654,Z2836,(R Z3976 u56 56)⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1058,Z2060,Z3304⟩,⟨(R u106 Z479 106),(R (R Z1336 u89 89) u122 122),(R (R Z2430 u107 107) u109 109),Z3614⟩,⟨(R u7 Z719 7),Z1545,Z2691,Z3904⟩,⟨Z881,(R u106 Z1758 106),Z2903,Z3997⟩⟩,⟨⟨⟨Z261,Z4118,Z261,Z261⟩,Z1127,Z2231,Z3335⟩,⟨(R (R Z541 u73 73) u107 107),Z1421,Z2541,Z3668⟩,⟨Z764,Z1579,Z2758,(R Z3932 u56 56)⟩,⟨Z907,Z1866,(R u59 (R u57 Z3014 57) 59),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4040,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z970,(R u101 Z1934 101),Z3200⟩,⟨⟨(R u71 Z330 71),Z4150,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1196,(R u37 Z2291 37),Z3446⟩,⟨Z597,Z1441,(R (R Z2646 u113 113) u123 123),Z3823⟩,⟨Z798,Z1606,Z2797,Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1020,Z2022,Z3292⟩,⟨⟨(R u1 Z392 1),Z4166,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1226,(R u106 Z2373 106),Z3545⟩,⟨Z686,Z1533,Z2678,Z3876⟩,⟨Z865,(R u37 (R u1 Z1666 1) 37),Z2850,Z3981⟩⟩,⟨⟨⟨Z181,Z4099,Z181,Z181⟩,(R Z1072 u69 69),(R u106 (R u105 Z2147 105) 106),Z3309⟩,⟨Z483,Z1341,(R Z2459 u64 64),Z3619⟩,⟨(R u71 Z733 71),Z1553,Z2695,Z3913⟩,⟨Z887,Z1788,Z2908,Z4001⟩⟩,⟨⟨⟨Z284,(R Z4125 u56 56),Z284,Z284⟩,(R u7 Z1143 7),Z2241,Z3352⟩,⟨Z564,Z1425,(R (R Z2566 u49 49) u58 58),Z3690⟩,⟨Z772,Z1583,Z2771,Z3936⟩,⟨Z917,Z1870,(R (R (R Z3078 u28 28) u58 58) u64 64),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4045,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z991 u28 28),(R u101 Z1939 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z340 7),(R Z4154 u56 56),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1209,Z2339,Z3469⟩,⟨Z605,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2651,Z3856⟩,⟨Z803,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2802,Z3962⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4073,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,Z2051,Z3296⟩,⟨Z441,Z1288,Z2382,Z3564⟩,⟨Z699,Z1537,Z2682,Z3880⟩,⟨Z871,Z1728,Z2887,Z3988⟩⟩,⟨⟨⟨Z186,Z4108,Z186,Z186⟩,(R Z1098 u30 30),(R u106 Z2154 106),Z3317⟩,⟨Z493,Z1373,Z2467,Z3641⟩,⟨(R u71 Z742 71),Z1557,Z2700,(R Z3923 u107 107)⟩,⟨Z895,Z1818,(R u59 (R u57 Z3000 57) 59),Z4006⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,(R u71 Z1167 71),(R u106 Z2261 106),Z3385⟩,⟨(R Z570 u28 28),Z1429,(R (R Z2588 u113 113) u122 122),Z3756⟩,⟨Z777,Z1588,Z2781,Z3940⟩,⟨Z926,(R u37 Z1880 37),Z3098,(R Z4026 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z996 u28 28),(R u37 (R u7 Z1971 7) 37),Z3246⟩,⟨⟨(R u71 Z362 71),(R Z4158 u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1215,(R Z2351 u42 42),Z3509⟩,⟨Z628,(R (R Z1496 u89 89) u125 125),Z2661,Z3862⟩,⟨Z811,Z1634,Z2806,(R Z3972 u107 107)⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,(R Z1046 u5 5),Z2056,Z3300⟩,⟨Z452,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2389,Z3570⟩,⟨Z704,Z1541,Z2686,Z3899⟩,⟨Z877,(R u106 Z1752 106),Z2893,Z3993⟩⟩,⟨⟨⟨Z190,Z4112,Z190,Z190⟩,Z1123,(R Z2192 u41 41),Z3325⟩,⟨Z500,(R (R Z1390 u89 89) u123 123),Z2484,Z3658⟩,⟨(R u71 Z749 71),Z1562,(R u101 Z2736 101),Z3927⟩,⟨Z902,Z1849,(R u59 (R u57 Z3010 57) 59),Z4011⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4142 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1174 71),(R u106 Z2265 106),Z3408⟩,⟨Z579,Z1433,Z2594,Z3763⟩,⟨Z787,Z1592,Z2788,Z3945⟩,⟨Z948,(R u37 Z1907 37),(R (R Z3102 u122 122) u123 123),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4036,(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,Z1931,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4147,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1187,(R Z2274 u107 107),Z3436⟩,⟨Z594,Z1438,(R Z2643 u113 113),Z3783⟩,⟨Z795,Z1600,Z2794,Z3955⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,(R u101 (R u71 Z1999 71) 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z369 71),(R Z4163 u56 56),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1223,Z2370,Z3528⟩,⟨(R Z676 u30 30),Z1528,Z2675,Z3873⟩,⟨(R u65 Z849 65),Z1655,Z2837,Z3977⟩⟩,⟨⟨⟨Z160,Z4093,Z160,Z160⟩,Z1060,Z2061,Z3305⟩,⟨Z480,(R (R Z1337 u89 89) u122 122),(R (R Z2434 u107 107) u109 109),Z3615⟩,⟨(R u7 Z722 7),Z1546,Z2692,Z3906⟩,⟨Z882,(R Z1761 u97 97),Z2904,Z3998⟩⟩,⟨⟨⟨Z264,Z4120,Z264,Z264⟩,Z1128,Z2232,Z3337⟩,⟨(R (R Z545 u73 73) u107 107),Z1422,(R (R Z2562 u49 49) u58 58),Z3670⟩,⟨Z768,Z1580,Z2760,Z3933⟩,⟨Z908,Z1867,(R u59 (R u57 Z3015 57) 59),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4042 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,Z977,(R u101 Z1936 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4151,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1199,Z2329,Z3452⟩,⟨Z598,Z1445,Z2647,Z3825⟩,⟨Z799,Z1614,Z2798,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4069,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1021,Z2029,Z3293⟩,⟨⟨(R u1 Z398 1),Z4167,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1227,(R u106 Z2374 106),Z3547⟩,⟨Z692,Z1534,Z2679,Z3877⟩,⟨Z866,(R u37 (R u1 Z1672 1) 37),Z2855,Z3982⟩⟩,⟨⟨⟨Z182,Z4101,Z182,Z182⟩,(R Z1073 u69 69),(R u106 (R u105 Z2148 105) 106),Z3310⟩,⟨(R u106 Z484 106),Z1358,(R Z2460 u64 64),Z3620⟩,⟨(R u71 Z736 71),Z1554,Z2696,Z3916⟩,⟨Z891,(R (R Z1813 u97 97) u107 107),Z2909,Z4002⟩⟩,⟨⟨⟨Z287,Z4126,Z287,Z287⟩,(R u7 Z1146 7),Z2242,Z3373⟩,⟨(R Z567 u28 28),Z1426,(R Z2567 u58 58),Z3718⟩,⟨Z774,Z1584,Z2772,Z3937⟩,⟨Z919,(R u37 Z1873 37),Z3095,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4046 u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z992 u28 28),(R u101 Z1941 101),Z3211⟩,⟨⟨(R u7 Z341 7),Z4155,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1210,Z2343,Z3477⟩,⟨Z606,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2655,Z3859⟩,⟨Z804,(R (R Z1631 u28 28) u64 64),Z2803,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4074,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,Z2053,Z3297⟩,⟨Z443,(R (R (R Z1309 u25 25) u28 28) u30 30),Z2383,Z3566⟩,⟨Z700,Z1538,Z2683,Z3881⟩,⟨Z873,Z1731,Z2890,Z3989⟩⟩,⟨⟨⟨Z187,Z4109,Z187,Z187⟩,(R Z1102 u30 30),(R u106 Z2156 106),Z3319⟩,⟨Z496,Z1384,Z2471,Z3645⟩,⟨(R u71 Z745 71),Z1558,(R u37 Z2710 37),(R Z3924 u107 107)⟩,⟨Z897,Z1831,(R u59 (R u57 Z3001 57) 59),Z4007⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4131,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1169 71),(R u106 Z2262 106),Z3386⟩,⟨(R Z571 u28 28),Z1430,(R (R Z2589 u113 113) u122 122),Z3759⟩,⟨Z778,Z1589,Z2783,Z3941⟩,⟨Z944,(R u37 (R Z1888 u5 5) 37),(R (R Z3099 u122 122) u123 123),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,Z997,(R u37 (R u7 Z1973 7) 37),Z3247⟩,⟨⟨(R u71 Z365 71),Z4159,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1217,(R u106 Z2366 106),Z3510⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R Z1497 u125 125),Z2662,Z3863⟩,⟨(R u1 Z817 1),Z1638,(R Z2831 u56 56),Z3973⟩⟩,⟨⟨⟨Z155,Z4078,Z155,Z155⟩,Z1051,Z2057,Z3301⟩,⟨Z454,Z1325,Z2392,Z3589⟩,⟨(R u7 Z707 7),Z1542,Z2687,Z3900⟩,⟨Z878,(R u106 Z1753 106),Z2896,Z3994⟩⟩,⟨⟨⟨Z191,Z4113,Z191,Z191⟩,Z1124,Z2223,Z3328⟩,⟨Z503,(R (R Z1391 u89 89) u123 123),Z2485,Z3660⟩,⟨(R u71 Z751 71),Z1563,(R u101 Z2742 101),Z3928⟩,⟨Z904,Z1860,(R u59 (R u57 Z3011 57) 59),Z4012⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4143 u56 56) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1175 71),Z2266,Z3425⟩,⟨Z581,Z1434,Z2627,Z3764⟩,⟨Z788,Z1594,Z2790,Z3948⟩,⟨Z952,(R u37 Z1908 37),(R Z3103 u123 123),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4038,(R u65 Z22 65),(R u65 Z22 65)⟩,Z964,(R u101 Z1932 101),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨(R u71 Z327 71),Z4148,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,(R u37 Z2278 37),Z3437⟩,⟨Z595,Z1439,(R (R Z2644 u113 113) u123 123),Z3801⟩,⟨Z796,Z1603,Z2795,(R Z3956 u56 56)⟩⟩,⟨⟨⟨Z87,Z4063,Z87,Z87⟩,Z1018,(R u101 (R u71 Z2000 71) 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z370 71),(R Z4164 u56 56),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1224,Z2371,Z3531⟩,⟨(R Z678 u30 30),Z1531,Z2676,Z3874⟩,⟨(R (R Z859 u89 89) u113 113),Z1657,Z2841,Z3979⟩⟩,⟨⟨⟨Z161,(R Z4095 u56 56),Z161,Z161⟩,Z1067,(R u106 (R u105 Z2144 105) 106),Z3307⟩,⟨(R u106 Z481 106),(R (R Z1338 u89 89) u122 122),Z2435,Z3616⟩,⟨(R u7 Z723 7),Z1547,Z2693,Z3908⟩,⟨Z883,Z1765,Z2906,Z3999⟩⟩,⟨⟨⟨Z267,Z4122,Z267,Z267⟩,(R u7 Z1135 7),Z2233,Z3338⟩,⟨Z546,Z1423,(R (R Z2563 u49 49) u58 58),Z3675⟩,⟨Z770,Z1581,Z2762,Z3934⟩,⟨Z910,Z1868,(R u59 Z3024 59),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,(R u101 Z1937 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z334,Z4152,Z334,Z334⟩,(R Z1205 u56 56),Z2332,Z3456⟩,⟨Z599,Z1446,Z2649,Z3830⟩,⟨Z801,(R (R Z1627 u28 28) u30 30),Z2799,Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4071 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,(R Z2034 u56 56),Z3294⟩,⟨(R (R Z410 u25 25) u41 41),Z1228,Z2375,Z3550⟩,⟨Z693,Z1535,Z2680,Z3878⟩,⟨Z868,Z1712,Z2856,Z3984⟩⟩,⟨⟨⟨Z184,(R Z4106 u107 107),Z184,Z184⟩,Z1076,(R u106 (R u105 Z2150 105) 106),Z3314⟩,⟨(R u106 Z485 106),(R u59 Z1360 59),(R Z2461 u64 64),Z3633⟩,⟨(R u71 Z739 71),Z1555,Z2697,Z3919⟩,⟨Z892,(R Z1814 u97 97),Z2910,Z4003⟩⟩,⟨⟨⟨Z288,Z4127,Z288,Z288⟩,(R u71 Z1161 71),Z2243,Z3382⟩,⟨Z568,Z1427,Z2579,Z3745⟩,⟨Z775,Z1585,(R Z2776 u56 56),Z3938⟩,⟨Z922,(R u37 Z1875 37),Z3096,Z4023⟩⟩⟩,⟨⟨⟨⟨Z61,Z4047,Z61,Z61⟩,(R Z994 u28 28),Z1957,(R u59 Z3230 59)⟩,⟨⟨(R u7 Z342 7),Z4156,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1212,Z2344,Z3483⟩,⟨Z609,(R (R (R Z1472 u25 25) u30 30) u61 61),Z2656,Z3860⟩,⟨Z808,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2804,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4075 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1030,Z2054,Z3298⟩,⟨Z446,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2385,Z3568⟩,⟨Z701,Z1539,Z2684,Z3896⟩,⟨Z875,(R Z1734 u42 42),Z2891,(R Z3991 u107 107)⟩⟩,⟨⟨⟨Z188,(R Z4110 u56 56),Z188,Z188⟩,Z1115,(R u106 Z2158 106),Z3321⟩,⟨Z497,(R Z1388 u89 89),Z2482,Z3653⟩,⟨(R u71 Z746 71),Z1559,(R (R Z2722 u49 49) u61 61),Z3925⟩,⟨Z899,Z1833,(R u59 (R u57 Z3002 57) 59),(R Z4009 u107 107)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4140 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),(R u106 Z2263 106),Z3388⟩,⟨(R Z572 u28 28),Z1431,(R (R Z2591 u113 113) u122 122),Z3760⟩,⟨Z780,Z1590,Z2784,Z3942⟩,⟨Z945,(R u101 Z1892 101),(R (R Z3100 u122 122) u123 123),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4057 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,Z999,(R u37 (R u7 Z1974 7) 37),Z3257⟩,⟨⟨(R u71 Z366 71),Z4160,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,(R u106 Z2367 106),Z3512⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R Z1498 u89 89) u125 125),Z2663,Z3864⟩,⟨(R (R Z833 u25 25) u49 49),Z1641,Z2833,Z3974⟩⟩,⟨⟨⟨Z156,(R Z4087 u107 107),Z156,Z156⟩,Z1054,Z2058,Z3302⟩,⟨Z477,Z1326,Z2408,Z3593⟩,⟨(R u7 Z710 7),Z1543,Z2688,Z3901⟩,⟨Z879,(R u106 Z1755 106),Z2897,(R Z3995 u56 56)⟩⟩,⟨⟨⟨Z192,(R Z4116 u107 107),Z192,Z192⟩,Z1125,Z2229,Z3331⟩,⟨Z519,(R Z1392 u123 123),Z2486,Z3663⟩,⟨Z758,Z1566,(R (R Z2748 u113 113) u125 125),Z3930⟩,⟨Z905,Z1864,(R u59 (R u57 Z3012 57) 59),(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4144 u107 107),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,Z2267,Z3427⟩,⟨Z583,Z1435,Z2639,Z3776⟩,⟨Z790,Z1595,Z2791,(R Z3952 u107 107)⟩,⟨Z954,(R u37 Z1911 37),Z3158,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4039,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,(R u101 Z1933 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4149 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1194,(R u37 Z2285 37),Z3439⟩,⟨Z596,Z1440,(R Z2645 u123 123),Z3816⟩,⟨Z797,Z1604,Z2796,Z3957⟩⟩,⟨⟨⟨Z88,Z4064,Z88,Z88⟩,Z1019,Z2011,Z3291⟩,⟨⟨Z386,Z4165,Z386,Z386⟩,Z1225,(R u106 Z2372 106),Z3534⟩,⟨Z685,Z1532,Z2677,Z3875⟩,⟨Z864,Z1658,Z2843,Z3980⟩⟩,⟨⟨⟨Z163,Z4097,Z163,Z163⟩,(R Z1070 u69 69),(R u106 (R u105 Z2145 105) 106),Z3308⟩,⟨(R u106 Z482 106),(R (R Z1339 u89 89) u122 122),(R Z2458 u64 64),Z3618⟩,⟨(R u7 Z725 7),Z1550,Z2694,Z3910⟩,⟨Z884,Z1773,Z2907,Z4000⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4124 u56 56),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1137 7),Z2240,Z3339⟩,⟨Z559,Z1424,(R (R Z2565 u49 49) u58 58),Z3689⟩,⟨Z771,Z1582,Z2770,Z3935⟩,⟨Z913,Z1869,Z3052,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4044,(R u1 Z40 1),(R u1 Z40 1)⟩,Z989,(R u101 Z1938 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z339 7),Z4153,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1206 u56 56),Z2333,Z3458⟩,⟨Z602,Z1447,Z2650,Z3854⟩,⟨Z802,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2801,Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4072,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R Z2035 u56 56),Z3295⟩,⟨Z440,Z1233,(R Z2379 u109 109),Z3563⟩,⟨Z694,Z1536,Z2681,Z3879⟩,⟨Z869,Z1724,Z2886,Z3987⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,Z1079,(R u106 (R u105 Z2152 105) 106),Z3316⟩,⟨(R u106 Z486 106),Z1372,Z2463,Z3635⟩,⟨(R u71 Z740 71),Z1556,Z2698,Z3920⟩,⟨Z894,(R (R Z1817 u97 97) u107 107),Z2911,Z4005⟩⟩,⟨⟨⟨Z290,Z4129,Z290,Z290⟩,(R u71 Z1163 71),(R u106 Z2260 106),Z3384⟩,⟨(R Z569 u28 28),Z1428,Z2580,Z3754⟩,⟨Z776,Z1586,Z2780,Z3939⟩,⟨Z924,(R u37 Z1879 37),Z3097,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z995 u28 28),(R u37 (R u7 Z1962 7) 37),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4157,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1213,Z2345,Z3488⟩,⟨(R Z621 u5 5),(R (R Z1495 u89 89) u125 125),Z2657,Z3861⟩,⟨Z809,Z1633,Z2805,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4076,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,Z2055,Z3299⟩,⟨Z451,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2388,Z3569⟩,⟨Z703,Z1540,Z2685,Z3898⟩,⟨Z876,(R u106 Z1749 106),Z2892,Z3992⟩⟩,⟨⟨⟨Z189,Z4111,Z189,Z189⟩,Z1121,(R (R u106 Z2169 106) u122 122),Z3322⟩,⟨Z499,(R (R Z1389 u89 89) u123 123),Z2483,Z3654⟩,⟨(R u71 Z748 71),Z1560,(R u101 Z2729 101),Z3926⟩,⟨Z901,Z1843,(R u59 (R u57 Z3003 57) 59),Z4010⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4141 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),(R u106 Z2264 106),Z3390⟩,⟨Z577,Z1432,(R (R Z2592 u113 113) u122 122),Z3762⟩,⟨Z785,Z1591,Z2786,Z3943⟩,⟨Z947,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R Z3101 u122 122) u123 123),(R Z4030 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R u101 (R u71 Z1988 71) 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z367 71),Z4161,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1221,(R u106 Z2368 106),Z3515⟩,⟨Z652,(R (R Z1499 u89 89) u125 125),Z2667,Z3866⟩,⟨(R u65 Z840 65),Z1642,Z2834,Z3975⟩⟩,⟨⟨⟨Z157,Z4089,Z157,Z157⟩,Z1056,Z2059,Z3303⟩,⟨Z478,(R Z1335 u89 89),Z2418,Z3610⟩,⟨(R u7 Z713 7),Z1544,Z2690,Z3902⟩,⟨Z880,(R u106 Z1756 106),Z2898,Z3996⟩⟩,⟨⟨⟨Z247,(R Z4117 u107 107),Z247,Z247⟩,Z1126,Z2230,Z3333⟩,⟨Z525,(R (R Z1393 u89 89) u123 123),Z2487,Z3665⟩,⟨Z761,Z1569,Z2753,(R Z3931 u56 56)⟩,⟨Z906,Z1865,(R u59 (R u57 Z3013 57) 59),Z4014⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4145 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1183,Z2268,Z3433⟩,⟨Z591,Z1436,(R (R Z2641 u113 113) u123 123),Z3778⟩,⟨Z791,Z1597,Z2792,Z3953⟩,⟨Z956,(R u37 Z1912 37),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
