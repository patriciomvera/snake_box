import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1712436 : Store4 := (node (node (node (node (node (lf 57349) (lf 8707709976289488486564) (lf 69825364418591) (lf 3244399)) (node (lf 927837191354318982) (lf 1499191) (lf 15906480301) (lf 1597464)) (node (lf 120409073868947) (lf 35738356211743) (lf 3350935) (lf 102266795671606)) (node (lf 55528894275589) (lf 5436448781) (lf 3473719) (lf 15301640278))) (node (node (lf 872488965) (lf 16040583343) (lf 15772459235) (lf 3506557)) (node (lf 5570224147) (lf 31339772813353) (lf 974899) (lf 13892812828)) (node (lf 4228112411) (lf 35738356260913) (lf 3293455) (lf 12482953274)) (node (lf 125905692565637) (lf 1712335) (lf 3178821) (lf 125905692565637))) (node (node (lf 581639) (lf 797232803100295312) (lf 1892455) (lf 12080021511)) (node (lf 46732801187861) (lf 105015911211163) (lf 8523800631) (lf 11274977320)) (node (lf 53328528777241) (lf 1614019) (lf 3326235) (lf 1597519)) (node (lf 26940786663433) (lf 1531274456545771540) (lf 3391829) (lf 26940786663433))) (node (node (lf 9887797121270329483268) (lf 12550824099) (lf 7449960491) (lf 786439)) (node (lf 31337759301653) (lf 68723839311925) (lf 1711436586065690684) (lf 125355869110316)) (node (lf 12013854883) (lf 1630345) (lf 3522861) (lf 704591)) (node (lf 102816082665643) (lf 68725987057755) (lf 3440993) (lf 102816082665643)))) (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 53332690051153) (lf 3359091)) (node (lf 2214731785) (lf 93694038668630720082395158) (lf 69826438324327) (lf 786456)) (node (lf 85837127663781805736230924) (lf 34638576148527) (lf 3547567) (lf 12214460470)) (node (lf 125905424130211) (lf 7315628109) (lf 3359035) (lf 15301640288))) (node (node (lf 11074084997) (lf 35737416605737) (lf 15772442787) (lf 3408255)) (node (lf 12013756563) (lf 31339772715033) (lf 811091) (lf 125354795368476)) (node (lf 10805829787) (lf 35738222010401) (lf 3227927) (lf 548928)) (node (lf 30239321546787) (lf 1513254010252525584) (lf 3162443) (lf 30239321546787))) (node (node (lf 1630343) (lf 3557187603) (lf 131407143526599) (lf 12483354682)) (node (lf 98966046916740) (lf 9224227824150620029082) (lf 2056315) (lf 11275321384)) (node (lf 53328528744465) (lf 1613893) (lf 3522845) (lf 704579)) (node (lf 89462576903014139050622984) (lf 12618104422856248672278) (lf 3359063) (lf 89462576903014139050622984))) (node (node (lf 95118293049477) (lf 33538661834789) (lf 1941613) (lf 1015815)) (node (lf 10330320810210796666888) (lf 68723570810925) (lf 14093884496544902529118) (lf 102266661453876)) (node (lf 24741763391523) (lf 12175328519692063703106) (lf 3260721) (lf 15302516836)) (node (lf 1417261) (lf 53332555767837) (lf 3424613) (lf 1417261)))) (node (node (node (lf 1597573) (lf 7449468971) (lf 1585320401457250336) (lf 3449251)) (node (lf 5436088337) (lf 93696104730989123407757334) (lf 16040943847) (lf 92369446043676)) (node (lf 6936696433977169445004) (lf 69823216672815) (lf 3326217) (lf 12214599734)) (node (lf 99517413531813) (lf 15906611405) (lf 3350935) (lf 15301836900))) (node (node (lf 11074183301) (lf 11215908654132681310224) (lf 59930430971941) (lf 3539327)) (node (lf 46730922074131) (lf 35737953443865) (lf 2056419) (lf 94569274638376)) (node (lf 12819095703) (lf 11806208975238779502624) (lf 3408153) (lf 688192)) (node (lf 100617059377319) (lf 5839167571) (lf 3293515) (lf 100617059377319))) (node (node (lf 9740061023700435124228) (lf 3959840803) (lf 130857387475110) (lf 1105987)) (node (lf 47830836387863) (lf 35738222026805) (lf 8389615675) (lf 11543248940)) (node (lf 10805821584) (lf 15369609413) (lf 3522851) (lf 15302418532)) (node (lf 97318121824421) (lf 6376087635) (lf 3539287) (lf 97318121824421))) (node (node (lf 9961593105864873607174) (lf 11363446580124630417428) (lf 68726792429613) (lf 10469212184)) (node (lf 10330428900450345582600) (lf 103916399665309) (lf 14093884494345342271550) (lf 12080242740)) (node (lf 55528894275619) (lf 1925327) (lf 3391797) (lf 1032271)) (node (lf 90673421238057828838834188) (lf 68725718556701) (lf 3359079) (lf 90673421238057828838834188)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 6778806307) (lf 3391869)) (node (lf 11879587985) (lf 100617260679318) (lf 130857723101360) (lf 102265050841116)) (node (lf 1302559) (lf 105015911309487) (lf 3162383) (lf 12482773050)) (node (lf 125906229469349) (lf 663631) (lf 3473729) (lf 1032316))) (node (node (lf 1105927) (lf 97318390276241) (lf 13134568224772871192612) (lf 10470088732)) (node (lf 29138736029701) (lf 94905178124558541550665754) (lf 1859763) (lf 11274813480)) (node (lf 35736342749209) (lf 565315) (lf 3522841) (lf 15435874368)) (node (lf 8486322024707295297670) (lf 14698569875) (lf 3244369) (lf 8486322024707295297670))) (node (node (lf 756683911430455428) (lf 12148170899) (lf 7449976939) (lf 688135)) (node (lf 86871553228934) (lf 68723570860085) (lf 16846250171) (lf 13892943916)) (node (lf 87650737709102135901454371) (lf 1630279) (lf 3457321) (lf 1032259)) (node (lf 96768365985928) (lf 14832853147) (lf 3318163) (lf 96768365985928))) (node (node (lf 1302663) (lf 103366241173652) (lf 15906726061) (lf 12214255640)) (node (lf 10404369013426501148690) (lf 35738356244535) (lf 3227907) (lf 12080382004)) (node (lf 29139809902597) (lf 1679437) (lf 3522869) (lf 15301640276)) (node (lf 95119232770189) (lf 69825498701911) (lf 3359083) (lf 95119232770189))))) (node (node (node (node (lf 155655) (lf 8707709976289488486540) (lf 105784551419033653416149022) (lf 3285391)) (node (lf 1187857) (lf 34638307680279) (lf 130307497500845) (lf 1695768)) (node (lf 981871590655615122) (lf 69823350956087) (lf 3449251) (lf 12214337590)) (node (lf 88255274378863047984037892) (lf 6241755205) (lf 3506487) (lf 15435874390))) (node (node (lf 4630585349) (lf 1450033) (lf 15369789603) (lf 3539325)) (node (lf 10134659219) (lf 31339772813337) (lf 1007715) (lf 10469670940)) (node (lf 4228112407) (lf 35738356228145) (lf 3326223) (lf 12483035194)) (node (lf 125906229436549) (lf 1695943) (lf 3342661) (lf 125906229436549))) (node (node (lf 1122439) (lf 3691421747) (lf 108203214782563847118798886) (lf 12080701492)) (node (lf 99516339626131) (lf 138001528610987) (lf 7986798679) (lf 11274993704)) (node (lf 35736342732817) (lf 1630403) (lf 3391773) (lf 1695939)) (node (lf 26940786647049) (lf 1531270608053633044) (lf 3424597) (lf 26940786647049))) (node (node (lf 9887797121271134789636) (lf 12550824083) (lf 109412288176133265261609002) (lf 1106016)) (node (lf 31338296188951) (lf 35738221912093) (lf 1711436586065559612) (lf 11543740460)) (node (lf 15235113123) (lf 1712265) (lf 3178801) (lf 1695830)) (node (lf 102815948431523) (lf 68725718605909) (lf 3490145) (lf 102815948431523)))) (node (node (node (lf 1106053) (lf 4228259887) (lf 53332690051105) (lf 3391859)) (node (lf 3288473609) (lf 93696104730989123407855654) (lf 69826438324271) (lf 15301640216)) (node (lf 121506840682651) (lf 34638576148511) (lf 3178761) (lf 13893025846)) (node (lf 99517413499043) (lf 7315496973) (lf 3391803) (lf 15435874400))) (node (node (lf 13221568645) (lf 35737416605713) (lf 1876069) (lf 3441023)) (node (lf 7748434236364146507923) (lf 35737953542185) (lf 811059) (lf 126454307012636)) (node (lf 10805829783) (lf 35737953509409) (lf 3277079) (lf 1597504)) (node (lf 30239724216359) (lf 1712333) (lf 3195211) (lf 30239724216359))) (node (node (lf 1122313) (lf 3959873587) (lf 130857387704518) (lf 524295)) (node (lf 1237015) (lf 9224227824150619963546) (lf 8523849851) (lf 98967589650476)) (node (lf 53330676293657) (lf 55531042086981) (lf 3359011) (lf 1597526)) (node (lf 89464347826477860678582308) (lf 1794139) (lf 3408215) (lf 89464347826477860678582308))) (node (node (lf 112711552966797) (lf 33538661720085) (lf 68726792478821) (lf 1106044)) (node (lf 10330428900450345598996) (lf 68723570810909) (lf 14093884496544902529086) (lf 12080119860)) (node (lf 29139809902627) (lf 1695949) (lf 3309873) (lf 15436734566)) (node (lf 59926672416811) (lf 68725987057741) (lf 3457381) (lf 59926672416811)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 1585320401323032608) (lf 3187075)) (node (lf 5436219409) (lf 855784546461073558) (lf 1076488969238724782) (lf 94568469331996)) (node (lf 8117414157133615939732) (lf 69823216672799) (lf 3178765) (lf 125356540198966)) (node (lf 95119098552453) (lf 14832738445) (lf 3375425) (lf 15301853284))) (node (node (lf 13221666949) (lf 11215908654132547092496) (lf 59930162274341) (lf 196615)) (node (lf 29139004465171) (lf 11511056563710617616424) (lf 2056403) (lf 98967321215016)) (node (lf 14966841503) (lf 11806208975238511067168) (lf 3424537) (lf 704576)) (node (lf 127005875314855) (lf 6107603027) (lf 3342667) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 12282405043) (lf 57731273498665) (lf 1695751)) (node (lf 47832447000599) (lf 35738222026797) (lf 8523833451) (lf 11543273516)) (node (lf 10805805200) (lf 15369543813) (lf 3178789) (lf 15436636262)) (node (lf 92919941079177) (lf 6376087579) (lf 3359067) (lf 92919941079177))) (node (node (lf 1302673) (lf 11363464594523139899412) (lf 68726792233005) (lf 11274616856)) (node (lf 1269787) (lf 103916399599773) (lf 3162371) (lf 13893009460)) (node (lf 29140078370853) (lf 1794243) (lf 3424565) (lf 1695870)) (node (lf 90673421238059478307602444) (lf 14832845004) (lf 3457383) (lf 90673421238059478307602444)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 6913024035) (lf 3416479)) (node (lf 7674638256168252833928) (lf 104465886920854) (lf 1007735) (lf 10469507100)) (node (lf 4228128799) (lf 105015911309471) (lf 3211535) (lf 13087752250)) (node (lf 125905424130181) (lf 647239) (lf 3506497) (lf 125905424130181))) (node (node (lf 73735) (lf 11879686313) (lf 129757741859012) (lf 11275395112)) (node (lf 46730922074117) (lf 94905178124558541550600218) (lf 137454121795762) (lf 11274838056)) (node (lf 53328528793625) (lf 581699) (lf 3195163) (lf 1015872)) (node (lf 1384489) (lf 119860928987282) (lf 3342673) (lf 1384489))) (node (node (lf 1155085) (lf 12550856883) (lf 7315742819) (lf 1106004)) (node (lf 100066162565254) (lf 68723570860061) (lf 16846119099) (lf 11543412780)) (node (lf 11208532131) (lf 12027664488512300269574) (lf 3195179) (lf 1597566)) (node (lf 32438613270563) (lf 9224371956933029675162) (lf 3342687) (lf 32438613270563))) (node (node (lf 1433735) (lf 99517749035156) (lf 130307900350637) (lf 12482723864)) (node (lf 102815008792731) (lf 35738356244511) (lf 3252619) (lf 125356405981236)) (node (lf 55528894308389) (lf 5436448837) (lf 3359031) (lf 1015892)) (node (lf 130303739125925) (lf 53332690001951) (lf 3457387) (lf 130303739125925))))) (node (node (node (node (lf 286727) (lf 8707709974640019669132) (lf 105785658228184424664121374) (lf 3309935)) (node (lf 3288473613) (lf 34638307581975) (lf 1067481769849749676) (lf 688152)) (node (lf 1286173) (lf 69823350956079) (lf 3482023) (lf 12214362166)) (node (lf 95119098552483) (lf 7315497029) (lf 3522871) (lf 1015894))) (node (node (lf 4630814725) (lf 35737416622125) (lf 15772475619) (lf 3359103)) (node (lf 10403094675) (lf 35737953558569) (lf 1007699) (lf 10469687324)) (node (lf 6375596055) (lf 35738356228129) (lf 3457297) (lf 12483264570)) (node (lf 8412526037914533249156) (lf 1958095) (lf 3227975) (lf 8412526037914533249156))) (node (node (lf 1237127) (lf 3959857203) (lf 108203214755541699262988326) (lf 12214255623)) (node (lf 99516339626117) (lf 7010609527555859234970) (lf 7986798647) (lf 11275075624)) (node (lf 53330676293661) (lf 1728707) (lf 3440925) (lf 688195)) (node (lf 57727112224777) (lf 1531274456545656852) (lf 3490133) (lf 57727112224777))) (node (node (lf 95117487743109) (lf 1482805) (lf 15772442795) (lf 15301927012)) (node (lf 31338296188949) (lf 68723839311917) (lf 1711436585126035516) (lf 11543756844)) (node (lf 8338730055520019054755) (lf 114362498449544) (lf 3211569) (lf 786511)) (node (lf 129205167038635) (lf 53332555767885) (lf 3514795) (lf 129205167038635)))) (node (node (node (lf 1204357) (lf 7449485359) (lf 1585320401457348688) (lf 3424627)) (node (lf 5435957257) (lf 93696104730989123407855638) (lf 69826438291503) (lf 1015832)) (node (lf 103914654638229) (lf 69823216705591) (lf 3211529) (lf 12214501430)) (node (lf 125905692565667) (lf 14832738501) (lf 3162431) (lf 1015904))) (node (node (lf 10000375941) (lf 35737416572945) (lf 55531981545509) (lf 3473791)) (node (lf 1220629) (lf 35737953542169) (lf 679987) (lf 10469998620)) (node (lf 12819112095) (lf 11806208975238779568176) (lf 3326231) (lf 647232)) (node (lf 56628540153895) (lf 14027432081) (lf 3244363) (lf 56628540153895))) (node (node (lf 22541666164741) (lf 3691405347) (lf 130857387704486) (lf 1105984)) (node (lf 30238247673875) (lf 9224218816401005428890) (lf 8389615723) (lf 100067101294636)) (node (lf 53330676293649) (lf 55531042021381) (lf 3457315) (lf 786499)) (node (lf 89464347826477860678582280) (lf 6376104027) (lf 3424599) (lf 89464347826477860678582280))) (node (node (lf 253969) (lf 11363464596172608782372) (lf 68726792478765) (lf 1032199)) (node (lf 10330428896601853558792) (lf 68723570745373) (lf 14093884496544902398014) (lf 12080144436)) (node (lf 55528088969251) (lf 1679555) (lf 3326257) (lf 1015887)) (node (lf 26941055082509) (lf 68725987057693) (lf 3506533) (lf 26941055082509)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 6913040483) (lf 3219847)) (node (lf 82209907429036952849055752) (lf 104465887019174) (lf 1958065) (lf 98966515908636)) (node (lf 8117414155484147122316) (lf 96111964126363120197550110) (lf 3195149) (lf 12214829110)) (node (lf 125905692598437) (lf 8707854109071898083468) (lf 3408193) (lf 15436054630))) (node (node (lf 13221798021) (lf 11879702701) (lf 13134568226422340206628) (lf 1105944)) (node (lf 29139004497941) (lf 1531963) (lf 2056371) (lf 100066832859176)) (node (lf 1318945) (lf 11806208974138999439392) (lf 3473689) (lf 786496)) (node (lf 6715398561535624495238) (lf 5704933395) (lf 3178833) (lf 6715398561535624495238))) (node (node (lf 11342520453) (lf 12550840499) (lf 197919140266084) (lf 1105999)) (node (lf 84023517546408279781031942) (lf 35738222026781) (lf 8523833435) (lf 13087637548)) (node (lf 1335331) (lf 125907840311429) (lf 3375401) (lf 1015875)) (node (lf 96768366002340) (lf 6107586587) (lf 3211615) (lf 96768366002340))) (node (node (lf 1433745) (lf 11363464596172608667668) (lf 13429720636300764741676) (lf 11543085080)) (node (lf 10404224882845128286226) (lf 103915996946589) (lf 3187075) (lf 12080283700)) (node (lf 24741763391493) (lf 1925315) (lf 3473717) (lf 704596)) (node (lf 97318390292645) (lf 53332690034775) (lf 3539303) (lf 97318390292645)))) (node (node (node (lf 873787397950718084) (lf 12819226795) (lf 7181459491) (lf 3441021)) (node (lf 1204243) (lf 855784546461073558) (lf 974947) (lf 10469531676)) (node (lf 6375612447) (lf 105015844126878) (lf 3244303) (lf 13893058618)) (node (lf 99517413499013) (lf 778319) (lf 3522881) (lf 99517413499013))) (node (node (lf 188423) (lf 11879686289) (lf 129757741858980) (lf 11543085063)) (node (lf 46732801155093) (lf 94905178124557991190806554) (lf 8523800679) (lf 13087604776)) (node (lf 53330676293663) (lf 680003) (lf 3244315) (lf 1032256)) (node (lf 26940786663461) (lf 46734814781461) (lf 3227987) (lf 26940786663461))) (node (node (lf 24740957888517) (lf 12282388643) (lf 7315742763) (lf 704519)) (node (lf 18143619768341) (lf 35738221977645) (lf 138004414546106) (lf 11543429164)) (node (lf 15235063971) (lf 12027736546106338197510) (lf 3309867) (lf 688207)) (node (lf 10994736874783114616866) (lf 1810525) (lf 3375457) (lf 10994736874783114616866))) (node (node (lf 1695903) (lf 846776247694688404) (lf 15906676941) (lf 524312)) (node (lf 102814874558611) (lf 69823350956091) (lf 3285391) (lf 12080611380)) (node (lf 29140078338053) (lf 6241787981) (lf 3408183) (lf 1032276)) (node (lf 130303739076749) (lf 69825498701855) (lf 3309933) (lf 130303739076749))))) (node (node (node (node (lf 286739) (lf 8707709976289488437388) (lf 105785658223678075989245982) (lf 3482023)) (node (lf 5435957261) (lf 65425170161687) (lf 1957999) (lf 704536)) (node (lf 85837127663781805736280084) (lf 69823350956063) (lf 3514795) (lf 13087719478)) (node (lf 99517145063587) (lf 5167947789) (lf 3277113) (lf 1032278))) (node (node (lf 10000343173) (lf 35737416622121) (lf 15504007331) (lf 3383707)) (node (lf 14161191059) (lf 35737953558553) (lf 1007667) (lf 10469769244)) (node (lf 6375858207) (lf 35738222010417) (lf 3211543) (lf 12483280954)) (node (lf 1368103) (lf 1712209) (lf 3342663) (lf 1368103))) (node (node (lf 1368199) (lf 3557187619) (lf 108203214782563297027211302) (lf 12214919222)) (node (lf 85771907383428) (lf 9224227824150620029098) (lf 7986667575) (lf 11275305000)) (node (lf 35736342700049) (lf 1859779) (lf 3490077) (lf 1597524)) (node (lf 57727649128457) (lf 12618104422856248672326) (lf 3539285) (lf 57727649128457))) (node (node (lf 95118293082253) (lf 33538930286643) (lf 9224444023324234498218) (lf 15436144742)) (node (lf 84626873552489231146975240) (lf 68723839311901) (lf 69826975096895) (lf 100067638165556)) (node (lf 1351717) (lf 745549) (lf 3244337) (lf 1695840)) (node (lf 1053937981860438178) (lf 68725987057749) (lf 3539297) (lf 1053937981860438178)))) (node (node (node (lf 1335429) (lf 4228243499) (lf 1585320401457348640) (lf 3252619)) (node (lf 3288604689) (lf 93696104703966975552176150) (lf 13503516619794991923246) (lf 1032216)) (node (lf 121506572181645) (lf 69823216705567) (lf 3227913) (lf 12214517814)) (node (lf 125906229436579) (lf 15906480325) (lf 3277119) (lf 1032288))) (node (node (lf 13221601413) (lf 11215841098488869093392) (lf 59930430971973) (lf 3506559)) (node (lf 29138736029715) (lf 31339638497305) (lf 13651140118577370775602) (lf 10470015004)) (node (lf 12819095707) (lf 11806208975238779568160) (lf 3375385) (lf 1695808)) (node (lf 100616656707747) (lf 1712273) (lf 3260747) (lf 100616656707747))) (node (node (lf 22541666230281) (lf 3691405331) (lf 127008761233574) (lf 1597447)) (node (lf 30238650343447) (lf 1548349) (lf 8389615707) (lf 102266124582956)) (node (lf 10805821596) (lf 11953940561512599404548) (lf 3506467) (lf 1597536)) (node (lf 89464347826477860678565896) (lf 6241869851) (lf 3490135) (lf 89464347826477860678565896))) (node (node (lf 385055) (lf 11363464596172608782356) (lf 68726792429645) (lf 1106046)) (node (lf 10330428900450345598984) (lf 103916399665325) (lf 14093884496544365527102) (lf 13087703092)) (node (lf 29140078338083) (lf 1794255) (lf 3375413) (lf 1695868)) (node (lf 90673421238059478307651620) (lf 68725718556749) (lf 3539301) (lf 90673421238059478307651620)))) (node (node (node (lf 1335443) (lf 11879702699) (lf 7181475939) (lf 3375485)) (node (lf 10805715085) (lf 104465887019158) (lf 1941681) (lf 100066027552796)) (node (lf 8117414157133615890572) (lf 96114251522628260181950494) (lf 3244301) (lf 12214845494)) (node (lf 99517145063557) (lf 1695823) (lf 3440961) (lf 15436071014))) (node (node (lf 7231862348606289805445) (lf 11879702697) (lf 13134550210374361710628) (lf 10469212167)) (node (lf 46731190542357) (lf 94905178124558541550665770) (lf 1859795) (lf 102265856147496)) (node (lf 35736342749213) (lf 1597507) (lf 3490073) (lf 15301640256)) (node (lf 8486285992611741450374) (lf 102157552558725185994768402) (lf 3211601) (lf 8486285992611741450374))) (node (node (lf 11342585993) (lf 12148170915) (lf 197919140266024) (lf 1695879)) (node (lf 100615985488019) (lf 68723839311931) (lf 8523833403) (lf 11543371820)) (node (lf 6644097059) (lf 1026932878448541828) (lf 3424553) (lf 1597564)) (node (lf 96768366002312) (lf 104576584825608357357961242) (lf 3277151) (lf 96768366002312))) (node (node (lf 1695889) (lf 103366241173668) (lf 15906726117) (lf 12080021528)) (node (lf 10404368998033204142098) (lf 1564735) (lf 3195139) (lf 12080300084)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 3506485) (lf 786516)) (node (lf 103915460059301) (lf 69825498701915) (lf 3228009) (lf 103915460059301)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 15504023779) (lf 3473789)) (node (lf 1812127763) (lf 35737953558581) (lf 974931) (lf 13087506460)) (node (lf 2080595991) (lf 105015575691422) (lf 3260687) (lf 12482936890)) (node (lf 125906229502117) (lf 909391) (lf 3547567) (lf 125906229502117))) (node (node (lf 319495) (lf 11879653521) (lf 129757741613220) (lf 11543830572)) (node (lf 29139004465157) (lf 105016045559979) (lf 8523800663) (lf 13892911144)) (node (lf 35736342732825) (lf 811075) (lf 3277083) (lf 1695811)) (node (lf 57727112241189) (lf 1531274456545771588) (lf 3375445) (lf 57727112241189))) (node (node (lf 9887797112474236461060) (lf 12282388627) (lf 7449960547) (lf 1106006)) (node (lf 13745439023113) (lf 35738221977629) (lf 1711436586065690716) (lf 11543511084)) (node (lf 11476983971) (lf 1035941177349128326) (lf 3457325) (lf 1695828)) (node (lf 10994736881380318609451) (lf 53332555817045) (lf 3408225) (lf 10994736881380318609451))) (node (node (lf 1695919) (lf 103366241058964) (lf 15906676909) (lf 548888)) (node (lf 120409073885339) (lf 35738356211759) (lf 3326211) (lf 12080627764)) (node (lf 55528894341157) (lf 7315529805) (lf 3424567) (lf 786518)) (node (lf 6936768500368374268044) (lf 69825364451415) (lf 3211631) (lf 6936768500368374268044))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7e14f82a70ced 0x75a1bac3750039 0xb04101479b8366 0x186c2b8479d85e6) (w 0x15ce28185728f3f 0x16723d0c61b0b81 0x90c137459d8a12 0x17ae30385ea8f47)) (q (w 0x13e600484fb09f1 0x1c427b86150a35 0x18442cb44fb8012 0x1e9e313857a8f4b) (w 0x189c2f847a98b26 0x1eae30d86188be3 0xcbc27187ad8b2a 0x1ec63d6832e8f5f))) (q (q (w 0x17123d7c14b0f5d 0x5ec13647b38a0e 0x1ede23f843c8f6b 0x1ee623f819f0879) (w 0x148a3ddc17304d9 0x81a291c0710a02 0x184c28547bd80ce 0x142e03880510a32)) (q (w 0x138a3dfc609095d 0x1ecc2bb47c187e2 0x182431386168f87 0x14c2304c4af09c6) (w 0x1f1e2b887c58c36 0x164a2bcc5090af1 0x18442e647c98c4e 0xf243e6c62b0f97)))) (q (q (q (w 0x15fe308857e8f9f 0xcca3e8c253052d 0x189c31247d38562 0x161628485848fab) (w 0x177a312c7c90c49 0x103c30c87c98c36 0x178e2f285e28c33 0x1eb419a47d78b36)) (q (w 0xa6409880d88fb3 0x18542d547db852a 0x1c41b4851b0fbb 0x15ec313852e8fbf) (w 0x15523f0c0eb0af7 0x1f542ee45558f4e 0x1c6c324801c8fc7 0x17a630885e88e37))) (q (q (w 0x1f9632d875f0101 0x9da3a3c7470039 0x18542ad47e784aa 0x1fa63cf85948ab7) (w 0x17023f5c23b0da1 0x185429d47c98f92 0x1fb61d883c28a77 0x9da281c5030bc1)) (q (w 0x181c2af47ef830e 0x14242a4455f8c3e 0x86409680808a93 0x1fc62f286208433) (w 0x1fce0d7825d0531 0x157e0f9855f09c1 0x13823fac4a509c5 0x7623fbc4cb08e2))))) (q (q (q (q (w 0x1fa413a47f98476 0x150a3fec3350ff7 0x107c21d45438c36 0x200610e80808fff) (w 0x200e16e82e10dc5 0x1a32402c1e30401 0x1f0c1e1480785c2 0x202e3ea86169013)) (q (w 0xb24166812d1001 0xfe427648018252 0xda428085b2901b 0xc6c14b45018a5a) (w 0x78c166480f84b6 0x204e12982789023 0x20563c682e50dbd 0x151a40bc31b0101))) (q (q (w 0xc6416345078a0e 0x206617782c88a8f 0x10f240dc5ab06d1 0x7842a3481d8846) (w 0x3ec18d82c88a8f 0x138a2a3c5470102 0xc34146481f894e 0x18442e148218982)) (q (w 0x13b2411c61d0b87 0xada412c4a1094e 0x126c277482789ae 0xec41e444ef89e2) (w 0x22c044833289e3 0x53c03981529053 0x54e26584e0829f 0x9b2415c61509ed)))) (q (q (q (w 0xda2416c24505a2 0x168227ac4f50b52 0x16a61a785a90c26 0x185a11bc2370101) (w 0xc0c196482f8f4e 0x20ce04c80809063 0x163e28f86030b1d 0x172218bc071062e)) (q (w 0x2f413a45c98c4e 0x52c3ec84e0906b 0x114c0d681ca906f 0x13b440584e29073) (w 0x12fc26583f907ce 0x13140d6828a9017 0x1e963d285329077 0xa2a41ec5e50a6d))) (q (q (w 0x81a184c1ab0612 0x13f42d7483f80d6 0xb4c19644fd86d2 0x21060ba81ce8b5f) (w 0xf0a421c1af0529 0x52c0754845817a 0x102e20580ea908f 0xcba424c7c50b81)) (q (w 0x16b41b4484b827e 0x212e16a884a8b5b 0x213606582f7052d 0x155a427c19f04f9) (w 0x6cc14a45578c22 0x16d4309851890a3 0x21561d4885380e2 0x3c2282c5050ab1)))))) (q (q (q (q (q (w 0x146c03845598f8e 0x142628485388a37 0x14da299c6110a65 0x131c14645378fe2) (w 0x6bc3ed453981a6 0x216641183c090af 0x9c442dc4ad0781 0x15c62b885c110bb)) (q (w 0x9c22e0c2ad04e9 0x21860bd885f8486 0x218e06780cd09f5 0x14e2432c4a50781) (w 0xf9c1e047a98f52 0x219c41184e290cf 0x914168826e9047 0x3c43e3826e848b))) (q (q (w 0x3c43e285708f8f 0x9f22b8c0bd07ce 0xda23e2c25505de 0xb8439e45b38b66) (w 0x21ae1f684e290d3 0x1c5a3e1c7c30781 0x1732436c787098e 0x143a281c40f0a06)) (q (w 0x13cc004450f8c1e 0x132c27644f38c26 0x21be30e84de8b9b 0x21c611f805703ad) (w 0x21ce0c281e303fd 0x112a324c6490101 0x12941df4875883e 0x1fc4272487789c6)))) (q (q (q (w 0x12422845c58b8a 0x121c27547f1808e 0xe941d1845090f3 0x21f61d883c090f7) (w 0x1c821abc34106ad 0x1c86391872707f2 0xb1243fc2431075 0x147a162c2cb096a)) (q (w 0x163c03842cb8c06 0x147e2d48368896b 0x15a22c7c4cb09c5 0xffc3ef45698c06) (w 0x11fc21f45a98802 0xb1a440c3490c07 0x96c441c4d903ca 0x96c1798882910b))) (q (q (w 0x192638e86489107 0xa4e02280470525 0x1926324808104b6 0x80a443c85909c5) (w 0x9ba1c8c3910726 0x18542ff439390b6 0x16ae1b4848f0b56 0xb1a444c4d9058d)) (q (w 0x8d4040488b83c6 0x189c3df4235847a 0x26604c82188f7f 0x2210cc6270b11) (w 0x1f742ea44f789ee 0x12d418a458986d2 0x244158526896b 0xb2e16580708bab))))) (q (q (q (q (w 0x34c1e447dd8a56 0x2194271482b8762 0x124e1d28492911b 0xeea1a1c34306bd) (w 0x11c0dc435f868a 0x6d602381b48373 0x36a0dbc047036d 0x11406c40db808a)) (q (w 0x166021805881b3 0xd6a06ac03d01a9 0x1041ae435b8082 0x14601d80508083) (w 0x100a1aec39d0809 0xe7420343bb873a 0x10161cf848e8807 0xea21a7c339069d))) (q (q (w 0xcf41db43a98732 0x101e1258820876f 0x2002247c03b0a15 0xe7c2d5450b80fa) (w 0x151e12d85468b57 0x22400c03d10c5 0x1474038400989fe 0x146628c807089ff)) (q (w 0x252038c52100e1 0x15340ac40958a4a 0x14862a581588a3b 0x562292c54f02b1) (w 0x16c41b441598aa2 0xede2de83b686d3 0x118a1ebc5d307ad 0x17e4231454b8bf6)))) (q (q (q (w 0x153630584ae88c7 0x1482257c60d095d 0x189c1eb45218c4e 0x118e313846287af) (w 0x2522a7c6070be5 0x181c28e40958c0e 0x152e303854a8a3b 0x162a2a8c5e50b9d)) (q (w 0x186c2a6458b8c36 0x12be30884ae8a9b 0x5622b0c59f0ac1 0x184c2c641598b3e) (w 0x146630985188b1b 0x13da28ac6150a29 0x185440d44f78c2a 0x169630785a48b3f))) (q (q (w 0x17da294c60f0a51 0x183c1db45b18c1e 0x1c62ec8070876f 0x14421b4c5d906d1) (w 0x164429645118b22 0x15062c885408a5b 0x222b6c5910ad9 0xd1c00e40098b22)) (q (w 0xd061a0801c868f 0x721b6c36d0039 0xcdc00e4345868a 0xdce1b9801c866f) (w 0x722c8c64f0039 0x1d0c00e45bd8e82 0x174e36a801c8b9f 0x722ecc6bd0039))))))) (q (q (q (q (q (q (w 0x1d4400e45e58eb6 0x17de34f801c8be7 0x722fcc7530039 0x1bbc00e45fb8e96) (w 0x182e395801c8c0f 0x72306c7070039 0x1d5c00e460f8d02 0x763a7801c8c23)) (q (w 0xdda00cc01906ed 0x6c1bb40118022 0xd6e19d835a8037 0xd6a020c33b0081) (w 0xe6c020433b8736 0xd6e32b85ce8083 0xcda1a1c3a30685 0xe42c843378ca2))) (q (q (w 0xdde32a85bc8073 0x17622c8c63f0ba5 0x19bc2f245bd8c76 0x174e33285f28b9f) (w 0x17e22ecc6390bed 0x197c2fd45e58cce 0x17de32d87468be7 0x182a2fcc6430c0d)) (q (w 0x191c30645fb8c9a 0x182e31a860e8c0f 0x72306c66b0c21 0x131c415401d8cc6) (w 0x142e03c850a8c1f 0x17ea2a3c2f30a8d 0x1cbc0f181e50032 0x184639781e50022)))) (q (q (q (w 0x11fc00d80110349 0x184e10181ff08f2 0x154c2d6846f0305 0x17da0c1c4f309f2) (w 0x4041b944f38032 0x40413182cc8203 0xa2a080c4db06e6 0x90c14645538486)) (q (w 0x186e13082cc8c2b 0x4061ec84db0202 0x189e07d831b0589 0x18d6123824909f1) (w 0x18e6131826106e5 0x6a1edc4db07b5 0x13ea31dc1e31112 0x1ef21bbc33706ee))) (q (q (w 0x198427d463f85e6 0x7fa327c74d0eca 0x41a0ffc2f300ce 0xa2a328c3ed028a) (w 0x11843ef46558982 0xa9415386728caf 0x19960d488008cbf 0x199229ec53d01ed)) (q (w 0x6c27946658356 0x6c00c85d889e7 0x101c332828a8bb3 0xc34260824b0552) (w 0x16be11485ae8ccf 0x1a0612c80c304f1 0x1a7e03480c5022d 0x9e405482570c19))))) (q (q (q (q (w 0x62c13b40a98226 0x30c30682570d7b 0xbd434f82f50152 0x1e9c29c87848153) (w 0x212c36ac5930d3f 0x1a3432f80a90d5a 0x16ba054c2f90496 0x1a3417c824b0daa)) (q (w 0x1c9437e80a90dc6 0x2f413740a98cbe 0x91434f856e8dab 0x1a3439280bd05f2) (w 0x197c05482430ef6 0x6400885fa8153 0x442fc465f8036 0xf022fcc01b0032))) (q (q (w 0x524078469f876a 0xff43ef46ef809e 0x3dc15e470787ee 0xb2c2ae853f03ba) (w 0x102c1e041dd80e2 0x172441e87b30c1e 0x34c1d8856f0aee 0x13fc2d28040857b)) (q (w 0x2a6054873a8083 0x16ca205c4bf1019 0x9da29fc3df07ca 0x107c21e45a584a6) (w 0x1d0626b840a8e57 0x1d0e05b83e90781 0x14ba3a3c0c30bf5 0x211c1e4874b8b92)))) (q (q (q (w 0x4fc353474f8762 0x28c06c47518296 0x36614a82990262 0x17e23a9c1770869) (w 0xbf420545f98de6 0x13d42da475789ae 0x114c21a44f58752 0xc1c27f475b882a)) (q (w 0x1fa419747bd860a 0xf401d80ec901b 0x176600885d881db 0x203612282fd1019) (w 0x211232fc72f0cbd 0x15e43d98271095a 0x10de21b85ef0bda 0x9b2279c01109e5))) (q (q (w 0xd4421d45ed8fd2 0xc3e18784ec86a3 0x17be1d983df0781 0x203240dc4170869) (w 0xbdc3e848218296 0x218e061860c9057 0x222613c815b0062 0x1ab40ce818b10c5)) (q (w 0xb542d282790dc6 0xb5612982cf05a6 0xb443cc88210f19 0x208639d82af017a) (w 0xbf43ab8625065d 0x1e340a587990f0a 0x1bf439d82b105aa 0x1dec34687251042)))))) (q (q (q (q (q (w 0x16f2054c0a90e2a 0x2086008801b0032 0x203605e82d11019 0x130406983f90e9d) (w 0x3140ce827e8e9f 0x208635f8820911f 0xc3a054c0a90d8d 0x1efa187c4d707fa)) (q (w 0x13a219fc33d067e 0x13b2448c39f073a 0xd3a08ec11b023a 0xed41e083c30706) (w 0x146428d85a109ee 0x17562ea80d48b43 0xf5a449c3b1076a 0xf5e1d983df07ee))) (q (q (w 0x91244ac3f901a9 0xf341e04245817a 0x49407548978766 0xbec19741258272) (w 0x20f407842fb8272 0xcf419c83c29133 0xf041c183c29137 0xe641ce84108707)) (q (w 0xd141a384ba8787 0xea42f18410868b 0xdf41bd83c4913b 0xf401d80ee913f) (w 0x228e1ef840e9143 0x182a452c2fd0b5d 0x3c2305c0c3018a 0x1c6a453c04f028e)))) (q (q (q (w 0x22ae06188a9818a 0x16b2456c16d0869 0xc4428d48af8c6a 0x32c14b48b18626) (w 0x13ce3af84f29167 0x183245ac14b065d 0x1dbc00d80110032 0xc2e185828c916f)) (q (w 0xa321a3c423068d 0x72a332c28b0cca 0x210245cc1690352 0x210645c84f9009a) (w 0x22e6076889b0fbd 0xefa456c4191159 0x103245dc33d0672 0x7245ec399073a))) (q (q (w 0x22fe35380c3018a 0xcd208fc11f0571 0x1f7a460c22d028e 0x1f7a461c6610e9a) (w 0x13aa462c66d0eb2 0xda42fe48c78916 0xb64375436988ea 0x95c454447585ae)) (q (w 0x17f613b827f04b2 0x22a611383050659 0xc2e12580cf0615 0x1f02184c24b0611) (w 0x17da16dc4d105b6 0x1a8a464c0c50186 0xdec1d448cb87da 0x52c1f38413077e))))) (q (q (q (q (w 0x233e20f87b8919b 0x179635580c30bc9 0x1f7a461c7651185 0x170c1df48d188da) (w 0x170c1e248d38c3a 0x1f6427148d58c3a 0x1ebe1f387ae91af 0x2b421a84a910cd)) (q (w 0x94c2d2827902ce 0xc40c58746886b 0x1d1e12985a504f2 0x18742e185e90869) (w 0x103a21ac3e709be 0xfe443383c901ba 0x23661f383b1097e 0x236e15482b10e05))) (q (q (w 0x9ea3a3c2f50e8d 0x235426f48dd84a6 0x30c13e48d587ce 0x31430348df85ea) (w 0x3142f248e18d2e 0x1a042c845e58d56 0x68c0c785918d26 0x2f437f46ab833e)) (q (w 0x170c2f183c111b2 0x185c30e86210b92 0x238e1d883e709be 0x138a472c5510b05) (w 0x234e1d983e311a6 0x117407b85410b65 0x27c15bc2b70572 0x108c3dc48e78572)))) (q (q (q (w 0x23ae0cf860291d3 0x13a23a9c4710ea5 0x1382476c4bf07f2 0x1d4c23885eb0c3e) (w 0x22ac12c82788bd7 0x17f40ce818b0e36 0xb9c37486cf0d32 0x17f616782e105ca)) (q (w 0x139234cc5330bc1 0x140c30746cf8fb2 0x93412784f68a07 0x10de0bd84368e37) (w 0x48403085150a35 0x9c2030c1070212 0x10dc25584a91012 0x9da21bc2af02f6))) (q (q (w 0x14560c8825505de 0x79a11bc23f046d 0x2394307423f82be 0x3f416447538a72) (w 0x98444547d984c6 0x8fa404c7d90c1a 0xeac1ca423f8436 0x17e415588208757)) (q (w 0xb5416886fc9043 0xfc442c82da85ab 0xb5c2fe42db816e 0x216609e832e8bfb) (w 0x3aa445c25710ad 0x3aa3a5c3c90e96 0x22ae09f83c11092 0x172a21bc0bd086d)))))))) (q (q (q (q (q (q (q (w 0x52c3e948e58f42 0x1ed612187b48fa7 0x168a477c7e904dd 0x102a1a7c34f0012) (w 0x1f542d1c3c9094a 0x23c645a85930b92 0x10e23adc17b0eb5 0x12b41e448f38952)) (q (w 0x1f7a47ac0d30a72 0xec41e348f789aa 0x23de26988f691f3 0x17e28c851300bd) (w 0xbdc06587cf09dd 0x1042289c2950532 0x18ac2d147cf8fae 0x15fe2c1857f0aa2))) (q (q (w 0x21e22d1c8ef1169 0x1f8430a47d78faa 0x1f86258843c8c2b 0xc7243cc2e50659) (w 0x1f542e648ef8442 0x186630c84e291f7 0x1c842fe814b0996 0x19ec39287190e4e)) (q (w 0x19ee392871f07ce 0x1c661d880bd10cd 0x1c861d883e71045 0x1f0a33dc67b0e45) (w 0x207c27186d5094a 0x170c1c947c3817a 0x1f0c311861d0af2 0x2bc1374393817a)))) (q (q (q (w 0x146c27f84f70c6a 0x208e05c86348f87 0x170247ec5c104da 0xab405a813f0ab2) (w 0x8b40a683348ab3 0xa2c0de826c91ff 0xe241f085ac837b 0x23b2480c4e309c2)) (q (w 0x6f419649038faa 0xa942ce85790b0a 0xf341b441bd8486 0x1ed43dd83890912) (w 0x138427184eb0b9a 0x15f431186310f3e 0x90c1708553037a 0xc0c26084cb054a))) (q (q (w 0x2ec27b41bd835a 0x1f8c20745538162 0x142431847b589da 0x1eee0a5840b01de) (w 0x1f8e46683fb10a5 0x52c429c3e7081d 0x6ac0d484fa920b 0x189631288b489f7)) (q (w 0x1e841f387f510cd 0x175c20147f58f56 0x52c19a490789fa 0x133423684e09213) (w 0x1e8442d828c9217 0x224208485b8f4e 0x74c1b24089811a 0x243e11d883e921b))))) (q (q (q (q (w 0x110a059c0b304dd 0x1382221c20d0412 0x9c2488c4cd08d6 0x244e0bd8249015e) (w 0x59248ac86509bd 0x22da10fc21d043e 0x4a4419491789b6 0x176635085d88253)) (q (w 0x8da350c2551031 0x6cc14a82990262 0x15c040481984a6 0x20640eb81310632) (w 0xa64022887b052a 0x114447781b304a6 0x21ec40c81d706c2 0xa5414c8131008a))) (q (q (w 0x1f6a40cc1b304a6 0x202419c299008a 0xd14098822100a6 0x12e42138299052a) (w 0x21ec228844f0962 0x23c2477c0430366 0x12fc1fc82ad05c2 0x1a5434d86af0d5a)) (q (w 0x23c635286710d4e 0x21aa48cc2ad065d 0x1cf439d886b8996 0x1cea48dc1411232) (w 0x246a175c2eb05be 0x14c429987ab0b2e 0xbac0a080b501d2 0x24761f686189237)))) (q (q (q (w 0xfe40a2891f8996 0x1a1c347867d0d1a 0x247a48dc2eb1236 0x247e0a283f905ce) (w 0x1bfc37586f70dfa 0x59c2ac491b9236 0x1cd437c82df03aa 0x12c478891b0d12)) (q (w 0x206443d82370f36 0xa6409880cb0026 0x6cc12f829505ee 0x1fc425c87da846f) (w 0x75a2acc1b3089a 0x11244778495892a 0xd8424a44498366 0x15640d98449089e))) (q (q (w 0x30405a86848893 0x8de11b84488183 0x112600680170349 0x2232227c3f110f9) (w 0x15dc2b987b30c3a 0xaac157867c892b 0x1ae415686728ab3 0x20bc27145598ab2)) (q (w 0x19ce12582d71076 0x1b9a3edc05703b1 0xa8c33e429f853e 0x1eac3fb47f18dd6) (w 0xa7e156829e9033 0xa7e14f87f10e05 0x5860b082590bf5 0x1fc639982ad0ded)))))) (q (q (q (q (q (w 0x6bc46e88630d59 0x202c3da871507d2 0x2372417c4bf07f2 0xb6c0d7883b917e) (w 0xec4417878d0e22 0x30c46548ef89ae 0x23741fc87b50bee 0x1c343bb877b035e)) (q (w 0x232e25f84d711de 0x1a8c1fc83ed0f69 0x23be25f87770ef6 0x205e0d888170fa1) (w 0x23c602387670e22 0x1c52417c82f11dd 0x20bc265876f102e 0xbc406380a311e2))) (q (q (w 0x19ec12a827704f6 0x1f7a40bc0471196 0x8342448085070e 0x170c2758109078a) (w 0x12f435287d50a92 0x188c30e83f707fa 0x1e0c05680c30c2e 0x237427186190be6)) (q (w 0x132c1f381af0366 0x1d843ba877f0e1e 0x205c3c287490cba 0x1bd440586f8810b) (w 0xa9c04287f10dfa 0xc8c193832b055a 0x3943d0887c810b 0xf9c20587b50c52)))) (q (q (q (w 0x1d2625f84cb07f2 0x1c6424389030b7d 0x132c47184690932 0x1cc437588178e66) (w 0x2b4390482f8e6a 0x9dc13d88cb859e 0x1cd4417873302c2 0x214398873b0996)) (q (w 0xd8c02a81d50fb6 0x19ea042c22303b2 0x1c843e884d10636 0x173c04080ad0146) (w 0x1c5c0d781b111ba 0xc9c15682a70dfe 0x1e1c3c7873d0f32 0x1f6c04287730efa))) (q (q (w 0x76402a81d5008e 0x202c34240558446 0x1a3419183270d0e 0x216344868f0cfa) (w 0xef4304405580aa 0x137c30e85e90872 0x146c1fe84ec82c3 0x18621dec4c11162)) (q (w 0xfe40a083ed05da 0x1dd435186db0996 0xab439846098efa 0x10c02381d68fb7) (w 0x9e4061869a8087 0x1b44417c25905da 0x79a458c3270bf6 0xb3425d8465043a))))) (q (q (q (q (w 0x19ec05280a70592 0x1c8426484d1068a 0x181a0f3c279015a 0x79c12c85fb054e) (w 0xa9c39a41e79162 0x79e0f384658e22 0x181e38782a70e65 0xa9c38b41e783ce)) (q (w 0x23c626588b18e7a 0x170c2f188d91161 0x185c30e86210b92 0xb3c1f388f109c6) (w 0x61c0f3860708ca 0x1c520f3c191032e 0x2140f3873b054e 0x79e02a82230086))) (q (q (w 0xa9c38644658e62 0xa7c04281e708ca 0x1d243f841e7810a 0x1bf437f86eb0646) (w 0x123a14fc6f50df2 0x3a41e2808b069a 0x188c30e85090b86 0x1c643e4885288cb)) (q (w 0x1cc439a873307f2 0x23942784607855a 0x1c661fc87190f93 0x121c23483a70931) (w 0x178427484df081a 0x16fc2e187d50c3a 0x15b42d945e18996 0x834244823111b3)))) (q (q (q (w 0x239625e889109d2 0x22f4206846b09e9 0x18bc3d585e309be 0xf141a588e50c52) (w 0x88c2f088bb0bde 0x178625e83e70996 0xba423588d90465 0x15e43d5827309be)) (q (w 0x9ca45ec6310c52 0x82c18a4273892a 0x167c2c6848909d6 0xba411985650ac6) (w 0xd2c45e827305b2 0x22ec43383c5095a 0x12f41f384cb017a 0x8cc19f88d884e7))) (q (q (w 0x11c4235846f04ce 0x170c30e84df09c6 0xe741fb82730b7e 0x181c09d808f0bc2) (w 0xa040b381bb097a 0x1cd41f384cb017a 0x205a09dc2ad0e62 0x75c398873506c6)) (q (w 0x97c42641d78366 0x1ccc2fd87490e32 0x4ec39b819b0312 0x88c0eb8739097a) (w 0xa7c15687310e6a 0xa7c156873d0e76 0x4ee0f3808500aa 0x122421c834b1185))))))) (q (q (q (q (q (q (w 0x206c2024189882a 0x16c4302818908ae 0xffc20084ff00e2 0x1f542f484eb09da) (w 0x132c25f86170c3a 0x1e343c784710fee 0xc8c19382250456 0x19843bb87350dbe)) (q (w 0x1ce20c4c1bb0eca 0xbdc19182950366 0x18a419388188337 0x1d242e687310db6) (w 0x11420ebc3f9097e 0x1e6c2898361090e 0x1dec1d887950366 0x12fc111819b03ae))) (q (q (w 0x1d0433d419b87f2 0x2043e583190c56 0x21c406580d709e2 0xfe425f8299052a) (w 0xd941c783568467 0x35c3e8425f8932 0x97c1d780810636 0x1d04277867b090e)) (q (w 0xdf442a426787f2 0x13c4208840f01a2 0x99c31785510bc6 0x8ac11981d30362) (w 0x1b8c191832b044a 0x1dbc334876d0c1a 0x88c021873b0ef6 0x6440cc8197030e)))) (q (q (q (w 0x3461fc84bf04a6 0x2042b480830461 0x1cbc06b81b10b0e 0x1f4414a82b30bf6) (w 0x75c17b820b0646 0x99414081bb01a2 0x11041a18197030e 0x94c0b381890336)) (q (w 0x10e11180430322 0x1e8427880e110f9 0x103c2ee85df0b92 0x178c3f1885281a3) (w 0x139430e86210b86 0x89411583b107ce 0x1dc4336877d08e2 0xc9c19587990dca))) (q (q (w 0x59c0c480430e7a 0x1d243c940438322 0x1cdc3bc83230f22 0x10e0cc80430f12) (w 0x12b424f84a902c1 0x16d406a88cd08ca 0x178c27f85190a52 0x187431083fd0b86)) (q (w 0x1fdc1f384710c32 0x2743c287870996 0xc9c19582250456 0x1b7432e87610be6) (w 0x1dfc39987750f02 0x65c0cc81910086 0x79c140813b030e 0x6ec02a8167010a))))) (q (q (q (q (w 0x21c1c088548087 0x178c1988413060a 0x188c31083fd0b3a 0x11c43fb86190abe) (w 0x1d840a582e507ce 0x1ccc3ba86dd0cba 0x6440b384cb0efe 0x216153870e80ab)) (q (w 0x32c074808d091d 0xbdc182834d0fa2 0x170c1988413078a 0xff42ca85310bbe) (w 0x138c30c87f50c3a 0x9dc13d82cf015a 0x94c3b081bb00aa 0x1e1c26587330296))) (q (q (w 0x1563c2877f07ce 0x125c074804b03b1 0xd243e8843f0196 0x170c19883c505ee) (w 0x1fd430e85950a62 0x9ec16780ad09c6 0x1543c0819904ee 0x1dd40a584cb07ce)) (q (w 0x94c3bf87850f0e 0x10c3438733010a 0x30c44588c880ab 0x247435140858cb6) (w 0x52c1fc8721010a 0x222a042c0ad0996 0xfc435388bf0186 0x198c3bb83b1110e)))) (q (q (q (w 0x169405682cf010a 0x342042c4cb11ba 0xfe4386813b87ce 0x12fc04287110296) (w 0x4ea0b0c2a700aa 0x1e243bc814b07f2 0x15425f81610332 0x237446585a482c3)) (q (w 0x202c19487b48313 0xf9c0c486790606 0x66e1fc84cb097e 0x1a2c0cc86890d0a) (w 0x1fda0b0c05502c2 0x1d5c33d41d785ca 0x9e430b82f10faa 0x11c417280c302a6))) (q (q (w 0x17dc36d860904a6 0x61c0cb81910e1a 0x79c042870c83cf 0x4ea0f3c685054e) (w 0xc9430c42318296 0x64433a82e51016 0x79c1f382310336 0x66e26584bf07f2)) (q (w 0x225c1c182110cad 0x39408e84ed09d6 0x26a08ec325028e 0x20417883af029e) (w 0x74c0d881d104f2 0xa5433d80a301ae 0xcc417b82fd0fa2 0x15842e181ef023a)))))) (q (q (q (q (q (w 0x187402d87d50b3a 0x1fdc2af86170c46 0x1b7c40a83b108e2 0x65c0c88777003a) (w 0x94c0428167030e 0x1d343b387650cc2 0x1a2415387110cc6 0x10c26581610336)) (q (w 0x218a02dc055097e 0x169413c8085832e 0xa5433d81af05e2 0x47612982f705fa) (w 0xbc41a4890d0b49 0xe9c33d82990fda 0x1d5c06580e106b2 0x18c427883c70822))) (q (q (w 0x12fc2e385d10bce 0x94c1d8814b07f2 0x9e40c3808481c3 0x167419882cf0b4a) (w 0xfa4356811d01c2 0x52c1fc84bf01a2 0x10c153871504a6 0x16c3c680550ef6)) (q (w 0x17a02dc05b0d1a 0x21c05d834b07f6 0xefc4298413041e 0x7cc0f788670e86) (w 0x15842e185e30662 0x188c30e86210b3a 0x1b9423882e509ca 0x59c0cc81910f26)))) (q (q (q (w 0xec40a5866d0ee2 0x21c27a408587ce 0x104c2a481090702 0xbc42ef85c70d5e) (w 0xb3c33d87f510ce 0x134426684cf015a 0x2140c488dd0b4a 0x52c3be83b107ce)) (q (w 0x22c43b887590f1e 0x1e6402a80430d1e 0x1f24433404380b6 0xec409d80e501c6) (w 0xfe433e873100b7 0x1cf439d84bf0e6a 0x9fa021c0550086 0x30c3544055832e))) (q (q (w 0x17141e040858ba6 0x1642068c0b707e2 0x9e413b8031030e 0x16a070c2550a2a) (w 0x31402a405b87f2 0x38e12b87ee80ab 0x3963408055003a 0x1a8c3bb814111dd)) (q (w 0x16e25f805a823b 0x17f209dc4d10cf5 0x103a0b0c2cf0fce 0xf9c1fc880b064a) (w 0xc1424684ea8313 0x624343419b897a 0xb8427186210bc6 0x10c33b868f0996))))) (q (q (q (q (w 0x1a3433e868507ce 0xab439a41898d12 0x7460c480430df2 0x1fc20f3c7db0de9) (w 0xab439d41ef80b6 0x7440f381ef0dfa 0x21120e8c0430312 0x7ce1a481ef8f42)) (q (w 0x10e0e880430dfd 0x62415681d10e79 0x28c14b40438086 0x74612e88428313) (w 0x8e4029819303b1 0x76612e885680a7 0x9ea118c2cf105d 0x1382119c2590186))) (q (q (w 0x1eac43b413b8276 0x11c14d42398f42 0xbc409d425d808a 0x314042413b859e) (w 0x4c414a42678d52 0x244448042738532 0xbcc07e81148537 0x76600b81d8853f)) (q (w 0x96c0d883190529 0xace1fc87528363 0x26c1ca810b0205 0x7dc0fa81fb0592) (w 0x19400680350052 0x1962cb8332801b 0x26e1f382e10725 0x1dcc00d80190b9d)))) (q (q (q (w 0x42e3d280ea8207 0x7d626882f90ce5 0xb320fbc6810b9d 0xfc445541fb83ca) (w 0xc8e0af81b6862b 0x40e3b980110205 0x245a024c0490685 0x1cc285432589b2)) (q (w 0xb5616b82d480e7 0xf5a193c47d06a1 0x96446f432989aa 0xcc617386508657) (w 0x230219fc2b1114d 0x133c46943438562 0xa86150886086a3 0x7621abc481121d))) (q (q (w 0xabc48941d9802a 0xd86130863a86b3 0x2a21b1c2a70e9d 0xab440640a98376) (w 0xe563b888c4871f 0x20221e3c03d1125 0xb9411843d785e6 0xfee1ce87068463)) (q (w 0x16a21bbc03906ed 0x131c47a43ff873a 0x115e01f84fa88a3 0x7d2151c2a30c29) (w 0xab42d141f5854a 0x11961548664854b 0x1682154c2a91081 0x16d41d444879136))))))))) (q (q (q (q (q (q (q (q (w 0x2441bd8854892b 0xe7c01e840f081a 0x102c10a84f10246 0x170c1df86210bc6) (w 0xec425f83f90c3a 0x185c3ea88ed0b92 0x2461f384cb09c6 0xf1a122c2ad0489)) (q (w 0x2dc18a43c7867a 0xf6e07f83da862b 0x79423c849108cd 0x120423c88b68923) (w 0x3bc2bd829089f7 0x38c02a860c8a17 0x11dc45b40558d02 0x5ac27c447788fa))) (q (q (w 0xdcc26e447d82f2 0xc721b9c34506ea 0x9cc14a8165043a 0x9b4411829a84e7) (w 0xb843cf87ab0b82 0x11bc1f087de8537 0x132c488815309c6 0x13cc1d6800c89bb)) (q (w 0x360f087e503ca 0x3061f680c1020d 0x78c224800d0bed 0x34240883e801b) (w 0xb1c16480ff09e6 0x30435182f31106 0xc04090870d04b6 0xb8413282f70232)))) (q (q (q (w 0x11bc1f584e4801b 0x8a436d800d0fbe 0x24241a18223044e 0x15cc28385970c3a) (w 0x133c136871f0aee 0x129c26484d1099a 0x52c3a2875d0cb2 0x10ac17082b10376)) (q (w 0x15e447e400d82f6 0xd0c27f84dd0c46 0x1df42ca8305060e 0x19640bd800d0536) (w 0xb8415887450eba 0x30617088fc801b 0x48645a88fb0b25 0xa6e3c983030e25))) (q (q (w 0x1126165852b01a9 0xb220e7c42f039d 0x137626d842f81fe 0x2172283c4d90c35) (w 0x1eac48a45138f42 0x13c077452b8f42 0x5f431a45518292 0x9dc12b88e08abf)) (q (w 0x2c434f456584fe 0xf0605e83c08ad3 0x3fc26d86391021 0x2fc31a457b85e6) (w 0x9b411687bd017f 0xb7c19a832f04ea 0x95413c45878556 0x1eac40f826e8b1b))))) (q (q (q (q (w 0xc3432a45a18f3e 0x168e241801a861b 0x16a610184810c25 0x141c10f812f0101) (w 0x7fc035801b0852 0xbcc130818510e6 0x78c00a800f0af6 0x8840fe846683ff)) (q (w 0x4bc2a3831f043e 0x6c214850709b2 0xbcc130806b00ce 0x78c00a800f0af6) (w 0xcb4403867683fb 0x11ec2d1421f8296 0x87e10f83328443 0x15ec11a81ff0b51))) (q (q (w 0x4bc0fe8015001e 0x78c17982c7059a 0x884102412f84c2 0x7f41b041ff831a) (w 0x3c2bd82f300d6 0xb8438141fd802a 0x7f40ff87908443 0x54007857b03c6)) (q (w 0x155443f41ff85e6 0x98615583031072 0xa8422687d70add 0x13040888795015a) (w 0x1cec17b809904c2 0xb1438a86fd0d8e 0x3ec31384c90f32 0x6141118235025e)))) (q (q (q (w 0x59c0ad815d0316 0x13ec0ff82050406 0x54007857b05e6 0x1bda097c1fd03c6) (w 0x170c42e415d897e 0x137c311861d0af2 0xfca0c2c0bd07ce 0xb8404841ff8722)) (q (w 0xa44250828884c3 0x15ec23c801a8513 0x80a148c015001e 0x141c07d8291046a) (w 0x15ec0f181fd0036 0xa461798015001e 0x444150c0fb0469 0x1204102818b0192))) (q (q (w 0x3c0f181fd002e 0x5404c829105e6 0x7f42408202801f 0x26614882f303c6) (w 0x26400782a10589 0x3e0f182f3002a 0x2663bc80bd0d15 0xb9443c87ad0fed)) (q (w 0xb941f386ce83c7 0x1d7c471868283fb 0x1fc0da85a50ec6 0x162148c7730996) (w 0x1eb40a94027804e 0x2443af40599062 0x1d9c3b982a18ec6 0x21d21b0c6d905ca)))))) (q (q (q (q (q (w 0x1cba1c8c3a3074a 0x6e21b0c76f06c2 0x12e412982570896 0x6e61d1807f074a) (w 0x1dca214c22b0fbd 0xb84150444d8996 0x1cbc233c7730ece 0x9dc0dc81d488f3)) (q (w 0x8ec23c86f30322 0x64416782a08323 0xd8427d87670ee6 0x1d8a0c8c36f0d7e) (w 0x6e6177871d0eae 0xbcc2ec81450b0d 0x20840bd882d0cf6 0x15e439781b90de6))) (q (q (w 0x185c31187d50b3a 0xdbc1b8836b02a6 0x6ec39f8653072e 0x11a43b98767059e) (w 0x54a0dcc36f09f6 0x1874397815385c2 0xa863b9875b0bd2 0x1c2c3b183f90a05)) (q (w 0x52c3af843507ce 0x1bcc39786830ece 0x114c3b984cb0542 0xd41b242a188d2) (w 0xe8c1d081a50052 0x97a014c42b0376 0xa40ce8279004e 0x109c24b87670522)))) (q (q (q (w 0x1dac225887b0972 0xe9427d81b90542 0xe8c1b780770742 0x10ac0c881bb08d2) (w 0x21ec21381b4804f 0xe8c03f83a50896 0xdc41b584848053 0x12ea013c0270856)) (q (w 0x6dc00b842306be 0xdbc03f8253052a 0x20dc34140178722 0x6961588682806b) (w 0x8a41728767006a 0x11dc36c844d0e5e 0xdbc013876908fe 0xd6a013c19108d2))) (q (q (w 0xc320c8c18b033a 0xb410341b58496 0x6b4144402d8326 0x97e0a685228373) (w 0xd6a148c2291211 0xa8606180c50d7a 0x1a0a186c19f0f89 0x1d9c1adc75f0136)) (q (w 0xd7e021872f0ede 0x165405687f50ebd 0x1a0c25c890904f6 0xd7c3798199087a) (w 0x8ec36c82e50086 0x1d9c3b784990446 0xe941d080270e5e 0xfb40fa870a86bf))))) (q (q (q (q (w 0x1c7418e85d9002e 0x12e413b82ef05ea 0xdac3dc819f0962 0x1dac1b7807d06e2) (w 0x1cbc3b3876f0722 0x1fc1af82410d7e 0x9c1d083a50932 0xd6c379401780ee)) (q (w 0x1dbc3978767002e 0x1f400b882080fb 0xdc41b5872f06be 0x10c35f401786de) (w 0xb942f5407d834a 0x9e415085d8834b 0xdc41b582cf05ce 0x18620fac25306de))) (q (q (w 0x1d8c0fa814b07f2 0x904341877307ce 0xe9424c87670ebe 0x9c03f80770742) (w 0x119c3794077889a 0x1a040c8407780ee 0xb3c17381610bb2 0x1fe1b7837106d6)) (q (w 0x1fc3af87af0d05 0x105422981a50db2 0x132c03e80170ed2 0x1dac0de86f30606) (w 0x1c2c3b387730052 0x1afc39f839700ee 0x132c01a40298ede 0x1d9c3b982e508e2)))) (q (q (q (w 0x88c11d86d90ede 0xe9403e80290932 0x5c3b480270742 0x106429040178e5e) (w 0x1e9c2e48450804f 0x9d2014c7d30b26 0xfe42784035817e 0x314034811480ef)) (q (w 0x1fe1fc857e80fb 0x1f0a05fc25b0531 0x22a4183817902d6 0x128445a826d0686) (w 0x1e120bcc5790b3a 0xb843c24191897e 0x10420dec4bf034b 0xc1c2738519092a))) (q (q (w 0x165c45083c3116a 0x15dc2b9883d0bc6 0xabc25081bd04da 0x7d611682270296) (w 0x906207837d0821 0x178c2cb88b509ce 0x128413685770ae6 0x70407742998296)) (q (w 0xabc0de82988543 0x17b419a41bd83ea 0x109424841f58942 0xa6626c87950dc6) (w 0x12fc0de81a503e9 0x1caa0d2c14b055e 0x1e54371879108fe 0x12f425087c705c2))))))) (q (q (q (q (q (q (w 0x5e431141bd8296 0x54c36b86d30c7a 0xabc395846908fe 0x2643c1817302ce) (w 0x6f413584bf097a 0x59c0bd81730386 0x12fc3c281a5055e 0x6f623f86e282f3)) (q (w 0x1e440b981670e56 0x12f43c181a502f6 0x1cac3c141f5897e 0x16543cf826f0132) (w 0xb8441b833508d2 0x59c0bd817903ea 0x12f424d84a1034a 0x2660a582af097e))) (q (q (w 0x2640bcc4bf0efd 0x69625f87328133 0x12fc3c140998132 0x26425f86c283eb) (w 0x9ae25f87748133 0x1e14021809b0e65 0x9ac04c84bf0efe 0x130425f870e8133)) (q (w 0x2f41568846855f 0xd7e434879886b7 0xbac35682e10d35 0xd561aa843e85d7) (w 0xba436843618342 0x1c521b5c8030e76 0x120c1aa42218442 0xb4423a873a86ab)))) (q (q (q (w 0x5c04042d18cf6 0xdbe00b85468103 0x192211ac0170469 0x5c00d4371802e) (w 0x6600b80188037 0x4a2008c0170021 0x5c0974129802e 0x3e00b800e825f)) (q (w 0x5e0a587cf065d 0x1e621bec0990ef9 0x21a444343918132 0xdf405e839107ce) (w 0x1e3c04c849f0936 0x130c3c340998132 0x10c2ac437d8f2e 0x4400d801c8723))) (q (q (w 0x25c0a8401b8032 0x25e08981150256 0xe5e39882e10ef5 0x54335809b0bf5) (w 0xc5a005c0130016 0x20f40754013824e 0xb4613282d0802b 0xe8634784bf0d0d)) (q (w 0x7d61be84bd03e9 0x1cf204cc0990741 0xabc43641a5834a 0x6460c88798855f) (w 0xfca0bcc1790f1d 0x57437f437d871a 0x12fc2f9415d8132 0xac436143a38b9e))))) (q (q (q (q (w 0x9ac3be43a58e66 0x1ebc273861884d7 0x10560a5849b07ce 0x103a08fc11f11cd) (w 0xb843634425827a 0xb9436544278d66 0x1c9221ac8030dfa 0xcca225c7850eae)) (q (w 0x113627f87bd044e 0x10201ac03504d9 0xfe447c40418736 0x119e18388588737) (w 0x13fa01ac47d0069 0x1ef209bc1370286 0x8a419a4143845a 0x1e1403b877a88eb))) (q (q (w 0xb1c10d81b688ef 0x8a419641b7853a 0x57c163447985ba 0x8b427a447b853a) (w 0x120e19982410822 0xc8a23dc47b036d 0x96c16382950436 0x11fc11a82068437)) (q (w 0x66c24483fa8647 0x65c00e43fb89d6 0xb7423a4187830e 0x11d61fb88a2832f) (w 0x104223dc25b08f5 0x5340cb44118126 0xfac1f083690fbe 0x22a4265858f09c2)))) (q (q (q (w 0xfe43da419788ce 0xcbc0a1833488cf 0x2ca09bc8a9026e 0xb7c09b80350492) (w 0x1d7432c8745006b 0x21aa059c5790b3a 0xb7c3bd80b30c46 0x5cc3fd84788167)) (q (w 0xd209bc2ab05ba 0xd6155859d0af2 0xfc401a86230b1d 0x2fc18e40358d4e) (w 0x11c03c807b04ba 0xafc0b24047808a 0x6bc0e8842304e6 0xc0c17e870080f3))) (q (q (w 0x1f6425980aa80f7 0xf641be414381fa 0x1a408b8111006e 0x23e0478410806f) (w 0xefa0b2c22910f1 0x23dc29f840d06f6 0xc7a0a6c14d0a46 0x134c2d5412d825a)) (q (w 0x9ce3d8858e84bb 0x9ca12fc13d04bd 0x4f40a6427385ce 0x134c26a848d0906) (w 0x4f627684ef094a 0x9f20a6c08d0825 0x62c40242ab833a 0x1c42b5822e857f)))))) (q (q (q (q (q (w 0x6d218ec09305bf 0x874096437d835a 0x4607f8010825b 0x98c07e81fb0031) (w 0x6840c683408033 0x107c0de843d0876 0x5944528724831b 0x5141f682728343)) (q (w 0x7e408083f283f7 0x98e088811300d6 0x5160a282e3065d 0xb8e1cf839d09dd) (w 0x97c199808f045d 0x23e171853f0ada 0xccc209820d0639 0xc761fe842484bf))) (q (q (w 0x23e03783fd011d 0x17a42e188f3077d 0xb3c2c685fc873f 0x10f41a9834687b3) (w 0xd6c3194347887e 0xd6a1a9c03d0cb2 0x15e4284835901aa 0x15dc41e835a86b3)) (q (w 0x171c2b4885d01aa 0x11341fc852906b2 0x2f40a5831d081e 0x1d14422867e86b3) (w 0x2221f9c33d0672 0x149c028806d112a 0x21141a684f70a1a 0x1b625682470492)))) (q (q (q (w 0x9244228023069d 0x13ba011c4ad048e 0x14fc106852d112a 0xd3e1f284d311ee) (w 0x13ac06a820d0fb9 0x8a206c34f0816 0x97c275406d80da 0x83404788b884bf)) (q (w 0xf9427684ef09a6 0x178c2b787d507be 0x15cc2cb83330aee 0x70416f408f8296) (w 0x3c419982091052 0x1e9c41e85970516 0xc0c2b785770ae6 0xc74252825e8413))) (q (q (w 0x97e0a582ad0782 0x3c2145c79f0a25 0x7521e0c84700da 0x942ea44118366) (w 0xfcc1a9884707fa 0x102c2768845106a 0x1f543cf87a10a66 0x12b412182470492)) (q (w 0x164c2ca8597094e 0x2f41568919054a 0x8c07840258296 0x171c2bc885e86a7) (w 0x1b542af883487e7 0x90c15682088847 0x2f40a582a3019e 0x9bc1f188ae8413))))) (q (q (q (q (w 0x1a1a137c79f0b42 0x986344868d04c2 0x79424983af0931 0x796033847f0406) (w 0x15bc3ea83fb09d9 0xd3447b863504e2 0x1e4422984370696 0x1d5405e844103ca)) (q (w 0x13fc0a5838f0cf6 0xab404d86690eda 0x22dc1c6811483cb 0xb0c25d83b9014e) (w 0x107c3ff879d0406 0x19c12d847f031a 0x19e18c831b0102 0xd3407888491089))) (q (q (w 0x2f42568635009a 0x17241cd8784814f 0x10405382710ade 0x1e5414c80670f22) (w 0xc6c18c808103ca 0xe3c33d8755017a 0x19a43b684ff0296 0x2092033c2ad0136)) (q (w 0x14bc1bc87d507f6 0x1341eb80f1064a 0xab42538635003e 0x45633487550296) (w 0xfe4243800701a9 0xd6c078813d009a 0x1f5441e87b30bc6 0x454138856f0aee)))) (q (q (q (w 0x14a43aa814b017a 0x26c334876d09fe 0xc9c1924115855a 0x1e540c6841f0fb2) (w 0xab404d842b022a 0x4560a5838f0cf6 0x105c0c6c3b50f7d 0xf9429f840d11ee)) (q (w 0x20f42f1835b06b2 0x9c42b785770faa 0x19c08a8791014e 0x2f4132821f0446) (w 0x13fc38a87550296 0x26c334876d0a46 0x29c0114067855a 0x14cc13883e501e2))) (q (q (w 0x165c3cf87a10516 0x2f427f80670b2a 0x1db433487550296 0x87a011c2ad0136) (w 0x19e11686ef0f4a 0x119408ac04d01e1 0x15bc2bb87a7107a 0x52c011824310be)) (q (w 0x19c04d876d0eaa 0x8e13282ad017a 0x12e401b80730645 0xcc015802f0962) (w 0x274301843d0c1a 0x5ec23e8791037a 0x1d5427f802302ce 0x3c04d876d0cd2)))))))) (q (q (q (q (q (q (q (w 0x19c0a5838f0cf6 0x8e13282ad017a 0x16e431783e51139 0x129c05388250f6a) (w 0x4f4120825c8057 0x178c27684ef0bde 0x15bc2bb87d50f66 0x1e44015802f84e2)) (q (w 0x19a43aa814b017a 0xae156809b0eda 0xf9428487a106a5 0x20943da86310c52) (w 0x52c05e82ad094e 0xac215802f006f 0x19a43aa814b017a 0xae156809b0eda))) (q (q (w 0x1f543cf882504e1 0xa8a017c5930b2a 0xbc0154073819e 0xdba015c0bd055a) (w 0x6f431f843d0962 0xac0b3817b0f22 0xff411a80730e2a 0x19ec04d80230232)) (q (w 0x2f4033814b071e 0x16b2011c265055a 0x18d4275802b8916 0xa2c13883e5094e) (w 0x1ce3d085ef0f3e 0xf1c3c888811089 0x9a40b5817b08ca 0x3c4026807302ce)))) (q (q (q (w 0x1f543d0853306b6 0x164c2ca85970f4e 0x8c0378227043e 0x52c05e826500ce) (w 0x26c3b686690eaa 0x8e16e82cf055a 0x9c41ad824901a9 0x1e7c29983f910be)) (q (w 0x87c2ca8597005e 0x14642948563045e 0x19a405e826509fe 0x19e156809b0eda) (w 0x203c0c980d70c19 0x6c4192808106ae 0x217a039c00f06de 0x4f605e82ad0412))) (q (q (w 0x18d4314834d03dd 0xde2568825006e 0x1ecc2f1808f0639 0xdc1388577107a) (w 0xbc10f822f0ace 0x2f4132806707fa 0x26c3aa86690eda 0xe0c036402f855a)) (q (w 0x1e842f1835b01e2 0x18c4314862f0a12 0xab425384ad09d6 0x97a01bc14b017a) (w 0x178c275835b069e 0x15dc3ea883d0f66 0x83401b82710ade 0x4f405e8265043e))))) (q (q (q (q (w 0x26c3aa86690eda 0xf0201bc06f055a 0x14cc2f1827107ca 0x166c3cf87a10516) (w 0xbc01b85950b2e 0x14c041860d013a 0x2f409e871500e6 0x3c3b686690eaa)) (q (w 0x26c0a5838f0cf6 0x15c3fc402f855a 0xbac167836b00e6 0x26c1598784806f) (w 0x9a401b8221055a 0x8c213802f02ce 0xab404d800b04ca 0x19ec1b582dd059e))) (q (q (w 0xbac130814b071e 0x118426484e88047 0x14840db83f903be 0x1c20d844101aa) (w 0x146c2ad848708aa 0x32c14e81a70faa 0x63406a400784b6 0x14fc1cd88f7082e)) (q (w 0x114c1ac804107ca 0xa740d381cb000e 0xd6c07880cb009a 0x20f43d985e30a0a) (w 0x15bc2bb85750b92 0xe3c05e82ad04e2 0x148c0dd825b0296 0x14c40f9843a800f)))) (q (q (q (w 0x1341eb80f10962 0x18d43c881bd003e 0x1d5405e84ad014e 0x1fa4003402f8cd2) (w 0x14a42d8802f04e2 0x19a43aa80bd0f7a 0xe3c33d800f0eda 0xc1418382f70296)) (q (w 0xab404d83030e2a 0x21141a483aa800f 0x1ac13883dd095a 0x1e7c3d0828b0902) (w 0x1bbc1b78531064a 0x19ec05e80070106 0xc0c38a814b071e 0x42003c2ad0136))) (q (q (w 0x12c41eb82c906aa 0x5ec3c881bd087a 0x221412d800702ce 0xab404d83030e2a) (w 0xbdc0a5838f0cf6 0x12041d68498800f 0xf5c0d983250926 0x1cc0d88053052a)) (q (w 0x221400384270476 0xc0c190871504b6 0xbac1b5802305ee 0x2c13282cf05ba) (w 0xe3c33d82ad0136 0x11da003c2610296 0xd6c005c52f0b92 0x1c5412d82970196)))))) (q (q (q (q (q (w 0x1c01282f70606 0x26c0a5838f0cf6 0x167a003c261055a 0x146c1c4845907c6) (w 0xd0c0a9858f0272 0x187427589191152 0x15bc2b987d50b2e 0x4617084cb055a)) (q (w 0x8e1b7823d0c7d 0x1a9c3a883f104e5 0xbe2588022804b 0x1c443c4847f087a) (w 0x1e8c33d816702f6 0x4436f8245106a 0x1d343b280bd026e 0x9417086630cc2))) (q (q (w 0xf8c4614011855a 0x51c09c838908b2 0xcb40a9858f041a 0x165c30e84eb1232) (w 0xab42b785730faa 0x1f0a01bc2e10996 0xcb4092820d028e 0x14242e684eb1232)) (q (w 0x185c31187d50b3a 0xf8c1f785ad1216 0x1d94211817d0726 0x20d426586610e9a) (w 0x2f401b86d5048e 0x9ba020c2e1055a 0xfbc24483690302 0x1684275815307c6)))) (q (q (q (w 0x164c2ca87d50f56 0x1e22026c2e10996 0x11a421880230fc2 0x1eac2a781530886) (w 0xb7c0cd86290c5a 0x246419681470272 0x8ec208878b009a 0x12ac38880410dbe)) (q (w 0x1b543d1867b02ce 0x1b1401b8245106a 0x2f415680250022 0x198c330874d0eca) (w 0x72008c2e10996 0x10ec00f84b10fb2 0x1fb43df83490c6a 0x3c17983bb0762))) (q (q (w 0x116436f878909d2 0x176c485891108b6 0x2f43de85231186 0x132c330874d0eca) (w 0x19ec182830705ee 0x1ecc2b787d505fa 0x54c1c484690aee 0x163c1f886a707c6)) (q (w 0xde17085730c3a 0x1ff404588b301cd 0x15dc41e8037028e 0xb8405e82ad106a) (w 0xbf433d825b05ee 0xd2020c3030e22 0x11fc21e84b10046 0x5ec0b987890dbe))))) (q (q (q (q (w 0x198c330874d0eca 0x6a01ac16705c2 0xbcc441835709ba 0x1684298401b84b6) (w 0x1a9c3a883f101ce 0xab43fc804b0036 0xa5c06582e1017a 0x242c137401b84b6)) (q (w 0xdc3e1404d8f56 0x13429880eb028e 0x5bc0be839307de 0xa5c065801b0dbe) (w 0x1040b380350d8a 0xc14388867b04b6 0xbdc18182fd060e 0x19843c682e10022))) (q (q (w 0x2f400387650e9a 0xda2003c261055a 0xa92008c17b02e6 0x60c00dc635015e) (w 0x16b41b481710302 0x6c00440118022 0x304008816f02fa 0x11641c485b30b5a)) (q (w 0x1eac27581530b1e 0x16541fb87d50f3e 0x196445a81210b26 0x46265875d0e8a) (w 0x18c27484090129 0x24041f5890b08b2 0x20dc3ea87ab0b1e 0x13c2c985950b32)))) (q (q (q (w 0x1ef405c8343045a 0x52c06082750a2e 0xedc3df401b8996 0xd605c80af0c6a) (w 0x35405082490f7d 0x14a4476803501d6 0x1ef41f0845b08b2 0x23fc0a9858f032e)) (q (w 0x1f5441e85970c3a 0x6c2b785770ae6 0x1d1432c80b3001a 0x1dec265814b0eba) (w 0x3ba00dc3070606 0x172428485dd0112 0x1dd41fc83c90ba2 0x30413687bd095a))) (q (q (w 0x52c3ae87450cb2 0xdc201ac6850eee 0xbcc041809701f6 0x1d7432c86db05be) (w 0x1064858428806f 0xbcc01680a30191 0xf8402086db006e 0x1a8c23483dd07d6)) (q (w 0x21ac0a9858f0446 0x15cc2cb861d1212 0x6c414b80cb006a 0x1d1432c801b0d82) (w 0xc1418382f70eba 0x1c3417e867b04b6 0xe5c3bd80110606 0x1a143bb826503ce))))))) (q (q (q (q (q (w 0x8c022847a8037 0x11fc395843d0962 0x1a8c3bc86db05e6 0x6ec059800d02e6) (w 0xbf433d82f70ef6 0x360b383030e1a 0xbcc1ab84dd09e5 0x39a016c25b1106)) (q (w 0x1a8c05a886b0a6e 0x32c3fc804b005a 0xd1a016c25b052e 0xdc441b80d708d2) (w 0x96c14b80830456 0x2bc00a40358cf6 0x1ef43e184f90aee 0x5bc0be8779006a))) (q (q (w 0x32c01686db02fe 0x1b040d88047052e 0x96c00d8167001a 0xc1c182870d0cf6) (w 0x4417b830305fa 0xe5c3bd814b0996 0x79c32c87450eba 0x99400386850eee)) (q (w 0x360668008800f 0xea402885110b75 0x104c078808d113e 0x132c20587328023) (w 0xf9c1458629002b 0xaf4399401b817a 0x192c39684b510be 0x2f414585310dde)))) (q (q (q (w 0x23b4399402d8cfa 0x46c4294035842a 0xd4016403787fa 0x2f41c8828b0c52) (w 0xb6400d80370cfa 0xa2c2ef84cb0726 0x1cd41c8873b07ce 0x197a00dc67d017a)) (q (w 0x12c425c8421085e 0xb60ca843d06ae 0x1f7c25a83f30bdd 0x5240a685708083) (w 0x2f41f3828b0bbe 0x11401a8040808b 0xb439b846b08de 0x1ae400a82f7006e))) (q (q (w 0x11a42ef86290036 0x1ca439681850516 0xb3c26580bd0c96 0xbac168836b05b2) (w 0x19f439d83e70726 0x21fa00ac7350722 0x8c2df82210f4e 0x1ce41a484b1078a)) (q (w 0x11fc3958603087a 0xbac326817b0e6e 0x6e0b382d106d6 0xf6c1a0810f0155) (w 0x20409881330582 0x12e40f0861100d2 0x81c31f802d096e 0x11fc301843d0402))))) (q (q (q (w 0x8e1ab800f0c9a 0xb626588e30e65 0xf2c2fd809d0305 0x804103861100d2) (w 0x604016846908d6 0xd5c011873702e2 0x99400d86b90fd6 0x2f432587290e5a)) (q (w 0xdac00782e9059e 0xe4c0b382eb05a2 0x197a00dc73b07ce 0x1f6407f85fb06c2) (w 0x12c425c84210592 0x8e007847f087a 0x16cc10a820f08c5 0x52427b80090a36))) (q (w 0x4401b83b3076a 0x14c42ef87bf0b86 0x10b41a586170c3a 0x132c46a84df0a56) (w 0x1187ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,69826907742261),(4,15089733908562725355524),(5,10367642194755084623894),(6,1012654901440759690489686441988),(7,102815948365981),(8,3506508441884089108839390278131776586557917824175343393011783062389833732),(9,2555818842243952729146609094492166),(10,572003886215634980),(11,240188780329896536974230487065),(12,619035913626977496358974627987),(13,2576106205723418636920902908157977),(14,89070240825440),(17,567033968905953900753470070848),(18,3164370372722113093386616137252889),(19,124825317342716425280978979),(20,16118796210816062383851914162965127193),(21,980486898604376493412441407535),(23,584376311982869157375995256966),(28,89070240825351),(33,1384505),(36,1884359),(40,1188972292932182020),(42,846776247090651260),(44,314474552895139033872236732464),(45,38388006895679902000291865),(47,1582216129874555527191914881269764),(48,212522434585259103273066868442397856799337966311882756),(50,15495557789980421390368),(56,14942214005766452543494),(59,103367843581523604846321686),(60,69217976866453982148853923),(61,837769594772398143),(62,66497856869822970247463045),(63,93998668479510228742160406),(66,68915450169053607925415964),(72,4686035998007800537148),(75,8117414155484147146900),(76,974901),(77,37782510914149167575506969),(84,990894183341326377),(95,102816619479190),(104,37782916742528135302717465),(106,10256777044239291965458),(108,100617260679317),(109,12215107735),(112,6936818044362253762588),(113,103366241099939),(114,846776247090651232),(118,1261038683667202055),(128,66801232054392092378579076),(129,128657491853438),(133,11843061914494528831508),(138,84626873593025476285333509),(142,47152792987452248972312601),(143,28683330126454147512456834814838543505086860197911),(148,797232802361991302),(150,105015575666849),(151,842268249014116476),(157,14020376775865171681388),(161,470474041341850402655652970643),(162,96717644530288698027515933),(166,12986944727635061776393),(167,1319068),(172,130869835760325128897200163),(174,1474679),(176,815241700896677949),(178,96718677547956825762406441),(188,974944),(195,815244452360765536),(196,855784546460934291),(200,1015927),(208,792337844879021218978687459369),(210,974912),(218,11437553315291949621286),(220,93695551328666912121233430),(231,6003863144137381506567843132768264),(232,104465886945443),(235,14020097521898190544941),(236,12282306723),(238,15768827496442123310264593983873584913044992463107832351424518),(241,314474552636884617939814580269),(250,1884279),(251,6936791012318324490366),(253,38388006895667805828874269),(254,2535568624824531810044838058237984),(255,8154442768664294170794),(268,3383611),(269,75566350083975525657141416),(280,815232355047809069),(281,99516809453715),(283,127005875314844),(284,15385147558010427047996),(287,128654404575399),(305,31240651139918533562074676022014427268),(307,8412530538214551486492),(309,974932),(324,11437260579666835849238),(328,792310943992116007042155880473),(329,104465887019143),(333,1026920777310019647),(335,66497819940297229112336524),(336,693263348769253147002838130710),(340,540417582215828345356596821566431277760518),(341,6936791021115491385477),(343,1491063),(345,2576106206328656309979313431003161),(347,234973840395912376422046390803157348393671558875545618),(351,71333560175307484032245923),(354,855787295844155546),(357,14794640053176776130566),(360,12482748469),(362,100609676517435),(365,4612068869479650795545),(369,210015244378174),(373,10469482549),(381,96716463916148333211803673),(388,93696104717478324525719593),(389,93696104717478324525588505),(390,1031427131153162388),(391,14093884494344469569567),(394,309510702520570672447161049110),(395,2555776747748960717202868393869318),(398,12987079838376688885791),(404,15237582615369187237914),(405,815246651317002387),(408,85838345315541998721253396),(411,89070240825411),(413,21878194247),(415,10330469437794794242065),(417,11806208974137992618001),(418,9224173766658688598148),(424,562999986905186364),(427,7564011842069960360093),(430,12913288357932669026334),(431,8456216629),(433,314466089639728555113471746068),(437,11543224373),(438,923326993851793540),(441,6862990525223865991300),(442,1058434982672908420),(443,3286111874179291240596150509764612),(446,93696436957031684236566569),(449,1531270608053706772),(456,466997),(457,37782326446705681700921369),(458,38085074432970196420640784),(463,127243427466073787505082404),(464,974872),(465,89070240825463),(466,92364748562457),(468,184723389906960),(477,12913153249393756520478),(478,65139919988403118505392991128179048454),(481,193520556695584),(492,815232904803655741),(511,2576128491667288936085706539925510),(513,12913288357382577635358),(514,1648378493627318318),(515,11437553315291949621270),(517,14093884496543493054526),(522,2576175540642705673637249776287769),(538,98967589756989),(548,1744480360882367976155257424183302),(549,14094150211672099004481),(551,12544348967910376710164),(552,846844682090599974905636642841),(555,1582191373794258791636246970105860),(562,421969742677092898114105378711087295365124),(563,314473646569853337156889067552),(570,12987079838376621940768),(583,23575750763100529028571140),(599,15532708014095745040434),(622,8080529691580627828893),(634,32039854998555396720312336),(636,14647012050793696116740),(638,14794766178158820032578),(640,10293760624173689438274),(641,240188780772717486579109855257),(642,3481897),(644,3547417),(645,2393477854722759284787159343742984),(647,3252489),(648,3350793),(650,102816485318825),(652,14351918195407746891782),(653,14462598659850004201478),(654,128451984121095870547787811),(655,262473514794756239832709087236),(657,15089787958356128956422),(658,129358678485806842428817443),(660,3252503),(661,15385147566806989971476),(665,3449113),(667,3121433),(668,93694961032856553415655449),(669,3219739),(670,14610226646838981910546),(672,3350811),(673,3416349),(676,3547421),(677,128452869835063674763231274),(678,15385134061506068627506),(680,84628386293598462681464849),(681,118780098020886115820675078),(683,3449129),(685,3219755),(688,3547437),(690,56826228951972103793852444),(692,1531274456545304595),(706,3547447),(708,12950091770787864870978),(709,3416379),(710,103366643851412),(711,1711437685778513980),(712,56826192017950459277180956),(718,3547457),(719,14499618272979467206722),(722,103366375415972),(725,33551602663466231138893870),(727,96716463925155532466659369),(729,15053020595190753755202),(734,756693807639068712),(737,3449173),(740,3383639),(742,14093884498194169839678),(743,89070240825470),(745,1026909785281298532),(753,3514721),(754,8486317514509389709340),(756,3449189),(759,1531277205727518740),(760,3383655),(761,89070240825430),(763,89070240825428),(764,1053962173263806516),(765,89070240825408),(766,102262970523709),(773,815240603533221912),(774,89070240825468),(775,12617996332616766644249),(776,8043699253277296517184),(786,115758226189219107797663769),(796,986391134744920196),(807,29015916924344762684801028),(819,51510160895823749418672850371321397252),(829,1523770),(832,103366241001619),(844,2892057),(848,9224227823600461521050),(853,8449455562005795930140),(887,84628386293598462681448465),(909,14499438109751106387972),(912,37783433305408145155653652),(917,129757876101284),(931,824258249222234176),(933,2393557092255444856382902600122388),(936,85766269313049),(939,14093884482798926438459),(976,3416405),(978,2629913),(979,3383607),(980,97019507036796783646097433),(981,3416445),(982,3121473),(983,2535603287145631800695834573996057),(985,3514709),(986,314473646569853338256736239648),(987,125909249400996),(988,125909249466541),(989,21103969127243849142436033708729483272),(990,119688341966159519812812806),(992,14020088513048594579485),(994,842272647731773588),(998,3137879),(1000,104465887043734),(1001,96717644530288697490612249),(1002,3383679),(1004,9224227824150619857043),(1007,2150158270771006118235229424582662),(1013,97318120980524),(1017,100616656674966),(1018,15385147560759206051860),(1019,14020097521898190503981),(1024,1582191373794443236556237485244420),(1033,103366375415956),(1038,129757741351075),(1042,1720444882952634419),(1043,94905362591999278646181930),(1045,100617461874751),(1049,100617260679314),(1052,732891636823294734149783724068),(1053,6752323572681075851292),(1059,84628386334139105665007636),(1061,96716463925155532466528281),(1063,8449455562006669402260),(1064,1040435979809603753),(1065,12987070831177568526368),(1069,69294386207636705716422661076643135508),(1074,1531291499445788692),(1075,12544348973407935283220),(1079,1891580571160510556),(1084,96718677547956825762431021),(1086,1531274456680013844),(1090,8670825501939333521581),(1091,37783433282889047305846804),(1092,56826192044974808035991676),(1094,114860497212360430753120276),(1095,846776247359086725),(1096,1720444884832141391),(1100,15827558634415791964168),(1101,186922681524244),(1103,1531270607986597908),(1104,1261038684137005063),(1108,96718751334932021089001513),(1110,13134568226422339739683),(1114,96717644530288698296041497),(1117,186923151433795),(1119,815240602995916828),(1123,115457101795695841316945967),(1124,815240603533221972),(1127,127008962420909),(1128,170159296017521807157260225651225168838662),(1131,309521885453336991442053496864),(1133,100059383668761),(1134,100617461989524),(1136,55012803243485373355442204),(1140,125906229502115),(1141,125907236200621),(1154,106390084249006641368277017),(1155,2555846082063747991168796903096350),(1156,96717644530287598515912729),(1157,1711436585058664493),(1160,1711436585059000380),(1167,4686035998007800373277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1712436,get4 s1712436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1712436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x136c07f86390591 0x804103861100d2 0x1fac1ab801108d2 0x5ec0b881810d72) (w 0x6c17b80230e6e 0xba400a816704d2 0xb3c175836b05a2 0xe4439d83e70726)) (q (w 0x1cd43268731017a 0x19f439687290c96 0x134c4634007800e 0x16dc2da859f0a32) (w 0xdfc1cf40118752 0x1c6c232401586f6 0x72406f82888037 0xce400840238356))) (q (q (w 0x228417183c5113e 0xec01f850a8023 0x14cc008402d807a 0x16542cb87d50f42) (w 0xd620984750b26 0x1ed42ef87a110c9 0xe201bc3fd063a 0x534078403f818a)) (q (w 0x165c2cd85330bc6 0x30c06285bc8083 0x11634886b1001e 0x1a7406180c5066d) (w 0x8b42998064808f 0xef2025c14b0dde 0xb8c232801b094e 0x52c01b8034809b)))) (q (q (q (w 0x10401ac59b0bc6 0x1ad2029c1450083 0x52c02940578086 0x212a029c3e9016e) (w 0x2dc17e814b0082 0x10c358404187d2 0x13ac109864e80c7 0xa3414484a7049a)) (q (w 0x19605d80b101ba 0x1eba033c10b0665 0x21ba036c4cb05ca 0x104c1d4846f002a) (w 0x148c2dd83e70996 0x11ac19487de802b 0x15a426f80f508de 0x17742ef87a10f56))) (q (q (w 0x132c28d853b002a 0x3c305406f87ce 0x206062860c80e7 0x1ed4041c3f90ded) (w 0x19dc1f3814b0113 0x2412047c6fd0996 0x1bda041c6fd0106 0x20c2ee85c900ee)) (q (w 0x96c17b82970196 0xbf433d83030dce 0x1aca03bc08f0cee 0x7fa041c2b10086) (w 0x1cc33a408f8202 0x19c417285fd07b2 0x244343407385ce 0x1dc346807380e6))))) (q (q (q (q (w 0x12c0084095800e 0x1e842c987d50296 0x462cb85330b2a 0x93427584f90055) (w 0x119402684a7049e 0x452015c7d50f4e 0x89c02640a18176 0x12e43dc404d845a)) (q (w 0x14cc05040a7909e 0xae2c985970056 0x14243e980a10099 0x179c3d387d50b3a) (w 0x2092057c14b0bba 0xacc30780b18f9a 0x3c04240b387f2 0x11a042c6a90dc2))) (q (q (w 0xdda05ac6d30316 0x18f431b818b0d02 0x540008003000a 0x12c00887d3044e) (w 0xfdc1fe839d059e 0xf6401880ad0f6a 0x7ec03684cb0f5e 0x61f3814b0826)) (q (w 0xe28a80e30b21 0x142411380ed00dd 0x401a85e70fa6 0x2d400180450096) (w 0x2b401886ab010a 0x19ec12a83d904ee 0xb3c16b839d07fa 0x52c3d7806d0f6a)))) (q (q (q (w 0xf9c265800700ee 0x2342000c09503f6 0x1a82001c1fd06fe 0x12c40198345014a) (w 0x23a442787b911d6 0xc1417b80150536 0x19140a58255060e 0xbbc18186470e12)) (q (w 0xc36682fd0cf6 0x1c143228307060a 0x104c23a83030e12 0x2422001c3e70296) (w 0x1617284e30f5a 0x3541c2846b0a01 0x21f442383c5010a 0x2b401886ab0bde))) (q (q (w 0xb9417383d904ee 0x15a42c784df059e 0x1e843d588911176 0x179c2ef87d50a12) (w 0x9541f384cb0bba 0xe400a85d28023 0xbdc00182970146 0x52c1e18307060a)) (q (w 0x62c0cf82790062 0x19ec12a82ef04ee 0x6242e9400385fa 0x3b2019c2f70536) (w 0xc8400a87f50a62 0xf0c18383050006 0x62c01980ad0296 0x9e413b8031033e)))))) (q (q (q (q (q (w 0xbf433d825505de 0xe48283f90dba 0x14200ac5150d85 0x35442380ef0176) (w 0x8a43de850f0a52 0x170c48488a10ad2 0x188c30e859d0a12 0x132c00182e509c6)) (q (w 0x52c1e183070606 0xe48283f907ce 0x14ac28281cf0789 0x3c429885350f42) (w 0x67c0c580ad0066 0xbbc13b82790062 0x1eb41a1403384aa 0xcc36e82e509c6))) (q (q (w 0x5400286dc8067 0xc049808d0066 0x44482841307f2 0x132c00380770296) (w 0x19ec183830307ce 0x604a800105fa 0x1122001c0430d85 0x16c0014005807a)) (q (w 0x1cc00080338562 0x1b1a000c00700ee 0x1a3415880398086 0x103c1fc8784808b) (w 0x222413b406d8296 0x1b2037c25505e2 0x2dc1f488470d32 0xa54065806f0d5a)))) (q (q (q (w 0x1c9438a8255052e 0x21617b82fd0606 0x1b6000806d0d19 0x219404e840b0009) (w 0x2b43068037108e 0x9e437180310316 0x8b4114822704ee 0x1e8445a8333059e)) (q (w 0x2bc3ea859d0a12 0x1b42ee85e70bbe 0x52c3b687550cd2 0x43468045010a) (w 0xde003807704aa 0xac06580bf0e29 0x1b8c11487d300ce 0x2b4306804b025e))) (q (q (w 0x1a0413b82790062 0xf9435682f100de 0x95401b83e907be 0x52c3b687550cd2) (w 0x43468045010a 0xdca015c00700ee 0x9e434080310316 0x183201bc2f504ee)) (q (w 0x1b63408257111e 0x1a04018818b0c19 0x2d617a827704f2 0x2e62c987d50895) (w 0x21633d80850b5e 0x1b8c17a806d0169 0x19ec02086ad010a 0x4022868d0056))))) (q (q (q (q (w 0x211a015c00700ee 0x1bc35680b70016 0x1c5414b82950196 0x11434682f70606) (w 0x2e000800700ee 0x14a02ac2f100a9 0x1b8c02a86ad0016 0x1dc022868d0a2a)) (q (w 0x401586c7000e 0xb4c05c88b48017 0xbf435680b50dc6 0x1a34005867b0082) (w 0x40038077008a 0x1c5405987848017 0x954129807b0057 0x1c03b80450016))) (q (q (w 0x1ca000c0010d1a 0x24c002400b8066 0x14c41da8909108e 0xfe43fa88870b2a) (w 0x241420980ad059e 0x4413d82770786 0xc14183867b04aa 0xf9c26582fd0606)) (q (w 0x5843d740118296 0x59c00580730022 0xf12005c4cb0002 0x14c43d0852b0866) (w 0xd43e94011908e 0x3ba019c04b0386 0x24242b481c3000a 0x167428485c30686)))) (q (q (q (w 0x2442c786230c3a 0x19da002c14b07ce 0x107c10d40558106 0x1ba417b87b70962) (w 0x6ec18186e705fa 0x461f3801080db 0x141426f84310399 0x13c29885350f56)) (q (w 0x442a9851b0aa2 0x1bea027c3e702da 0x10d4190804f00da 0x132c0b38005059e) (w 0xc1437886ed0c82 0x32c14a81a7060e 0x1b9c12d82f7052e 0x1617e86e90606))) (q (q (w 0x1a52027c0910ded 0xb9c23f87b7005e 0xbe321804f086a 0x22141ab84dd0bf1) (w 0x13c21a82cf04b6 0x1bec00880b70d2a 0xa5c0658167005e 0x19dc02a80050d66)) (q (w 0x1b9c12d82f70002 0x2c17e86e90606 0x19dc0a58089000e 0x2c00383e70996) (w 0x4240f68334800b 0x14c429985430b2e 0xfa40658045108e 0x1b8c3a886ad0fa2))))))) (q (q (q (q (q (q (w 0xbbc178868d0e2a 0x9ec13b80ad059e 0xbdc33d825502ce 0x14000830305fa) (w 0x1ab402280528017 0x1a3417782f10dc6 0x40b3825504ee 0x1a32008c00b000a)) (q (w 0x53a017c0050562 0xd41ee80a9021a 0xb3c05688b50096 0x40b385a511ba) (w 0x1ab201ac00b000a 0x22642c1404f8102 0x7c1ee86670066 0x40a780c70152))) (q (q (w 0xf0c056804b000a 0x7e0a5802d015e 0xd8c00f80c50be5 0x95c0568565008e) (w 0x59c13b827f04b2 0x19ec020800b0002 0x440178095006a 0x6fc154853c803f)) (q (w 0x6d437182b9019a 0x13417a824b080e 0x135c3aa86ad0e2a 0x165c2ab82190f4e) (w 0x22d42c987d5061e 0x22840508475059e 0x165c2cd85330bc6 0xd400f82cf116a)))) (q (q (q (w 0xbc04a814b0082 0x19ec00580050002 0x1401c401f8022 0x14cc423402d803e) (w 0x22d43f985970196 0x237416a80ad009e 0x1b1c01586ad0466 0x7c016868d0082)) (q (w 0x40b380110cf6 0x1c03b800b000a 0x28c0ad801c8003 0x1f4440982950062) (w 0xfc446b40058b4a 0xbdc002400b8452 0x1c8c12a83030e22 0x1c00086f905fa))) (q (q (w 0x1d44265800a8023 0xbc43c686df0d4e 0x1c8c00882cf05de 0xac400386f905fa) (w 0x1602005c0010d12 0x6c38d84190a3a 0x1d9428d84570c9e 0xa2200fc74d0cc2)) (q (w 0xae2be85310542 0x444016c12b01b5 0x204c0a182c503f2 0x9f40ce801d01fa) (w 0x1be412a8105117e 0x1e34012800f000e 0x434482b10016 0x6c067851a805f))))) (q (q (q (q (w 0x77a00dc57d0056 0x1d9428d801f0ab6 0x23c089401f8cc2 0xc7c03a821d02a2) (w 0x137c235801f0232 0x89c116801b0f56 0x198433187650446 0x1e3434482b10e9a)) (q (w 0x3f404e8711056a 0x6e36f800f003a 0x13e438d8419095d 0x16ac30085ff07a2) (w 0x20e4235846f080a 0x173427584df0046 0x1e9c3ea87ab0aae 0xccc2c985950b2e))) (q (q (w 0x1d34330802f0036 0x1e2440987110996 0x67400e809d061a 0x95408288bf04fa) (w 0x1b7c00780070df2 0xac4005878d004a 0x4d400086890176 0x67400e80fd04c6)) (q (w 0x3c45f825504fa 0x1b7c00386f9020a 0xac4005878d004a 0x6e00086630d12) (w 0x3ac015885b0a5d 0x8e069877e803f 0x7e158801f00cd 0x1ac25983b90031)))) (q (q (q (w 0x3f404b829f0156 0xf7400d801e8033 0x98c09a80230032 0x1c440ce801d01fa) (w 0x3c45f881304fa 0x9408286630dbe 0x1a24158800b0f1a 0x1c00086f904aa)) (q (w 0x6e0c7881c8033 0x6e414481ab0809 0x22fc40987110046 0x167c23485ff0036) (w 0x242c27083ef07c6 0x1f543d584eb0b1e 0x164c2ca87890f4e 0x8a40b282e503c6))) (q (q (w 0x1be43a687650032 0x9408284cb000e 0x1a24158800b0f1a 0xf4c0ee40198002) (w 0x13ac1a1809f08c2 0xc2c41382b90b9a 0x1f542ce84070612 0x185c31187a70432)) (q (w 0x92c16b84cb0562 0x58c3db8788803f 0x88c3ef820108d6 0xcb417d88a90686) (w 0xac43a686610eca 0x101a011c46905ae 0x1e9c10c802b823e 0xf8c011802f8b26)))))) (q (q (q (q (q (w 0x8e2c784e107de 0x1694388824b003e 0x19843b281550316 0x132c00386f90e9a) (w 0xac40058025020a 0x6433d82d70d12 0xce00086df0f1a 0x7c3d381a90369)) (q (w 0x1e2200fc2b10c2e 0xd0c3ef846b014e 0x19843b282fb1152 0xbc16b82b10e9a) (w 0x163c27083ef07c6 0x204c388824b003e 0x1d9436f8033117e 0x1c37c874d0cc2))) (q (q (w 0x2c01281050996 0x19ec16b86890562 0xbe000878d0032 0x204c388824b0055) (w 0xf8c234801b117e 0x1e242c784e107de 0x78c3d382190f56 0x68411485930b2a)) (q (w 0x6433d82d7005e 0x1e342658025020a 0x1a24158874d0eca 0x1c00086f90016) (w 0x92c00f80228033 0x1d94007867b05ae 0x1694388874d0cc2 0x1c37c801902ce)))) (q (q (q (w 0x9408284cb0dbe 0x434482b10016 0x81c10b81288047 0x11a403e8117040a) (w 0x7c2c784e107ba 0x1f14034867b05ae 0xcac01188bf003a 0x1d942658025020a)) (q (w 0x1a2415886610cc6 0x59c2d287110016 0x1b7c00386f90032 0x7e000878d0002) (w 0xf340dc800d0b65 0x1cac2e6858f0f16 0x11cc3d387d50f56 0x164c2ca846908da))) (q (q (w 0x1d94172887900b2 0x1a24158874d0cc2 0x1e34114800b0002 0x1be40b385a50e22) (w 0x1e240b48175000e 0x400c801f02ee 0xbd4012878c801b 0x1c441be878a8033)) (q (w 0x146a00fc8dd0e56 0x2410880a1028e 0xadc07b82510576 0x19843b2877f0802) (w 0x150433d82b10e9a 0x7c0d1801d013a 0x167c2d9801b117e 0x242c234847307c6))))) (q (q (q (q (w 0x1734275813b0b1e 0x8643ea87ab0a66 0x165c3c4867b0f4e 0x41417885930b2a) (w 0x132c012887903c6 0x8a4167874d0eca 0x2c00680190dbe 0x437c86890562)) (q (w 0x26000878d000e 0x1a2402180e50049 0x2436280070df2 0x43c680110002) (w 0x6417e87228017 0x123c073400d85de 0x8ac02e82970196 0x14242a483350212))) (q (q (w 0x2dc27186230b3a 0x1a9c3a884cb07e2 0x1c4412a82f10f1a 0xc0c18283070e46) (w 0xb3c3b282f705fa 0x22fa008c00d0dbe 0x6646e81d5035e 0x193c02f81db03e1)) (q (w 0x19843b2834d0696 0xfbc22f83fe8037 0xd441cf84390776 0x17a42e684eb0036) (w 0x188c30e87d50ac2 0x1e243fb84710c2e 0x59c0c38199013a 0x8ac29185db0032)))) (q (q (q (w 0x21e417d8223044a 0xb3c3a686610eca 0x414265800d0dbe 0x4401282f10e46) (w 0x1a2400486c50086 0x1c00086f90016 0x66403c883a8033 0x16543d581d70f12)) (q (w 0x3436f82530032 0x10c0088025020a 0x1c37c86890016 0x6600080090d8a) (w 0x1eac41381eb09c1 0x221a00dc4cb0b16 0x1941dd83d107c6 0x15f431485390b9a))) (q (q (w 0x8ac29185db0036 0x21e419782fb044a 0x1b7c16786610eca 0x1c8c12584cb001a) (w 0x10c008802505e2 0x2c34480090d8a 0x3600080070df2 0x3341e783ef056d)) (q (w 0xc2c15c84e309c2 0x1e9c10c87ab080e 0x92c00685930b2a 0x132c167874d0eca) (w 0x941788723020a 0x2436280430022 0x1c37c800b0d12 0x6438840098002)))))))) (q (q (q (q (q (q (q (w 0x43c680010012 0xf541da80f88003 0x1adc17886908013 0x361f184e28017) (w 0x3aa008c2e70f81 0x23843e240198a6e 0x4200dc6970656 0x6609f80b70032)) (q (w 0xafa00ec2ad0135 0x236c02b401f85de 0x1612980048047 0x2012c2a70051) (w 0x1eea014c6850742 0xa22015c30301a6 0xac03f80250382 0x1bd40ae8000804b))) (q (q (w 0xbe04c80068057 0x221a011c2a70045 0x16ca019c3e30766 0x1dda01ac47308da) (w 0x1bd201cc1790002 0x18943ab4041800e 0x14e40588450808f 0xbf4023404b80fe)) (q (w 0xbc41778692808f 0x1b0404886c4809b 0xa41588003008a 0x10540bc4003859e) (w 0x64400040458002 0x247c351404f8ef6 0x11c33d82f100a7 0x9ac3ba87770082)))) (q (q (q (w 0x1061678029008a 0x102001c04f0006 0xe02780030086 0x1e0ae80070055) (w 0xac41d2805b0d81 0x1dd446480528057 0xb9c34086a48083 0x402284bf0746)) (q (w 0x474051882a808b 0x1143ba88c90bee 0x3640ad80390056 0x169412988130062) (w 0x13c26580030052 0xe41fc80248057 0x1b04386830301a6 0x8c15780010eea))) (q (q (w 0xa402784cb0056 0x1044094025800e 0x7640018039000e 0x13c0fa8001004a) (w 0x94c34088328057 0x8dc0d980070083 0xe01280030056 0xe4003c3f90095)) (q (w 0x1c343ba830301a6 0x401480250086 0x1a000c003055e 0x133c006400381a6) (w 0x1b944278780800f 0xe1427e400d84aa 0x139411c88bb099a 0x1eac00387a109c6))))) (q (q (q (q (w 0xa6237800c804b 0xae00689110729 0xe618b88130c89 0x2b4022c04d0b19) (w 0xcfc3d28342808f 0x13e02680e08097 0xac1f7802909c9 0x131c3a54029800e)) (q (w 0xd7401483b101a6 0xa616585d7000e 0x9c456846b03bd 0xcd4013c1c3038e) (w 0x34c1418801001a 0x3c4050889b050a 0x14242e185e901d6 0x185c311861d0b3a))) (q (q (w 0x157415a80010052 0xea2006c04b00e2 0x34c014c40306ce 0x177c07589050826) (w 0x41f387f50a62 0x17d4223402b8096 0x117439581590bca 0x13840cf846908b2)) (q (w 0x2444266841d04ce 0x1ecc292405382aa 0xfbc27184a310ca 0x200402981df0fbe) (w 0x2840e187590676 0x169c038855d01e2 0x15606980070a46 0x1cac2f2833b088d)))) (q (q (q (w 0x116400f8267033e 0x1334270846908b6 0xfbc44640579222 0x226c02b80598fbe) (w 0x14bc29885f10f42 0x34c14186e500aa 0x1b2415a8287050a 0x1c29185a7009e)) (q (w 0x131402b40558446 0x67c39585e5035a 0x1384234801f04ce 0x1b9402c8911099a) (w 0x17c43d0860f1136 0x3ac29785310b92 0x13c364822300aa 0x1c1ae85230b4e))) (q (q (w 0x179200fc2cb0bae 0x714234872b088a 0x107413384e102ce 0x55448884cd00a6) (w 0xa0c400833b00b2 0x2843728287050a 0x183c44d80eb01e2 0x17242f887a10a66)) (q (w 0xcd42c985950b2e 0x169c003835d003e 0x16d4015800d0a46 0x12c16585d70a32) (w 0x11c000804f0d92 0x233c2f2401f809a 0x1f7a029c155088a 0x12a420e80330706)))))) (q (q (q (q (q (w 0x9c13380530946 0x200419d86e502aa 0xa140698283038e 0x3c4050889b050e) (w 0x170c2f4833501d6 0x18742f8859d0a12 0x3400f86170c46 0x15742da85a70056)) (q (w 0x1c428c85230bae 0x12c02682b50596 0x11c000804f0d92 0xfa006c0010cda) (w 0x18f431b800f0186 0x12c0068039062e 0x1b24023804d056a 0x214a006c001009e))) (q (q (w 0x1a5a00fc7f50bbe 0x6e2d2801b001e 0x1b9400d818b117d 0x7c0228001009a) (w 0x11c0068301024e 0x1fd40028710801b 0xcd42ca8045015a 0xbdc006820b05fe)) (q (w 0x13c3644005809a 0x1600080050562 0x3600c84a50629 0x22c010838b00c1) (w 0x14242a480f10212 0x4427288650b8e 0x3401e83f1016e 0x841c380608033)))) (q (q (q (w 0x3c408483c50116 0x187428485490b86 0xfc405b80190c46 0x42006c00d007a) (w 0x16543d087ab10ca 0xfc405b800d066a 0x132435086e4801b 0x1eac083801101e6)) (q (w 0x1200cc3f10a86 0x400c400d801a 0x82c19a4019816e 0x1400c8595001a) (w 0x21f400a400d85ee 0x41c2a280158b86 0x4426486a101e6 0x1872008c3f1016e))) (q (q (w 0xac40318011002a 0x1405b83f1001a 0xbc4409400585ee 0x4638b800d8d5e) (w 0x56115890b0729 0x400cc3e70f1d 0x12740ab828e8037 0x176c2dd80288043)) (q (w 0x228442984130a46 0x188c31085090bc6 0x5423984e4804f 0x9c3c74015800e) (w 0x3bc05d848e804f 0x170c01380d310fa 0x54311861d0a12 0x8ac00083010036))))) (q (q (q (q (w 0x6e00282290416 0x178c450801310a5 0x4e31186210a12 0x22ec01a851100a1) (w 0x2ec28487a101de 0x241400f85e70bbe 0x139400a8123024e 0x643c78013000e)) (q (w 0x82c11582b50002 0x4e00d80050452 0x147a00ac0010f1d 0x8e423984710176) (w 0xf9c0fe87f51176 0x242c00387a1002a 0x4c19a85950f56 0x3141b64013800a))) (q (q (w 0x1abc08180c303a2 0x44364866f0e2e 0x2a008c4d909b6 0x1692005c2b50086) (w 0x57c11f83750062 0xb1c2c68295014a 0xa4c008800b0592 0x10c364400b84aa)) (q (w 0x100c44f85888023 0x12a41d985c30a96 0x187430f84a5067a 0xfc405b84e501a2) (w 0x242a080348033 0xcc443385ef1136 0x188c30e85490b86 0x2400389068013)))) (q (q (q (w 0x400c847308da 0x1740284009816e 0xd42a485110212 0x21f41fa80d10b8e) (w 0x23400f80090762 0x177c209853101d2 0x261f880b70fea 0x83c00480430d75)) (q (w 0xec0468317042a 0x104c14b80cb01d2 0x7c29885df024e 0x2dc1f880150fea) (w 0xa9c15880230016 0x400281e90026 0x1612a82b505ee 0x14000814b0f1d))) (q (q (w 0x2606282aa800b 0x1b94357800f03ee 0x1416782e705ca 0x1dc2002c2550002) (w 0xa42002c0050002 0x1241b2400b8562 0x2c364885103a6 0xd2446e80370dca)) (q (w 0xb6c1df80ad0d5e 0xe9c3c383b10e42 0x16742e185e30826 0x138c311861d0c42) (w 0xb5c3c7814b07ce 0xa54337867b09a2 0xbe4000871704a6 0x1600282f70cf6))))))) (q (q (q (q (q (w 0x154c38d80210a99 0x1bfc00e878e8017 0x43cc8001000a 0x461588010800b) (w 0x175c48280cf0805 0x1e9c01285e3051a 0x133c2c985950b36 0x1ebc19784a70936)) (q (w 0x14000814b07ce 0xcbc25387a88027 0x56002814b0f5e 0x4c1cc839d002d) (w 0x113a009c015000a 0x4c3cc4015816e 0x4e00087170f1e 0x2b405b800d0e4d))) (q (q (w 0x1ebc3fa86ff09a2 0xcbc3cc8595003a 0x1e3c0a58013000a 0x1600080110002) (w 0x3f43ec812d0599 0x12cc01680aa801b 0x3f44098263001a 0x242e780c30656)) (q (w 0x1e6417286e5001e 0x9543378005059e 0xb9c3cc40098002 0x400486af000a) (w 0x1c9c16b87988013 0x2600080050012 0x14004835f0dfd 0x43be868f0002)))) (q (q (q (w 0x1e843d5888c8003 0x2600a8732800b 0x21c1c084cd09e9 0x1874084800709c6) (w 0x242e385c30a92 0x1ca400285df0826 0x5041f880b70e5a 0x1cd4048873c800b)) (q (w 0x1e39d87310e66 0x26375802f0e79 0x3602188db0d71 0x1e8443380bb0015) (w 0x17442e5851b0b0a 0x183c18983110292 0xec400180d30a06 0xf9c26084cb07f2))) (q (q (w 0x1ca4001c7310e66 0xa04006864b0e5a 0x56c020400b8cfa 0x204c11880c50bf6) (w 0x1a6c00587030b4a 0x2400382cf05da 0x1cf439d87350da2 0x1ccc0d28466800f)) (q (w 0x31c05187d105ee 0x1a6c0ce83ed0282 0x132c3a385a51026 0x1baa005c2cf0cfa) (w 0x22005c00b005e 0x1cc2004c0070e8e 0x2c004869b000a 0x1cec39a873d000e))))) (w 0x3400140058cfa 0x1cf433e80050e06 0x1cb4325873b0e6a 0x10e52))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h64 h92 h100 h120 h122 h123 h124
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u124 (R u120 (R u100 Z2690 100) 120) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u107 := (R u124 (R u108 (R u100 Z2257 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2263 100) 108) 124)
  have u76 := (R u124 (R u108 (R u100 Z2269 100) 108) 124)
  have good : Claims4 f s1712436 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1124,Z2401,Z3821⟩,⟨(R u71 (R Z333 u69 69) 71),Z1341,(R u120 Z2795 120),(R Z3947 u76 76)⟩,⟨Z644,Z1559,Z3328,Z4034⟩,⟨Z884,(R u37 Z1909 37),Z3577,(R Z4141 u107 107)⟩⟩,⟨⟨(R u1 Z36 1),(R u71 Z1175 71),(R u121 Z2519 121),Z3878⟩,⟨(R u1 Z402 1),Z1396,(R u57 Z2922 57),Z3970⟩,⟨(R u7 Z719 7),Z1608,Z3388,(R Z4057 u107 107)⟩,⟨Z909,(R u101 (R u71 Z1988 71) 101),Z3632,Z909⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1229 u96 96),Z2594,Z3903⟩,⟨Z459,Z1487,(R u57 Z3012 57),(R Z3990 u106 106)⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),Z3449,Z4083⟩,⟨Z976,(R (R Z2140 u44 44) u58 58),Z3708,Z976⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1279 121),(R u37 Z2716 37),(R Z3925 u112 112)⟩,⟨Z549,Z1513,(R (R Z3180 u58 58) u64 64),Z4011⟩,⟨(R u65 Z851 65),(R u108 (R u100 Z1853 100) 108),Z3534,(R Z4116 u107 107)⟩,⟨Z1051,Z2332,Z3760,Z1051⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1135 7),Z2437,Z3833⟩,⟨(R u7 Z339 7),Z1362,Z2817,(R (R Z3953 u76 76) u112 112)⟩,⟨Z678,Z1564,Z3339,Z4039⟩,⟨Z894,(R u37 Z1913 37),Z3589,(R Z4147 u112 112)⟩⟩,⟨⟨(R u65 Z64 65),Z1193,(R u121 Z2532 121),Z3882⟩,⟨(R u65 Z430 65),Z1402,(R u57 Z2926 57),Z3974⟩,⟨(R u71 Z733 71),Z1618,Z3425,(R Z4065 u96 96)⟩,⟨Z919,(R (R Z2034 u36 36) u56 56),Z3661,Z919⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1245 57),Z2632,Z3908⟩,⟨(R (R Z490 u76 76) u106 106),Z1496,Z3105,(R Z3998 u127 127)⟩,⟨Z776,Z1712,Z3458,(R Z4087 u107 107)⟩,⟨Z991,(R Z2193 u44 44),Z3716,Z991⟩⟩,⟨⟨Z290,Z1293,Z2753,(R Z3935 u126 126)⟩,⟨(R Z568 u44 44),Z1518,(R Z3232 u64 64),Z4018⟩,⟨Z865,(R u37 (R Z1888 u5 5) 37),Z3548,Z4121⟩,⟨Z1076,Z2342,Z3778,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1145 7),(R (R Z2460 u44 44) u64 64),Z3861⟩,⟨(R u7 Z343 7),Z1366,(R u120 Z2833 120),Z3960⟩,⟨Z699,Z1571,Z3359,(R Z4043 u112 112)⟩,⟨Z901,(R u101 Z1939 101),Z3613,(R Z4156 u126 126)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1207 u56 56),Z2554,Z3886⟩,⟨Z444,Z1411,(R u121 Z2939 121),Z3980⟩,⟨(R u71 Z748 71),(R Z1630 u64 64),Z3433,(R (R Z4070 u96 96) u106 106)⟩,⟨Z948,(R u57 Z2067 57),Z3668,Z948⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1253 57),(R (R Z2645 u116 116) u123 123),Z3913⟩,⟨Z500,Z1501,(R u57 Z3112 57),(R Z4002 u96 96)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R u100 Z1750 100),Z3486,Z4092⟩,⟨Z997,(R u37 Z2287 37),Z3724,Z997⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1312 u58 58),Z2771,(R Z3939 u76 76)⟩,⟨(R Z572 u44 44),Z1532,(R Z3236 u64 64),Z4023⟩,⟨Z873,(R u101 Z1896 101),Z3564,(R Z4130 u127 127)⟩,⟨Z1101,Z2348,Z3784,Z1101⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1163 71),(R u57 Z2497 57),Z3874⟩,⟨(R u71 Z368 71),(R (R Z1391 u92 92) u123 123),(R u120 (R Z2908 u116 116) 120),Z3964⟩,⟨Z705,Z1590,Z3382,(R Z4050 u96 96)⟩,⟨Z905,(R u37 (R u7 Z1962 7) 37),Z3617,(R (R Z4167 u126 126) u127 127)⟩⟩,⟨⟨Z88,Z1220,(R Z2566 u58 58),Z3898⟩,⟨Z454,Z1470,(R u121 Z2943 121),(R Z3984 u96 96)⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),Z3439,(R Z4074 u96 96)⟩,⟨Z969,(R u121 Z2109 121),Z3691,Z969⟩⟩,⟨⟨(R Z188 u76 76),(R u121 Z1271 121),(R u37 Z2703 37),(R Z3921 u106 106)⟩,⟨(R (R Z541 u76 76) u107 107),Z1507,(R u121 Z3149 121),Z4007⟩,⟨Z833,Z1765,Z3512,(R Z4101 u127 127)⟩,⟨(R (R Z1022 u92 92) u116 116),(R u101 Z2311 101),Z3756,(R (R Z1022 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1337 u92 92) u122 122),(R u120 Z2783 120),(R Z3943 u76 76)⟩,⟨(R Z625 u5 5),Z1554,Z3321,(R Z4027 u112 112)⟩,⟨Z878,Z1905,Z3570,(R Z4134 u106 106)⟩,⟨Z1108,Z2388,Z3801,Z1108⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1126,Z2404,Z3823⟩,⟨Z334,Z1353,Z2798,(R Z3950 u76 76)⟩,⟨(R Z647 u69 69),Z1560,Z3333,(R Z4035 u96 96)⟩,⟨Z887,(R u37 Z1910 37),Z3578,(R Z4142 u107 107)⟩⟩,⟨⟨(R u1 Z39 1),Z1182,(R u121 Z2523 121),Z3879⟩,⟨(R u65 Z415 65),Z1397,(R u57 Z2923 57),(R Z3971 u106 106)⟩,⟨(R u7 Z722 7),Z1611,Z3390,(R Z4058 u112 112)⟩,⟨Z910,(R u101 (R u71 Z1997 71) 101),Z3641,Z910⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1239 57),Z2616,Z3904⟩,⟨Z472,Z1488,(R u57 Z3013 57),(R Z3991 u107 107)⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),Z3452,Z4084⟩,⟨Z982,(R (R Z2141 u44 44) u58 58),Z3710,Z982⟩⟩,⟨⟨(R Z272 u5 5),(R u121 Z1280 121),Z2722,(R Z3926 u112 112)⟩,⟨Z552,Z1514,(R (R Z3181 u58 58) u64 64),(R Z4015 u126 126)⟩,⟨(R u65 Z856 65),(R u108 (R u100 Z1862 100) 108),Z3545,(R Z4117 u107 107)⟩,⟨Z1054,Z2335,Z3762,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u7 Z1137 7),Z2439,Z3835⟩,⟨(R u7 Z340 7),Z1363,Z2821,(R Z3954 u76 76)⟩,⟨Z682,Z1565,Z3351,Z4040⟩,⟨Z895,(R u37 Z1915 37),Z3591,(R Z4148 u112 112)⟩⟩,⟨⟨(R u65 Z65 65),Z1196,Z2541,Z3883⟩,⟨Z436,Z1405,(R u57 Z2927 57),Z3975⟩,⟨(R u71 Z736 71),Z1623,Z3427,(R Z4066 u96 96)⟩,⟨Z922,(R u120 (R u100 Z2049 100) 120),Z3663,Z922⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R (R Z2641 u116 116) u123 123),(R Z3909 u96 96)⟩,⟨Z493,Z1497,(R u57 Z3106 57),Z3999⟩,⟨Z777,Z1729,Z3477,(R Z4088 u107 107)⟩,⟨Z992,Z2276,Z3718,Z992⟩⟩,⟨⟨Z293,Z1305,Z2758,(R Z3936 u126 126)⟩,⟨(R Z569 u44 44),Z1519,(R Z3233 u64 64),(R Z4019 u96 96)⟩,⟨Z866,(R u101 Z1889 101),Z3550,Z4123⟩,⟨Z1080,Z2343,Z3780,Z1080⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1148 7),(R (R Z2461 u44 44) u64 64),Z3866⟩,⟨(R u7 Z344 7),(R Z1388 u92 92),(R Z2858 u127 127),Z3961⟩,⟨Z701,Z1572,Z3372,Z4044⟩,⟨Z902,(R u101 Z1940 101),Z3614,(R Z4157 u127 127)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1208 u56 56),Z2560,(R Z3895 u76 76)⟩,⟨Z446,(R Z1416 u60 60),(R u121 Z2940 121),Z3981⟩,⟨(R u71 Z751 71),(R Z1631 u64 64),Z3434,(R (R Z4071 u96 96) u107 107)⟩,⟨Z952,(R u57 Z2070 57),Z3670,Z952⟩⟩,⟨⟨Z179,(R u121 Z1265 121),Z2651,Z3918⟩,⟨Z503,Z1502,(R u57 Z3116 57),Z4003⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R u100 Z1754 100),Z3488,Z4094⟩,⟨Z999,(R u37 Z2291 37),Z3733,Z999⟩⟩,⟨⟨(R u71 Z320 71),(R Z1313 u58 58),Z2773,(R Z3940 u76 76)⟩,⟨Z599,Z1534,Z3317,Z4024⟩,⟨Z875,(R u101 Z1898 101),Z3566,(R Z4131 u127 127)⟩,⟨Z1102,(R (R (R Z2376 u106 106) u112 112) u126 126),Z3789,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1167 71),(R u57 Z2503 57),Z3875⟩,⟨Z386,(R (R Z1392 u92 92) u123 123),(R u57 Z2919 57),(R Z3965 u96 96)⟩,⟨(R u7 Z713 7),Z1591,Z3384,Z4052⟩,⟨Z906,(R u37 (R u7 Z1971 7) 37),Z3618,Z906⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z1221 120),(R (R Z2588 u116 116) u122 122),Z3900⟩,⟨Z455,Z1471,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3985⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),Z3443,(R (R Z4077 u96 96) u126 126)⟩,⟨Z970,(R (R Z2112 u106 106) u107 107),Z3696,Z970⟩⟩,⟨⟨Z247,(R u121 Z1274 121),(R u37 Z2706 37),(R Z3922 u106 106)⟩,⟨(R (R Z544 u76 76) u107 107),Z1510,(R u121 Z3150 121),(R Z4008 u106 106)⟩,⟨(R u65 Z840 65),(R Z1787 u36 36),Z3519,(R Z4102 u127 127)⟩,⟨Z1028,Z2325,Z3757,Z1028⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1338 u92 92) u122 122),Z2786,(R Z3944 u76 76)⟩,⟨Z628,Z1556,Z3322,Z4028⟩,⟨Z879,(R u37 Z1906 37),Z3572,(R (R Z4138 u106 106) u126 126)⟩,⟨Z1109,Z2389,Z3806,Z1109⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1127,Z2406,Z3824⟩,⟨(R u7 Z337 7),Z1358,(R Z2804 u126 126),(R (R Z3951 u76 76) u106 106)⟩,⟨Z652,Z1562,Z3335,Z4036⟩,⟨Z891,(R u37 Z1911 37),Z3579,(R (R Z4145 u107 107) u126 126)⟩⟩,⟨⟨(R u1 Z45 1),Z1184,(R u121 Z2525 121),Z3880⟩,⟨(R u65 Z418 65),Z1399,(R u57 Z2924 57),(R Z3972 u107 107)⟩,⟨(R u7 Z723 7),Z1612,Z3395,(R Z4063 u126 126)⟩,⟨Z914,(R u101 (R u71 Z2000 71) 101),Z3645,Z914⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1242 57),Z2618,Z3905⟩,⟨Z483,Z1494,(R u57 Z3014 57),(R Z3992 u112 112)⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),Z3454,(R Z4085 u106 106)⟩,⟨Z986,(R (R Z2143 u44 44) u58 58),Z3713,Z986⟩⟩,⟨⟨Z285,Z1288,(R u101 Z2745 101),Z3928⟩,⟨Z558,Z1515,(R (R Z3184 u58 58) u64 64),(R Z4016 u127 127)⟩,⟨Z859,(R (R u100 Z1867 100) u116 116),Z3546,(R Z4118 u112 112)⟩,⟨Z1058,Z2340,Z3763,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u7 Z1139 7),(R (R Z2456 u44 44) u64 64),Z3837⟩,⟨(R u7 Z341 7),Z1364,Z2824,(R (R Z3958 u76 76) u126 126)⟩,⟨Z690,Z1566,Z3352,(R Z4041 u106 106)⟩,⟨Z897,(R u101 Z1936 101),Z3606,(R (R Z4151 u112 112) u126 126)⟩⟩,⟨⟨(R u65 Z66 65),Z1199,Z2551,Z3884⟩,⟨Z440,Z1406,(R u57 Z2928 57),(R Z3978 u126 126)⟩,⟨(R u71 Z739 71),(R Z1628 u64 64),Z3430,(R Z4068 u96 96)⟩,⟨Z926,(R u120 Z2053 120),Z3665,Z926⟩⟩,⟨⟨Z155,(R u57 Z1250 57),(R (R Z2642 u116 116) u123 123),(R Z3910 u96 96)⟩,⟨Z496,Z1498,(R u57 Z3110 57),Z4000⟩,⟨Z778,Z1732,Z3483,(R Z4089 u112 112)⟩,⟨Z995,(R u37 Z2278 37),Z3719,Z995⟩⟩,⟨⟨(R u7 Z304 7),(R Z1310 u58 58),Z2762,(R Z3937 u127 127)⟩,⟨(R Z570 u44 44),Z1520,(R Z3234 u64 64),Z4020⟩,⟨Z868,(R u101 Z1890 101),Z3551,(R Z4128 u126 126)⟩,⟨Z1088,Z2345,Z3782,Z1088⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1149 7),(R u57 Z2490 57),Z3868⟩,⟨Z360,(R (R Z1389 u92 92) u123 123),(R u128 (R u120 Z2894 120) 128),Z3962⟩,⟨Z703,Z1574,Z3373,(R Z4048 u126 126)⟩,⟨Z903,Z1957,Z3615,(R Z4160 u126 126)⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1212 120),(R Z2563 u58 58),(R Z3896 u76 76)⟩,⟨Z452,Z1447,(R u121 Z2941 121),Z3982⟩,⟨Z758,(R Z1632 u64 64),Z3436,(R (R Z4072 u96 96) u112 112)⟩,⟨Z964,(R u57 Z2074 57),Z3689,Z964⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1268 121),(R (R (R Z2668 u36 36) u56 56) u60 60),Z3919⟩,⟨Z519,Z1503,(R u57 Z3117 57),Z4004⟩,⟨Z811,Z1757,Z3508,(R Z4099 u126 126)⟩,⟨(R (R Z1018 u92 92) u116 116),(R u37 Z2294 37),Z3752,(R (R Z1018 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1314 u58 58),(R Z2776 u56 56),(R Z3941 u76 76)⟩,⟨(R Z620 u5 5),Z1543,Z3318,(R Z4025 u106 106)⟩,⟨Z876,(R u101 Z1899 101),Z3568,(R (R Z4132 u106 106) u107 107)⟩,⟨Z1103,Z2383,Z3792,Z1103⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1169 71),(R u57 Z2506 57),Z3876⟩,⟨Z387,(R Z1393 u123 123),(R u57 Z2920 57),Z3966⟩,⟨(R u7 Z714 7),(R (R Z1603 u96 96) u127 127),Z3385,Z4055⟩,⟨Z907,(R u37 (R u7 Z1973 7) 37),Z3619,Z907⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z1224 120),(R (R Z2589 u116 116) u122 122),Z3901⟩,⟨Z456,Z1473,(R u57 Z3010 57),Z3986⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),Z3445,(R (R Z4078 u96 96) u127 127)⟩,⟨Z971,Z2126,Z3701,Z971⟩⟩,⟨⟨Z264,(R u121 Z1276 121),(R u37 Z2710 37),(R Z3923 u107 107)⟩,⟨Z547,Z1511,(R (R Z3155 u126 126) u127 127),(R Z4009 u107 107)⟩,⟨(R u65 Z847 65),(R Z1788 u36 36),Z3524,(R Z4114 u106 106)⟩,⟨(R Z1046 u5 5),Z2329,Z3758,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1339 u122 122),(R u120 Z2791 120),(R (R Z3945 u76 76) u96 96)⟩,⟨Z631,Z1557,Z3324,(R Z4032 u126 126)⟩,⟨Z881,(R u37 Z1907 37),Z3574,(R (R Z4139 u106 106) u127 127)⟩,⟨Z1121,Z2392,Z3816,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1128,Z2408,Z3830⟩,⟨(R u7 Z338 7),Z1360,Z2806,(R (R Z3952 u76 76) u107 107)⟩,⟨Z675,Z1563,Z3337,Z4037⟩,⟨Z892,(R u37 Z1912 37),Z3585,(R (R Z4146 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z63 65),Z1187,(R u121 Z2529 121),Z3881⟩,⟨(R u65 Z422 65),Z1400,(R u57 Z2925 57),(R Z3973 u112 112)⟩,⟨(R u7 Z725 7),Z1617,Z3424,(R Z4064 u127 127)⟩,⟨Z917,Z2011,Z3651,Z917⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1244 57),Z2620,Z3906⟩,⟨(R (R Z488 u76 76) u106 106),Z1495,(R u57 Z3015 57),(R Z3997 u126 126)⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),Z3456,(R Z4086 u106 106)⟩,⟨Z989,(R Z2191 u44 44),Z3715,Z989⟩⟩,⟨⟨Z287,Z1289,Z2748,Z3930⟩,⟨Z567,Z1516,Z3230,Z4017⟩,⟨Z864,(R u37 Z1875 37),Z3547,(R Z4119 u112 112)⟩,⟨(R Z1072 u69 69),Z2341,Z3764,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1143 7),(R (R Z2458 u44 44) u64 64),Z3854⟩,⟨(R u7 Z342 7),Z1365,(R Z2829 u56 56),(R (R Z3959 u76 76) u127 127)⟩,⟨Z696,Z1569,Z3353,(R Z4042 u107 107)⟩,⟨Z899,(R u101 Z1937 101),Z3610,(R (R Z4152 u112 112) u127 127)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1205 u56 56),Z2553,Z3885⟩,⟨Z443,Z1408,(R (R u57 Z2929 57) u58 58),(R Z3979 u127 127)⟩,⟨(R u71 Z745 71),(R Z1629 u64 64),Z3432,(R Z4069 u96 96)⟩,⟨Z945,(R u120 (R u100 Z2056 100) 120),Z3666,Z945⟩⟩,⟨⟨Z158,(R u57 Z1251 57),(R (R Z2644 u116 116) u123 123),Z3912⟩,⟨Z499,Z1500,(R u57 Z3111 57),Z4001⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z1735 u36 36),Z3485,(R Z4090 u112 112)⟩,⟨Z996,(R u37 Z2285 37),Z3722,Z996⟩⟩,⟨⟨(R u7 Z314 7),(R Z1311 u58 58),Z2770,(R Z3938 u127 127)⟩,⟨(R Z571 u44 44),Z1531,(R Z3235 u64 64),Z4021⟩,⟨Z869,(R u101 Z1895 101),Z3563,(R Z4129 u126 126)⟩,⟨Z1098,Z2346,Z3783,Z1098⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1158 71),(R u57 Z2493 57),Z3873⟩,⟨(R u71 Z362 71),(R (R Z1390 u92 92) u123 123),(R u128 (R u120 Z2900 120) 128),Z3963⟩,⟨Z704,Z1579,Z3375,(R Z4049 u127 127)⟩,⟨Z904,Z1958,Z3616,(R Z4161 u127 127)⟩⟩,⟨⟨Z87,(R u120 Z1215 120),(R Z2565 u58 58),Z3897⟩,⟨Z453,Z1469,(R u121 Z2942 121),Z3983⟩,⟨Z761,Z1659,Z3437,(R Z4073 u96 96)⟩,⟨Z966,Z2086,Z3690,Z966⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1270 121),(R (R (R Z2672 u36 36) u56 56) u60 60),Z3920⟩,⟨Z531,Z1504,(R u57 Z3118 57),Z4006⟩,⟨(R u1 Z827 1),(R Z1763 u106 106),Z3510,(R Z4100 u126 126)⟩,⟨(R (R Z1021 u92 92) u116 116),Z2299,Z3754,(R (R Z1021 u92 92) u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1336 u92 92) u122 122),(R u120 Z2780 120),(R Z3942 u76 76)⟩,⟨(R Z621 u5 5),Z1553,Z3319,(R Z4026 u107 107)⟩,⟨Z877,(R u101 (R Z1904 u69 69) 101),Z3569,(R (R Z4133 u106 106) u112 112)⟩,⟨Z1107,Z2385,Z3795,Z1107⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1172 71),(R u121 Z2516 121),Z3877⟩,⟨(R u1 Z398 1),Z1395,(R u57 Z2921 57),Z3967⟩,⟨(R u7 Z716 7),(R (R Z1604 u96 96) u127 127),Z3386,(R Z4056 u106 106)⟩,⟨Z908,(R u37 (R u7 Z1974 7) 37),Z3620,Z908⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z1227 120),(R (R Z2593 u116 116) u122 122),Z3902⟩,⟨Z457,Z1475,(R u57 Z3011 57),Z3989⟩,⟨Z770,(R u37 (R u1 Z1678 1) 37),Z3446,Z4082⟩,⟨Z974,(R (R Z2138 u44 44) u58 58),Z3707,Z974⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1277 121),(R u37 Z2712 37),(R Z3924 u107 107)⟩,⟨Z548,Z1512,(R (R Z3179 u58 58) u64 64),(R Z4010 u112 112)⟩,⟨(R u65 Z849 65),(R Z1817 u107 107),Z3531,(R Z4115 u106 106)⟩,⟨(R Z1047 u5 5),Z2330,Z3759,(R Z1047 u5 5)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1340 u92 92) u122 122),(R u120 Z2792 120),(R Z3946 u76 76)⟩,⟨Z635,Z1558,Z3327,(R Z4033 u127 127)⟩,⟨Z882,(R u37 Z1908 37),Z3575,(R (R Z4140 u107 107) u112 112)⟩,⟨Z1123,Z2394,Z3820,Z1123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
