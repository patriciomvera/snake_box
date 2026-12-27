import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2296177 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17046683655) (lf 155653) (lf 155653)) (lf 55528357404707) (lf 35738356228129) (lf 62129856897071)) (node (node (lf 1433745) (lf 116560312827956) (lf 1433745) (lf 1433745)) (lf 6936768500368374268044) (lf 15906513101) (lf 1139548160517701820)) (node (node (lf 7822230220957683957892) (lf 917571) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782356) (lf 6510256153) (lf 3326251)) (node (lf 8117414157133615939724) (lf 33538661785629) (lf 53332690051153) (lf 3359083))) (node (node (node (lf 1409392645) (lf 10201366552) (lf 1409392645) (lf 1409392645)) (lf 56628540137507) (lf 811075) (lf 1007735)) (node (node (lf 14027071633) (lf 117659958689846) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 1958095) (lf 1843393)) (node (node (lf 118209782210711) (lf 14227767375) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407855654) (lf 14967070875) (lf 3359035)) (node (lf 10671579287) (lf 106115557073053) (lf 128658095751330) (lf 3187075))) (node (node (node (lf 581639) (lf 117658213859356) (lf 581639) (lf 581639)) (lf 1400875) (lf 954875284410613892) (lf 1728691)) (node (node (lf 1220629) (lf 12483067962) (lf 1220629) (lf 1220629)) (lf 11216124826914795126800) (lf 14430150867) (lf 3178765)) (node (node (lf 87971199090824) (lf 117661971955796) (lf 87971199090824) (lf 87971199090824)) (lf 35737953542169) (lf 139103053766869) (lf 3424585)) (node (lf 53330676293649) (lf 69823350956063) (lf 7449960491) (lf 10201653272))) (node (node (node (lf 9887797112474236461060) (lf 116559775957036) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1053937981860438178) (lf 1925325) (lf 17114833147)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 1761367) (lf 3424537)) (node (node (lf 1286173) (lf 138553498501216) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 53332690001951) (lf 3318163)) (node (lf 8265006124671624741008) (lf 105015911309487) (lf 68727060930637) (lf 1695751)))) (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (lf 55528357404677) (lf 11806208975238779568176) (lf 110621361574202983892762670)) (node (node (lf 1433759) (lf 12080431156) (lf 1433759) (lf 1433759)) (lf 8707709974640019669132) (lf 15906611405) (lf 14093884496544902398014)) (node (node (lf 47832447000599) (lf 17046683715) (lf 47832447000599) (lf 47832447000599)) (lf 103915996995749) (lf 1794139) (lf 3375413)) (node (lf 2214846491) (lf 106115557187765) (lf 15101321437) (lf 3408241))) (node (node (node (lf 10000343173) (lf 139648178307096) (lf 10000343173) (lf 10000343173)) (lf 11745419427) (lf 1859779) (lf 1007715)) (node (node (lf 1812111379) (lf 12214730806) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 62127843418129) (lf 3227907)) (node (node (lf 1253401) (lf 15033172047) (lf 1253401) (lf 1253401)) (lf 93696104730988573316399126) (lf 68725987057755) (lf 3277119)) (node (lf 14966579351) (lf 139100905906333) (lf 1603336999258325028) (lf 3416479))) (node (node (node (lf 1630343) (lf 10469900316) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 113263053914246) (lf 8523800631)) (node (node (lf 46732801122323) (lf 139650460008506) (lf 46732801122323) (lf 46732801122323)) (lf 12953460909) (lf 14430134419) (lf 3211535)) (node (node (lf 50029725442067) (lf 14227996756) (lf 50029725442067) (lf 50029725442067)) (lf 94905178124558541550665754) (lf 123709890863261) (lf 3260747)) (node (lf 123705863954589) (lf 69823216672799) (lf 16040943787) (lf 11543830572))) (node (node (node (lf 112711552868493) (lf 11543560236) (lf 112711552868493) (lf 112711552868493)) (lf 33538393350181) (lf 1925315) (lf 17114816699)) (node (node (lf 99516339658901) (lf 1695811) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 122060220809414) (lf 3326235)) (node (node (lf 85837127663781805736230924) (lf 16912449636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311931) (lf 105784551419033653416149022) (lf 3514795)) (node (lf 2886000675) (lf 140200551866527) (lf 68726792429613) (lf 14362001415)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 11611185315) (lf 11806208974138999439392) (lf 139654017433774)) (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 1695823) (lf 17114816703)) (node (node (lf 84023517546408279781031942) (lf 14227767368) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 99517749035156) (lf 6376087579) (lf 3522869)) (node (lf 2080595991) (lf 103916399665309) (lf 1013431976714698912) (lf 3539313))) (node (node (node (lf 13221601413) (lf 102265050841116) (lf 13221601413) (lf 13221601413)) (lf 11208532105) (lf 55530236715013) (lf 811059)) (node (node (lf 5570256915) (lf 12482797626) (lf 5570256915) (lf 5570256915)) (lf 35737416622125) (lf 123709085556881) (lf 3326211)) (node (node (lf 88520954929301) (lf 835663) (lf 88520954929301) (lf 88520954929301)) (lf 855784546461073558) (lf 68725987057741) (lf 3440961)) (node (lf 35736342749213) (lf 35738356244535) (lf 13208400242012121219142) (lf 3539325))) (node (node (node (lf 9731907717) (lf 100067101294636) (lf 9731907717) (lf 9731907717)) (lf 96218878664867) (lf 647245) (lf 2056315)) (node (node (lf 29139004465157) (lf 12885549120) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 6241820693) (lf 3326223)) (node (node (lf 102815008792731) (lf 14362116182) (lf 102815008792731) (lf 102815008792731)) (lf 102816351084699) (lf 139103053652125) (lf 3539285)) (node (lf 106113677893785) (lf 106115691405487) (lf 62129722712165) (lf 12214919222))) (node (node (node (lf 918828891648401540) (lf 100067638165556) (lf 918828891648401540) (lf 918828891648401540)) (lf 90673421238059478307651596) (lf 5436448837) (lf 2072701)) (node (node (lf 117110136316053) (lf 14362001475) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 999917328870719638) (lf 3227941)) (node (node (lf 121506572230805) (lf 17046683750) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860077) (lf 140202699612375) (lf 3424613)) (node (lf 15235063971) (lf 9371810785588751548590) (lf 138554371817676) (lf 819207)))) (node (node (node (node (lf 1597603) (lf 13892780056) (lf 1597603) (lf 1597603)) (lf 11611185285) (lf 869299194305052832) (lf 1657386792662171696)) (node (node (lf 9731940489) (lf 12214403126) (lf 9731940489) (lf 9731940489)) (lf 4228243495) (lf 909391) (lf 2089185)) (node (node (lf 100615985504407) (lf 835656) (lf 100615985504407) (lf 100615985504407)) (lf 34638441930803) (lf 14832853203) (lf 3522871)) (node (lf 6375858207) (lf 139100906021021) (lf 6778806307) (lf 3473779))) (node (node (node (lf 7231862348606289805445) (lf 10469572636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368201) (lf 117111747289221) (lf 2056403)) (node (node (lf 14161191059) (lf 13893058618) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 6107603027) (lf 3547567)) (node (node (lf 720660063086346376) (lf 16912449615) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465886920854) (lf 68725718556701) (lf 3178821)) (node (lf 35736342732817) (lf 35738356211759) (lf 7449976939) (lf 3441023))) (node (node (node (lf 1155085) (lf 13087637548) (lf 1155085) (lf 1155085)) (lf 129205167038635) (lf 12175328519692063703106) (lf 8389615675)) (node (node (lf 83418980732527781374738436) (lf 123158187999296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 120960574963860) (lf 3211543)) (node (node (lf 120409073868947) (lf 139652339056726) (lf 120409073868947) (lf 120409073868947)) (lf 9224227824150620029082) (lf 9298167940976408625308) (lf 3277149)) (node (lf 106113677861009) (lf 106115691372703) (lf 68726792478765) (lf 12886007872))) (node (node (node (lf 647215) (lf 13087703092) (lf 647215) (lf 647215)) (lf 97318390292621) (lf 6241755149) (lf 14020088513050138345532)) (node (node (lf 117110136283269) (lf 819267) (lf 117110136283269) (lf 117110136283269)) (lf 29140480991253) (lf 6510272585) (lf 3227943)) (node (lf 121508719763613) (lf 68723839311925) (lf 9371954918371161129118) (lf 3408231)) (node (lf 15235113123) (lf 1581121) (lf 1957999) (lf 917511))))) (node (node (node (node (node (lf 155655) (lf 17046757502) (lf 155655) (lf 155655)) (lf 55528894275619) (lf 35738356162593) (lf 69826572574767)) (node (node (lf 1695889) (lf 117659824472116) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 14832738501) (lf 2089087)) (node (node (lf 1237015) (lf 1597552) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 5704851481) (lf 3457325)) (node (lf 8117414155484147122316) (lf 68723570810925) (lf 6510338129) (lf 3285391))) (node (node (node (lf 4630618117) (lf 10201382936) (lf 4630618117) (lf 4630618117)) (lf 56628540203047) (lf 1614019) (lf 974947)) (node (node (lf 7674638256168252833928) (lf 123157516910646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226795) (lf 1712209) (lf 139654889996480)) (node (node (lf 6715326495144419672198) (lf 14228774996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93696104730989123407855638) (lf 14698569883) (lf 3391803)) (node (lf 12819095707) (lf 103915996946589) (lf 59930162274341) (lf 3219847))) (node (node (node (lf 1122439) (lf 123155772080156) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 1630279) (lf 137454121795762)) (node (node (lf 29138736029715) (lf 12483084346) (lf 29138736029715) (lf 29138736029715)) (lf 11879702701) (lf 14698586323) (lf 3195149)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 1405154423445291032) (lf 121510733455517) (lf 3162443)) (node (lf 87046200935750735069642768) (lf 69823216705591) (lf 109412288176133265261609002) (lf 10469212167))) (node (node (node (lf 9887797121270329483268) (lf 117659287601196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064422562) (lf 1794255) (lf 16980598971)) (node (node (lf 117108525670547) (lf 139650862661696) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 6376054855) (lf 3522841)) (node (node (lf 51129505521685) (lf 139653010145376) (lf 51129505521685) (lf 51129505521685)) (lf 35738222026805) (lf 69825498701855) (lf 3342687)) (node (lf 1335331) (lf 105015911309471) (lf 68727060930605) (lf 1695879)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 11806208975238779568160) (lf 140203773485231)) (node (node (lf 1695903) (lf 12080513076) (lf 1695903) (lf 1695903)) (lf 8707709976289488437388) (lf 14832738445) (lf 14093884496544365527102)) (node (node (lf 30238650327059) (lf 17047249022) (lf 30238650327059) (lf 30238650327059)) (lf 103915996881045) (lf 6376104027) (lf 3391797)) (node (lf 2214846487) (lf 106115557187757) (lf 123710025212065) (lf 3441009))) (node (node (node (lf 11074084997) (lf 94568469331996) (lf 11074084997) (lf 11074084997)) (lf 12282290339) (lf 1613893) (lf 1007699)) (node (node (lf 5570207763) (lf 138550679928886) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 62128917192777) (lf 3252619)) (node (node (lf 18143619768341) (lf 15034081376) (lf 18143619768341) (lf 18143619768341)) (lf 105015642841255) (lf 68725718605909) (lf 3350935)) (node (lf 14966841503) (lf 9298023808194401632412) (lf 13134568224772871192612) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 10994520702001000833058) (lf 4899528773) (lf 7986798679)) (node (node (lf 29139004497941) (lf 12885450816) (lf 29139004497941) (lf 29139004497941)) (lf 11879686289) (lf 1744981) (lf 3244303)) (node (node (lf 50031738724379) (lf 138552693194836) (lf 50031738724379) (lf 50031738724379)) (lf 94905178115550791936065562) (lf 139103053717709) (lf 3342667)) (node (lf 106113677910169) (lf 96111964126363120197550110) (lf 15772442795) (lf 12080021511))) (node (node (node (lf 95118293049477) (lf 11543642156) (lf 95118293049477) (lf 95118293049477)) (lf 26941055082509) (lf 1925339) (lf 16846250171)) (node (node (lf 117108525703317) (lf 1695939) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 122060220809366) (lf 3522845)) (node (node (lf 88521223397525) (lf 17046683748) (lf 88521223397525) (lf 88521223397525)) (lf 33539064504365) (lf 105785658223678075989245982) (lf 3539297)) (node (lf 3422904355) (lf 140200551833775) (lf 68726792233005) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 12148056227) (lf 12953575585) (lf 62129856716849)) (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (lf 3154468903) (lf 663631) (lf 17114587327)) (node (node (lf 87421443301523) (lf 14362001480) (lf 87421443301523) (lf 87421443301523)) (lf 846776247694688404) (lf 6107586587) (lf 3359031)) (node (lf 4228112411) (lf 139100906021045) (lf 1859683) (lf 3359091))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (lf 1368229) (lf 55531042086981) (lf 679987)) (node (node (lf 10134659219) (lf 13087752250) (lf 10134659219) (lf 10134659219)) (lf 62125695688749) (lf 123159329751244) (lf 3350935)) (node (node (lf 84122774184073) (lf 1695846) (lf 84122774184073) (lf 84122774184073)) (lf 104465887019174) (lf 68725987057693) (lf 3473729)) (node (lf 35736342749209) (lf 35738356244527) (lf 13208400242012121219110) (lf 3359103))) (node (node (node (lf 10268778629) (lf 102266124582956) (lf 10268778629) (lf 10268778629)) (lf 102816082665643) (lf 745549) (lf 8523849851)) (node (node (lf 46731190509573) (lf 13893107776) (lf 46731190509573) (lf 46731190509573)) (lf 3691421747) (lf 12544200348022960848916) (lf 3178773)) (node (node (lf 102814874558611) (lf 14362132566) (lf 102814874558611) (lf 102814874558611)) (lf 138001260044443) (lf 9298167940976811344076) (lf 3359063)) (node (lf 123705863938201) (lf 106115691405471) (lf 68727060930667) (lf 12482723847))) (node (node (node (lf 918828892453707908) (lf 102266661453876) (lf 918828892453707908) (lf 918828892453707908)) (lf 90673421238059478307602444) (lf 6241787981) (lf 1711436586065690716)) (node (node (lf 99516339626117) (lf 14362894422) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 6510272597) (lf 3309861)) (node (node (lf 121506572230797) (lf 16912449648) (lf 121506572230797) (lf 121506572230797)) (lf 68723570860061) (lf 140202699579551) (lf 3457381)) (node (lf 11476983971) (lf 9371810785588751548574) (lf 138554371817644) (lf 1106020)))) (node (node (node (node (lf 873787397950718084) (lf 116558433779736) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148056197) (lf 565315) (lf 13577312605488510795824)) (node (node (lf 10805715085) (lf 12214460470) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 1712335) (lf 2089153)) (node (node (lf 118208171548823) (lf 917576) (lf 118208171548823) (lf 118208171548823)) (lf 31339772796967) (lf 16846135515) (lf 3178809)) (node (lf 10805829787) (lf 106115557138605) (lf 7181492323) (lf 3539315))) (node (node (node (lf 73735) (lf 10469629980) (lf 73735) (lf 73735)) (lf 1351817) (lf 116561924366530) (lf 2056371)) (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 62125695672337) (lf 5704933395) (lf 3383707)) (node (node (lf 87971199107220) (lf 16913129596) (lf 87971199107220) (lf 87971199107220)) (lf 35737953558581) (lf 68725718491165) (lf 3227973)) (node (lf 53330676293661) (lf 35738356211743) (lf 7315742763) (lf 3473791))) (node (node (node (lf 24740957921293) (lf 11543314476) (lf 24740957921293) (lf 24740957921293)) (lf 102816082649251) (lf 1695949) (lf 8523833451)) (node (node (lf 86321931657363) (lf 12885721152) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 117112082825364) (lf 3227927)) (node (node (lf 981871590655615122) (lf 15033204832) (lf 981871590655615122) (lf 981871590655615122)) (lf 9224227824150619963546) (lf 1826911) (lf 3162463)) (node (lf 123705863905425) (lf 140200686117047) (lf 68727060930661) (lf 1597575))) (node (node (node (lf 9961593105864873607174) (lf 12080185396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915460059301) (lf 100344827939109294114897932) (lf 14020088513050138345532)) (node (node (lf 6641530511650192507012) (lf 1597540) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638464533) (lf 6510272537) (lf 3309863)) (node (lf 6936696433977169445004) (lf 35738221912093) (lf 9371950412022486253726) (lf 3424615)) (node (lf 8338730055520019054755) (lf 35738356260921) (lf 62129856929895) (lf 1106032))))) (node (node (node (node (node (lf 286739) (lf 85772107743256) (lf 286739) (lf 286739)) (lf 29140078338053) (lf 35738222010417) (lf 69826438324327)) (node (node (lf 1302663) (lf 123157382692916) (lf 1302663) (lf 1302663)) (lf 8707655931444491223180) (lf 15906480325) (lf 14093884496544902529118)) (node (node (lf 30238247673875) (lf 16912449603) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 6510157849) (lf 3522861)) (node (lf 8117414157133615890572) (lf 68723570810909) (lf 6510321745) (lf 3309935))) (node (node (node (lf 2483200005) (lf 10201464856) (lf 2483200005) (lf 2483200005)) (lf 10846928735012479320070) (lf 1630403) (lf 974931)) (node (node (lf 1204243) (lf 12214632502) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 62127843418185) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 14362001487) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93696104703966975552176150) (lf 9224371956933029675162) (lf 3440955)) (node (lf 14966579355) (lf 139100905971885) (lf 1603340847750594628) (lf 3375485))) (node (node (node (lf 1237127) (lf 10469802012) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 56630687899719) (lf 8523800679)) (node (node (lf 29139004465171) (lf 12483166266) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 14295916691) (lf 3244301)) (node (node (lf 32437673631771) (lf 14227898452) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 139103053766813) (lf 3195211)) (node (lf 88521357631641) (lf 69823216705583) (lf 15906726115) (lf 10470088732))) (node (node (node (lf 95117487743109) (lf 123156845821996) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 1925327) (lf 17114816747)) (node (node (lf 117110136283283) (lf 589891) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 52232641470487) (lf 3162395)) (node (node (lf 85837127663781805736280084) (lf 835684) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 69825364451415) (lf 3408225)) (node (lf 2617548835) (lf 140200551866551) (lf 62129722466349) (lf 14227767303)))) (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (lf 10773132750418740527108) (lf 11806208975238779502624) (lf 139654017663182)) (node (node (lf 1695919) (lf 138550545711156) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 15906480269) (lf 14093884494345342271550)) (node (node (lf 84022336846697872777953286) (lf 647240) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366241173668) (lf 6241869907) (lf 3424565)) (node (lf 4228128799) (lf 106115557187741) (lf 15101321377) (lf 3457393))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (lf 12282355879) (lf 55530505183301) (lf 1007667)) (node (node (lf 1812127763) (lf 139650191573046) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 62127843385361) (lf 3285391)) (node (node (lf 1677910037) (lf 819279) (lf 1677910037) (lf 1677910037)) (lf 100617327796375) (lf 68725718605853) (lf 3375425)) (node (lf 1318945) (lf 9298023808193998979228) (lf 1603340847750348836) (lf 3473789))) (node (node (node (lf 9739988966106397196292) (lf 139648446742556) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736874783114616866) (lf 4899512329) (lf 7986798647)) (node (node (lf 29138736029701) (lf 13087801408) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766673) (lf 51132995624981) (lf 3260687)) (node (node (lf 10404368998033204142098) (lf 139652204838996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 121510330736797) (lf 3490125)) (node (lf 123705863954585) (lf 96114251522628260181950494) (lf 9224444023324234498218) (lf 12080701492))) (node (node (node (lf 112711552966797) (lf 138550008840236) (lf 112711552966797) (lf 112711552966797)) (lf 59927477723173) (lf 1053962173398220994) (lf 16846119099)) (node (node (lf 99516071190661) (lf 14227767363) (lf 99516071190661) (lf 99516071190661)) (lf 12282388643) (lf 118211594469526) (lf 3178785)) (node (node (lf 88521223397517) (lf 917606) (lf 88521223397517) (lf 88521223397517)) (lf 33539064504349) (lf 123710025195735) (lf 3375461)) (node (lf 11208532131) (lf 140200551833759) (lf 139104127639725) (lf 15033171975)))) (node (node (node (node (lf 1335443) (lf 10201137176) (lf 1335443) (lf 1335443)) (lf 99517413499043) (lf 12953559201) (lf 62129722499121)) (node (node (lf 5436088337) (lf 12214362166) (lf 5436088337) (lf 5436088337)) (lf 4228243499) (lf 647239) (lf 1148555359906676926)) (node (node (lf 100615582834835) (lf 15033172040) (lf 100615582834835) (lf 100615582834835)) (lf 103366241058964) (lf 104576584825608357357961242) (lf 3408183)) (node (lf 6375596059) (lf 103916399599773) (lf 6913040483) (lf 3391859))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (lf 11879637129) (lf 55531042021381) (lf 13651140118577370775602)) (node (node (lf 10403094675) (lf 12482838586) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 1728595) (lf 3416479)) (node (node (lf 88520954929289) (lf 917583) (lf 88520954929289) (lf 88520954929289)) (lf 104465887019158) (lf 68725718556749) (lf 3522881)) (node (lf 53330676293663) (lf 35738356244511) (lf 13208400238163494748198) (lf 3383707))) (node (node (node (lf 10268844169) (lf 105564659515436) (lf 10268844169) (lf 10268844169)) (lf 129204361732267) (lf 745551) (lf 8389615723)) (node (node (lf 46732801187861) (lf 116561118134336) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 121510330785989) (lf 3227925)) (node (node (lf 120409073885339) (lf 14362214486) (lf 120409073885339) (lf 120409073885339)) (lf 7010609527555859234970) (lf 9298167940976811344028) (lf 3227993)) (node (lf 106113677893777) (lf 140200686117051) (lf 62129722712109) (lf 12483354682))) (node (node (node (lf 647185) (lf 105565196386356) (lf 647185) (lf 647185)) (lf 97318390292645) (lf 5167947789) (lf 1711436586065690684)) (node (node (lf 117108525670533) (lf 15033172035) (lf 117108525670533) (lf 117108525670533)) (lf 1482805) (lf 5839167561) (lf 3326245)) (node (node (lf 88521223348365) (lf 17046683760) (lf 88521223348365) (lf 88521223348365)) (lf 35738221977645) (lf 9371954918371161194702) (lf 3539301)) (node (lf 12013854883) (lf 9371810785588751483038) (lf 130307833036972) (lf 835591)))) (node (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 581699) (lf 1657386792661942320)) (node (node (lf 10805715081) (lf 13893025846) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 1695943) (lf 2072801)) (node (node (lf 118209782161559) (lf 16912449608) (lf 118209782161559) (lf 118209782161559)) (lf 34638441930791) (lf 14832853147) (lf 3211577)) (node (lf 10805829783) (lf 106115557138589) (lf 6913024035) (lf 3252619))) (node (node (node (lf 188423) (lf 13892812828) (lf 188423) (lf 188423)) (lf 1450121) (lf 112163408068740) (lf 1859795)) (node (node (lf 12013723795) (lf 117660227125306) (lf 12013723795) (lf 12013723795)) (lf 62126769446929) (lf 6107619411) (lf 3227913)) (node (node (lf 84122707067016) (lf 17046683727) (lf 84122707067016) (lf 84122707067016)) (lf 31339772813337) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 35736342700049) (lf 69823350956087) (lf 7449960547) (lf 3539327))) (node (node (node (lf 24740957888517) (lf 11543371820) (lf 24740957888517) (lf 24740957888517)) (lf 129205167055019) (lf 1679555) (lf 8523833435)) (node (node (lf 99516071190675) (lf 12885737536) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 990909030104334484) (lf 3277079)) (node (node (lf 981886983952629915) (lf 15033221216) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224218816401005428890) (lf 69825498701915) (lf 3211615)) (node (lf 123708011454617) (lf 140200686117039) (lf 62129722662989) (lf 589831))) (node (node (node (lf 1187975) (lf 12080242740) (lf 1187975) (lf 1187975)) (lf 130303739125925) (lf 14027432133) (lf 1711436585126035516)) (node (node (lf 7822122132367603810436) (lf 835651) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661720085) (lf 5839069209) (lf 3195179)) (node (lf 8117288054694580748428) (lf 68723839311917) (lf 1843297) (lf 3457383)) (node (lf 1351717) (lf 35738356260913) (lf 69826572574827) (lf 16912449543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94568200896536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 35737953509409) (lf 69826438291503)) (node (node (lf 1433735) (lf 12080414772) (lf 1433735) (lf 1433735)) (lf 8707709976289488486540) (lf 13758931085) (lf 14093884496544902529086)) (node (node (lf 30238650343447) (lf 16913031292) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608667668) (lf 1549291054145634328) (lf 3178801)) (node (lf 1302559) (lf 68723570745373) (lf 12986944728738600452128) (lf 3375473))) (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (lf 10847144907794593103878) (lf 1728707) (lf 974899)) (node (node (lf 1543675923) (lf 12214648886) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 62128917192781) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 14362992726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93696104730989123407757334) (lf 1810525) (lf 3522875)) (node (lf 12819095703) (lf 139100905971869) (lf 1603340847750594596) (lf 3391869))) (node (node (node (lf 1368199) (lf 10469818396) (lf 1368199) (lf 1368199)) (lf 58826892337187) (lf 98530627489893313900199942) (lf 8523800663)) (node (node (lf 46731190509587) (lf 138550948364346) (lf 46731190509587) (lf 46731190509587)) (lf 12953460911) (lf 14698602707) (lf 3162383)) (node (node (lf 32437539397651) (lf 14227914836) (lf 32437539397651) (lf 32437539397651)) (lf 94905178124558541550665770) (lf 123709890928797) (lf 3244363)) (node (lf 106113677910173) (lf 69823216705567) (lf 15906726059) (lf 11543085063))) (node (node (node (lf 95118293082253) (lf 11543543852) (lf 95118293082253) (lf 95118293082253)) (lf 26941055131685) (lf 1794243) (lf 17114816731)) (node (node (lf 86321931657349) (lf 1597512) (lf 86321931657349) (lf 86321931657349)) (lf 12148170915) (lf 103367511432038389123694614) (lf 3195163)) (node (node (lf 85837127663781805736280076) (lf 917604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026781) (lf 69825364418591) (lf 3490145)) (node (lf 2885984291) (lf 140200551866543) (lf 68726792429645) (lf 14228185172)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 10773348923200854310916) (lf 11806208975238511067168) (lf 131407344681134)) (node (node (lf 927837191354318982) (lf 139650057355316) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 8707854109071898083468) (lf 17114816735)) (node (node (lf 84023517438318590189256710) (lf 1695816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241173652) (lf 6241869851) (lf 3473717)) (node (lf 6375612447) (lf 103916399665325) (lf 15101304993) (lf 3482023))) (node (node (node (lf 10000375941) (lf 100066027552796) (lf 10000375941) (lf 10000375941)) (lf 819750800901554310) (lf 55531042054213) (lf 811091)) (node (node (lf 3422773267) (lf 105565599039546) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 62128917192721) (lf 3293443)) (node (node (lf 84626873552489231146975240) (lf 1695844) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105015642742935) (lf 68725987057749) (lf 3408193)) (node (lf 18144022470681) (lf 1564735) (lf 61029808365607) (lf 3506557))) (node (node (node (lf 9740205138888510980100) (lf 98967589650476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 10994736881380318601250) (lf 12101424440460528091144) (lf 7986667575)) (node (node (lf 46732801155093) (lf 12885491776) (lf 46732801155093) (lf 46732801155093)) (lf 12953460881) (lf 6241820741) (lf 3293455)) (node (node (lf 10404369013426501148690) (lf 123159664394326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 138001528610971) (lf 139103053717661) (lf 3424597)) (node (lf 88521223381137) (lf 106115691405495) (lf 1941613) (lf 12214255623))) (node (node (node (lf 918820095555379332) (lf 139649520484396) (lf 918820095555379332) (lf 918820095555379332)) (lf 90673421238059478307651620) (lf 1679437) (lf 9372081034554964132026)) (node (node (lf 117108257235077) (lf 14228676692) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 122060220711062) (lf 3178789)) (node (node (lf 121506840682651) (lf 16912449638) (lf 121506840682651) (lf 121506840682651)) (lf 68723570860085) (lf 123710025162911) (lf 3391845)) (node (lf 11476967587) (lf 7084410014100092207262) (lf 139104127393965) (lf 15033491552)))) (node (node (node (node (lf 1597587) (lf 10201194520) (lf 1597587) (lf 1597587)) (lf 12148121765) (lf 12953460897) (lf 1657386792662171728)) (node (node (lf 5436219409) (lf 13087719478) (lf 5436219409) (lf 5436219409)) (lf 7449468971) (lf 778319) (lf 2089213)) (node (node (lf 118207768879251) (lf 819272) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 14967087323) (lf 3424567)) (node (lf 6375596055) (lf 139100906021037) (lf 7181475939) (lf 3424627))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (lf 1450151) (lf 97926090784102505085681668) (lf 2056419)) (node (node (lf 12013707411) (lf 12482895930) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 5839167571) (lf 3449251)) (node (node (lf 720660063086346376) (lf 1695856) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617260679318) (lf 51132995575837) (lf 3547567)) (node (lf 35736342732825) (lf 69823350956091) (lf 13208400242012120989734) (lf 3408255))) (node (node (node (lf 684626317392527492) (lf 11543273516) (lf 684626317392527492) (lf 684626317392527492)) (lf 102815948431523) (lf 876623) (lf 8389615707)) (node (node (lf 46732801122309) (lf 117660629778496) (lf 46732801122309) (lf 46732801122309)) (lf 3557187619) (lf 120960574963908) (lf 3162391)) (node (node (lf 102815008776339) (lf 138552827412566) (lf 102815008776339) (lf 102815008776339)) (lf 9224227824150620029098) (lf 9298167940976811278492) (lf 3359067)) (node (lf 123705863938193) (lf 106115691372719) (lf 68726792478821) (lf 12885426183))) (node (node (node (lf 647199) (lf 12080144436) (lf 647199) (lf 647199)) (lf 103915728511147) (lf 7315628109) (lf 1711436586065559612)) (node (node (lf 117110136348821) (lf 15033983072) (lf 117110136348821) (lf 117110136348821)) (lf 31339638579237) (lf 5839167513) (lf 3211559)) (node (node (lf 121506840682637) (lf 139654889193596) (lf 121506840682637) (lf 121506840682637)) (lf 35738221977629) (lf 8265145767599913156766) (lf 3359079)) (node (lf 15235080355) (lf 9371810785588483047582) (lf 138554371571884) (lf 1106022)))) (node (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (lf 1368103) (lf 680003) (lf 1657386792527724592)) (node (node (lf 11879587985) (lf 116560447045686) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 1827023) (lf 2072769)) (node (node (lf 118209782145171) (lf 17046683720) (lf 118209782145171) (lf 118209782145171)) (lf 93694038668630720082395158) (lf 14967070931) (lf 3227961)) (node (lf 12819112095) (lf 139101174472885) (lf 15772442787) (lf 3449251))) (node (node (node (lf 319495) (lf 116558702215196) (lf 319495) (lf 319495)) (lf 96768164659336) (lf 116561454579844) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215908654132681342992) (lf 5839151123) (lf 3293449)) (node (node (lf 87971199107208) (lf 17047347326) (lf 87971199107208) (lf 87971199107208)) (lf 35737953558553) (lf 123709890977949) (lf 3342663)) (node (lf 53330676293657) (lf 69823350956079) (lf 8255299691) (lf 10200743943))) (node (node (node (lf 42334217805837) (lf 13892943916) (lf 42334217805837) (lf 42334217805837)) (lf 129205167022243) (lf 1794253) (lf 8523833403)) (node (node (lf 117108257235091) (lf 12885819456) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 120960574849172) (lf 3408153)) (node (node (lf 981886983952621714) (lf 15033303136) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227823600260169882) (lf 69825498701911) (lf 3277151)) (node (lf 8265006124671624773776) (lf 140200686117023) (lf 62129722662957) (lf 1105992))) (node (node (node (lf 1302673) (lf 13893009460) (lf 1302673) (lf 1302673)) (lf 130303739076749) (lf 14832771277) (lf 16980353213)) (node (node (lf 7822230218758660702340) (lf 1597542) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11363464596172608782372) (lf 6510256201) (lf 3309867)) (node (lf 8117414157133615939732) (lf 68723839311901) (lf 6510338141) (lf 3539303)) (node (lf 29140078338083) (lf 35738356228145) (lf 69826572574823) (lf 16912539772))))))
set_option maxRecDepth 524288 in
private def p2296177 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a59dc05502812ce62f485e312cd2cde1198332966b00b411f4b3388d6154a2acc4ab0c3d15562ac845f0aa92cc65968300965f1f540474b2d8e1a2a1433b4b2b82062ca62ad84ea964f084412b8280964b095c0fd4b2385aa0dbc1824b218ca61a2258fc067039e061258ec7a10d4a001a39dc79d0e751af63ce86bc963713b427784c70af12c664b8864d11592c5e4ac864f11592c564d087a496271964588c5330ced2c3e1bc88e28e971d2c22c4b0d8d762b7a585c2e5071e0c4a3b7c7a90edd2c2616a836306012c1e1698324960b153c26c4a1f866e0cd41538a1e96070cc41188310960319ac54e4aff86de28ba57ec369131d2bee188864109b52be61ce831495ef00b402b4af58c5a18c433d8af38ee6169a578c59b0b3a2642577c2d315352bb608381050d552a9e1b48aa695d70b4c18149ab86de26aa574c341060d2b062178ac095cf12ac5714ae595ba25d2571c67515c3277c30f4adf8212193c1914add8bb625aa56dc4450b692b6611589e8930f0b34162808e857f0afc4c3807a945b19cc3b9ca2d0ee52b5e2ed86748dc31e7c37046e3890a135a35cc6b90dc52b5628288288e270d0447146c98d9201ea35dc7130d762b4e396840a95a31114567c5950b612b3607884d8959718e426c4ac981d61362563c0f7061d263635d864f02122632562c69d12c52b0e1b38ac28e8f1d1c22c4ac3836e102a560c5950b492afe08e84ec957b10bc2d64abb8a0220a2556c0bb15592ae627f891e956f06fc2054ab5823a0cd2559c055027d04d609a823e8eb308ac19947498eb21ab622c86ad0e912ac6036828a955f0a840f98262955b06840af49c1839a2702555c11d066d2aa615c85e3154d27ce32c83c30c9227cc33a4aa78cb20ec433a87a7934e10223b7c76f0f4e2a962d386290ce92a86321835f09862a82551c35706aa19b4550c1a102b51d0e0df89e50ce9018625384af08b201843a187a10d812a7e06783068ea71ed43a94a9d85d60f3c1ac4a9b87060bfa54cc0b5152f14740ad4a95871228021e6c07b079a1ca636687830e511b4e00380d90d4a1e84369456d8ada131c2744a93877a10224e3c9c70e411ece3d987b50e112a462ff855f0d152a3e16a836305fd2a3615e84af0c3d2a2e329867495130b541b78305150f26b433a4a858f3e1eaa346c1a50a4215e2345c68d0c421a2a541c65f068d265e4cb82fe950307440e988d894ff19641d8867714fb269c206474f8f3e1d3a530c2c914c129ee32483c3064529e6316867694ef29ac0478a7582a20f8c1ac4a6b84a629aa539c52709b929c625c852b09a529be2ff86168e8b1d1422c4a6d85b60ec41a44a6b87c20d5a534c365118d299e4b0837d10c929961f383e9011d298e1e188e294c3084411f4a5f84ae0d7252ec4c109b1296e331866912ed1ace359874a944f0f445134a598abe1a2251dc35906ba067c51d4a578586023a52ac3e50669294e11683e10661294631e84d8949f03841874a4d8a22143c2c34a4b87b210624f9c68907bf275c3d243dd87ba0f7c047477793e61dda524c3cf0669291e116808e948b0de44134a4381d604f2520c257050528fe1ba837910d928f617982f1003528ee151808e947308541894a37842a278a51aca05060d28ce1f6833493c70e94186470b860e1ad638586b513c528c632985e90ce928be32c8676943b09cc50e8674945b1e3c3d64a2b84560bb419b4a29932e16a2246c281050612340374a2787a6023a512c22d07ae0ce2511c22b05da0cc2510c29f143f067c04746eb8d721baa50ec7ad0e071e3c3814a1b858e023a50cc789142f1ea43b74a1584260c32509c76f0d6a1e2430f4a1187aa0d62507c4c309b128361c2853302d1282e1bf867c8db31b64373c7a30dcd28261748a0781ba0c3a502c98b0e5d280e06f813c8dfb1e8c37e4a0185ca0c32477c8ef003527fe3f38923011d27f626280be92ff239c3ef897e8ee31e7c3b848b391661f5400d49fb90ea1a7c44649f992861a644a645af8b5e1a1a4fbc9cd08191b5e3d086d693eb06940ad49f38f6a1e1a4f8c3c30d1127be30085fb13db01ec22c86c90f461d124f5c46b0aad27a61998337034e04924f3c54709b127964d384108ecf1da43b349e38e5e10424f0c4c109d9277e4d2878893bb275c3c349db85d2039418749cd939a1eca3bdc79f0ef5276608a83348e331ae438c49d78f6a1eca4eac77b0f3e1ee24e9c2e3066927463dc87178f3e1c5a4e7c4c30c8527363da872c93970c04388c6b90e21272626084e88f2718d433b8793138f1ed43d249c581be131426c49c38a7219da4e0c1db011d26fe35d84b5137b1e4c31a49bb81ee0c4a4dcc067051526de39f86d180f61acc36849b5843e08fa4d9c3831363081c17f49af83e608ba4d6c6b70f5526ae16a83009353102c4d3c72f134b1ea43d349a38eda26863da8776933f1cb44cec7b50e25266e0f885a08d57001c03d86a70f461b22354c0070d561aa24ccc5a7132f1c3c4cac78f0ee5264e16983008e6b1ae439a4991800e1164354879d0e8d1ade35b870c931f196433a46b1800e1acc358498d8e260c8a4c5c7a90e15262603d82c1130f1b1c3d08706930b085c1864983872a0d34143498183ae0724047497f8426086c00d446988d2006a4bec2230c0216ca4bdc2b9081125e619d833f1011) (q (ReplayFast.packedGroup 6 0x22ca5eac36717a706ec2054bd181c203cc3ce4bcf85c60c3a5e6c493093218725e5c4270852190a5e4c1b3076a102a0c6c18d031e1a225e3c499092e1a125e2c41f084226f25d8c65f0ac62ec25e1c65f078a180c3434bc1976616b42198744977f1b3c3dc4bbd81e62eee10e83149753033c1b18ba8977317743a34bb7876e2e4a5dac5ff0c8a1a125d9c5d10b2e169a5d8c3c70d112ebe2ff8b93175b277430c4bab940a0bfa561c3b715852ea658483b717512bde0078af68d6b2c241b186b4975328142054b9b973613b25d3c3bf07821aba5d2c65f076e29625d1c333066e069c0598124974306fc0db8842973f227400c800f002e1e6a5ceca190c312e6e0908b998af213a25cbc0e10f312e5632f8a589727197c5c74b9185c60c324e6c65f076e10244e68b8e94b3191c52c4b8f8c8a17fc3434b8d8b2a16d25bbc00f16ed2e2e2ae856313d92e2634f8b878d2e238a5c2c0cf06012e0e2ef8abc97030b9c10a830c949f0ba45274b7f894e27b25bec5c10dff001c37f824c96f702b436cc14d0db2043a5bcc9d70d0d2dde00c801711652bde00c80170f192bc634f869d11b12a2615c861e94ef19241904a3d8a6606ec0b24a11834202ec09349af872a019c140490b856a174c4f649078da21d8a198c2cb05860cc2481c2eb042208ac19b833302320f840478055059608fa089c0df022a044c09b8a5300aa023a47fc2c9083123ee01b85f105151c0612b8701003123de1798a3d002d23ce16988590602262c38a45258cda1492477c2f305e2119a475c2d705b21aa2028c05101450b163348a1082af0e2c16282cd11cd044e17984c50226055c05f48e7944e023c0a88354919b19f433a852d0a7619543a341598a3a19b40ac889785e20d7243cc64109b921661698322906f0b4c19041598cda119c0ac82f306b905660ac84669027248c12b8259001e005c3d447e7884613723edc25304ae1cac047406f806201ba377cb1d0d521bbc3a385e7041d1f264698259001e234c12b8259002e1e6228dc3950a351f161ca8a768f6b1964544401b8ff6006a3d0c7ef0f411e7e3ff879e8f3b1f043ce479b8fa21e6a3ccc7d90f311e5e3e687968f531f9c47747958fd61e523c7c7f70f1d1e363e2878c8f031fcc3c0476990061da23b0c7c90ec11d6e3ef875a88db1f8c2364425809210923d1c047135d112624e84488e571f8c3954447892a1074223446d8fb611b200cc01908d9003e007846c802f005c236401b9206006a3d0c8f700351e7e483801a8f3b204c00d479b912e006a3ccc8cd00351e5e43c801a8f2b23cc00d478f91fe006a3c6c83700351e0647d801a8ed3242c00d476190b2006a3adc8e700351cae475801a88cf119c00d4425884a006a213c4270035117622e801a8847108c00d44298852006a37ac72b0de91ba639586e880f71d8403d40078ec2001a35fc7610d7d1d563ce87548e3f1e7438f46f98f3a1be2378c79d0de11b6e3ce86da8dab1e7436a473d8f3a1cf23a2c7a30e891a9e3d186a68d871e8c36146c78f421b1a372c7a10dc91cde3d0875a8e0b1cdc38246cf8f3e1b3a3a0c79f0e811b2e3d486ca8e471ea4391447b8ed211ea3bec78f0f191d5e3c7877c8b871ed42e145158f6a145231ac7990c691d363cd86348d9f1e5c31a46cb8f2a18d22e1c7810b8514563ab851488f71d3423d407b8d9e01ea363c6c700f51abe365807a800f1abc003451b88ce146a576c03d15d90186249806094ff0da453f4a7785d629da554c42115e129ee1be8aa892fb19344be4a6b85d629aa529c2eb14a5182616d8a7a844b00fc112410d807a0432113c03f044d15ae24c86088ad3125c2b54437892e15a2027c41b086d00ee01d804e809b00ec02644478082111a088c03d0221043e01e810e8d9b0f943664a3780862bda259c2e7146d015e02180568937126c2594125808a0492093c045024d048e0228122935f0a844d7460f8942183a117c047045d15e624f85788877108c21d443d884610f221fc423087d1836250860c8c231284308499b8852266a2d0c4290b4115ee24f857a8aef127c2bb4575893e15d2224c42508912a660b88a988d1b127c3464b758bfe2dce2ca85b286b70d6c03d47838a721e0a366c6690d290f2e36683ca8d4f1a9c0034b7180a208fa5b7c2410b9e0a0a530c05514c12db62fc82ac96d72bfc0a187b116d30d24393c7370e4d1c863da87209443027c5104a578596295a5b3c11f06691a96003820f0d4a1e8437749bd8f6a26f25b2c25706ad1c06335835687e70b2c04743f187e602241f846b3869a0a0222cc24d08b21acc3804b6380a604fa5b0c68516bf156c2744b5d82420cd25adc48909160a1a5acc677135a0c1a5abc219047d2d5608e84ee86632cbc04782eb008a011c1984b2f91722cba5a9c2eb072a28f25a8c2eb147b19ac12c83568e1b28f43864b4f83ee07d43214b4d80aa04da5a5c38506de20c25a4c15b06b12d1e2b3856513d92cc603d86c70f421bb2542c21905011e0e1c280d516611ca632986768d9b1ca403d435b8f061b321aac35b0c760d5251eca8515fd146e28e851b02f601ac51e451b8a3614741ac4b4580ce05ea220c4230881291e19a83330232291a5a1c22d06652cb63298b2c9683146428b84e8967f0f641eb808e94370b3c50d43ed87d60fb40474b3d80aa) (ReplayFast.packedGroup 6 0xbfc180802503ca142c1dc83bd0776232434c88bf118a324c2948c958cae19da649c72f134a31f40f287330efa324433e8531151a27b2648c5db0bc6178410786f50e95142e39789a50e5a26742b78891140e231c3e988b1116e0c8c05386a90d62142c4648699117e231463e84770cae1d2c647c5310b73178433e44778cee19d423b85290e8d142e39789a50e5a275c3298b210d0e2a2c33b850b0b7211dc3a54c8d8c3e2b8457187910a5214c432a87351919277e329867313be29ba646c409082230fc1dc81c113d9322e29788bb09822b222dbc5ff0b6d322631485a4986f2f640df8c36990f030429384d895d32ba417f80cd11d5321636486af0d4e23ac061830095c32b8433e4c8381820c1a640c3bf078227b263ec5d318f931fe15a890b13da31f632a867498f7180c2fe89ec98a7281c46385db0c8e230c45a8595095611146294c79895629ba2e3c21900d60a2c14085c704c5313e5038c4f118d31de4d2867c98df176c5714c5f8bb60f7c5454c518ee62b022dbcb8f13aa16da5b0c5db15a22c5658a8a8a959f047455f84ef0c821a4c19a4ac98a4e14cc564456f8ade231235fc6450bfe2b3a2b7cb61117e1a6435f83f915f6203445a8c51117613d445e811d18be13b427786410ade0cd419b82a707e9314657d880d0faa314445e8449182d314635f8b61117e22d450388c70d32232462788c1140e231c5ec8a8b0f4a26844618ad18c8e17fc5684b61940e1afc1fc8afb101a15f43518b611176314408e84c109d6319c349833505de0bb44594b6189fe22d235fc8af0d4222fc34d8afb101a22d427c86bf11792bee50388c715f62f645b088ae95f7231450388c715f6313e2ed88c096c31a846274afb918a281c4638c4f0d32232454587a513ae281c46386530faa22d422488c30a0613f432285ff11762d8445e4aed8ab6272235fc8b90faa047463746b985c62e5c18781fd06c2169c2d1c7730cf9158607b84d8879b157c2b083cc807707f417a842b07f2281c57d80c101ca03c407c80f7101a22cc41881e305ce0c341d582650b4606dc50388c717b222c445b844d11921a6446288bf0a6600ea226ca8b077a26a201dc02713ca19f415e82b50f62083457686b90de604bc35f844d0075168e2d188c098eb03c457d4c738a5e19f2638c239027d31be2248c6a98db0df42044c6989da13a40d480b30245318627c88bc98b32e3c31485b0940f316434b88c9118a1a7c457869d117e1f5446188b5089212ac6348c6111220cfc1de833b101a21cc4608c6d10a6085c25983a5140e0c5417480ed116531b62ff82b90bbe18743c3878913ae285c3458ac10ab6272445d4c6b89de13b458d864103562d724f1c21713c5281e4f1821d09660e9450388b298d322f427c88be959b13045664c5d8cb631725dcc5d11771319626084d6971717fc5c7868b0cb62e2a62ec65d13d9316634e869f115e1a5c46488c5117e31746328c611122230c2ff8c5f116a141427f880d11761a5c46486490d3a13044f089c90206046c2ad85790d1615043de84d90e3203c462c4c6781de136c016813c98c31a7462e8c61117d319646488bf077a2244630c7d508923182631c65d0d09318645a850509fe203460b88ba98bf1f542244c5d917e314662888bc96ff12bc5bf4c5b89fe22fa62cc85910e5315e0dd858698ab177c30c4ac9959220c2629c5ff14de1dde3bb85b098a313e445a4c4f917e141445a4c4d937a1c22625c2e715b12d862608b608cc319843214c498c8213141888c478436084c4594c459862104233cc64109b1186e33c89df0c35310e44886591155310636787aa987f0eec61ec1b5081530ee1bc836910e52f661b48bd8987306b40a04c378572178c61ac40d1867187c618c77d0e6530be15c85e3081a269c33a4c2d915e0dcc5fa8371106626e64dc885483e70a840f94c2b84160c0a5b2c2f116c930a6179815306b13096324833b01aa30920f9c1f304c1309e281891c984b0ddc1de88f298470b4c1de83229843085c172838f061929261758a48983f05940b4819300c61b0e36186c8983b111c39e8746936f26dc2234c1b806a10f205ec0bd024d306625e84bf1321305e08e89e0982b0bb4177842293cb279433e4c13873a20c24eec68513ba185a608ca8b13be18625ecc36106f20df41bf887310a620c45eb821d042a22cc5ec82e9061d303e4ca87ad0ce93036323855f0d09302e33a89df0c2d1ba61a480ad068e0d242dd814d0dd21d2a604c8650742210a603c6a112b930164158a4f0ec1300e41780f30f352e5e171831093730e8c4dc45bd8b7a26f20d7c145035e05924f7c61f0c3212bc25389ee972b0f0c16d8b9513a22b7a4dcc2e317220c3c0198215172d0b3616689b89803156c5904bfb876a2fec2054bff81e603843d442e185c212ec3654bfd8cb20dcc4e14bfb83120d2241ac5970b491f0e3e1883513d92fe637e86c897af0c3418a82e905ce2f5a5fbc2e90f392fd61b4836f10e92fce1e1868697e31fe448089ec97df06f42084bed90920e8c435474990860e8c432453d8e9214f25f5c19106912fa642180e101e61e825f3c5350bc219ca5f2c2e90f352f8e49688f90fe227b25f0c5fb0b612f060de86ae97672ecc5e085dd0e892f7e49d8019001e005c3cf4bdd85aa2e125edc8eb0e8d2f660708bd781e6))) (q (q (ReplayFast.packedGroup 6 0xbb43ac4d0d81660cd2685c88506822362684c5011299239e473888d06d621b2473c36f06e2213a2c1c5e3151502ee05d8582859f22241a088dc83430bac1e7838d066a0ccc116822b19b20b24167808f11ce068458082609a0319142ff85db1a0218641d787871a0f0ccc4d0821f16e53416443834111b5340e0f482248c0f19141df86070d0d340632985db0add2fde18a830f0426086c5fb4cff86c228045ec4cfd8cb200ea67dc21304361da250ac2e7142933b60798cec99f3176c6084cf7816620f44e94cf587220c3a679c78101c22112678c66305ca0e4c1ac4cef905e0e9c601ca4f19d60b9c3cd8c0319db086c18a4ceb905e293c186830f0426300a674c37d1461339e4b9869712e9339646b82b910c5338e67082b917122382670c86d0d2e21ba66fc8d50572218266ec8dd057221a266dc8db0572219a57dc5db15f6331266cc38d1216106266bc2ed05de1e6265dccbb11bd335635088de99a7223c19e88ac99a3235434f894a999f136426b80e508453336578896096ff0cfc5bf4ccb91c60cfc4564cc985d20e1c18780e11065331e442833d114533162ed8cc38b2a169a660c31d171d32fe4bc880a9973176c3298cb8997b19145ba47138e26223a65dc69b12e932e63398cb38c8a32ca65bc3a3062932b66568caf112532b61a08cac996b1e5c1a08798996717fc3d289a116e532c627d8954962b238446e8caf0bb617fc1868b7306c22c52657c875067a203a656c97910e12dfe42882b911512de64038753984200ea2c2cb7f0c26170a2c1c1a1024915fe2bf858513b914563d6877d0f4a275c2ff8a6f0b061a12273c6530c8a17fc5458c110f4a0ffc5bc410d93ae1d4c32986470aca14542738b2103260432655c2ed084932a628088d4994f140c43d4ca59296328e27f891c99430e141bb88e09623194c5884b478682102a57bc4ff129920f634b83e5075517f641e8af6894b194c32385db0faa17f4301867518de1e9425284ad13ae2d1c3444c9f8cc619b45ef42a785460a9c0fd4c9d874626ea2ebc6550bae19d264dc5a9018210ac26f42c7859e0b1c59f808f1933046419c4a03822a280a64bcaf3146132562968c949927081c2f48a9b163b18b433a4739963a1ce40274c8b823204fa644c141033a04f2514c4d909ae03042158a29060d321e37c86ae98c30a4414785b298bf080c10588eb0d4e03141804c5b84061aa2485c1d5038e023a383cc890ce91b1e38a899d134a1cb420582c187720eec36886c70e0e242c294853118fe1d2c1608c538caa176433a490b8d8e1c1c33b867d0caa195c48589ed0bd60b02627c1bf082131263af856897af176c5454afb8ee62a2a01dcafb0075277e34d844913bd2eb615e890b8bc2242a564c1a90245281e1808c870ced277e26089c913c231a40d484d9116f145c2bc48b181ee279a3eacbad0d0d1f4e29589ec8adf2e3c2ff8bac8a1703ac26f403b916a203450388c70076142c45f8c931186231434c88c90ca631242b7887318a61a8433a8c11115e1e941ff89d7171d15be28588bf0ade224419d86a1115d142e4618c93118a31842558a07118e142c5ec88af19161a6c4ef88c88a1712ac50388c70faa112427f88bb1392322c2ad867d15c2277c3d788c90ece1a6c2c38407115d00ee406856f1122281c46387d50fa622c445b850b159200ec43986990d3622fc46288af095630ec5eb88bb1926230c2248c8d0c9a13e445e8c8b13c2272433e81030ab61e943d7899d0ece2164201858697af2b2434c8c5a80772b2434c88bf118a00ec34d88ae8077281c463803b17b215bc44887d3116222dc61f8bd7189e104415e8c930cea19f432b853118fd313e2b788910956281c4638bd90fa622c445b84031926323201dc7ab0ee22314627856f1122230c4608595158216942d3803b11752f5e204840b057206ec4298831042e0e8c5eb4ac98ade224450388c71192194c3248ac918a6324c54587a518be275c64b88ae98a7281c4638bd9115e317c6298c93989e2312629ca07118e194c629867298bf1eb43be8c9898a7281c4638bd9115e314c35088be98a7149c50388c717b222bc1b0856f0a5e14cc64588bb106203c464881d1142205fa564c8c918a62b244574c538ade22443248a07118e194c61d83bd189223144608c5f0d0d2b264648a07118e230c46288c10bb61a8445f84ab18a622f464589de8a172034396872f0e66275c4d2877d1926142c4398ac9115e1a6c4648c9991861a8446288bf0956313c5374ac9992615bc4488a07118e2b244648653192f0ef43438c49918617fc4624ac9940e231c5ec8a07118e1a6445f88c5189e19f429788bb01e231245644c938ade224432688c28a1715bc44882d305ea1cbc4d2898b0e5a26744068a07118e142c41b83250206324c4578c3b077a0bfc18088c9014e1a6445f88c509fe009450388c70fa622c445b88c10406176c35488cd0da5324e39789a5140e231c34d86a1119222fc32984ff117632444188b4b162132460e880eb0275142e2b7889105a61cbc4d2872d13ae281c46388b1116e142c457869b0d42232446288bf0ca632441b083831696214c0e888ff075e230459085db0afe19ca648c653134a262c17f8301151631f433b802503ca14a4648450b8ade224416982f50e5e26944c58a07118e1f4c45888b71876) (ReplayFast.packedGroup 6 0x13d44ac4c6780a6319c6accc89024d355e12c835c9aa30d8c6a84d5589fa25626a9c1bf057227926a8c3b111e5353e299867c8d771aec41b4d4d935a19f26a5c431041616a263bc5e318ed352649f8019002e1da26a3c4f9123d351667b887a8c2b245c27c89508b0b18542c2448f949e2854676876884f701940058037005609ec13a827d06b2028c247816f02b534de0d5851f0af134be1e782eb06652dc610c8b70936f17fc6658d2b0eda1dc425789a10f161afc69789b6983b157c2ae8c1c9a5f177c1598618963701143f18049010a2c6a696c4f911ad34ae2ef8ccb143229ba131c263050927a634889e896bb2cfc5ae808e9a370bac11683e1066533de27c8882962b141458a4ceb89ae136401a80b30851338e1998cc98c8213a258accc91629332e10385df198533263ef857d0d0613ec4898cf71983130422489c91736306e22f851716ff297460d84d6962b14146964af19a6e32b458a8ce316fe2bc401d4b7f84360b9418880f91a552bc66978ce31a8e2c540118ccb195a197c5788893176e1edc4d28b7f11561a7468d4af18046332c32f8d2f1a8e338c58a8cad067e0f0c5c787b7134a2dfc57888e096ff351456b4b159a8e32b40118ccb19c62dfc4498ceb1a2a34dc2ed8b1500760f0c660879905d234bc5c987b7142e35240fe8cc49983194c50a83610cea1e944eb8b931a5d2c5669b80231996345432988930c92351c6568ce305ca308442a8cc90f322854109836114621e944eb8d2f19822c52664cc2110aa0b943298cc91a9207f46878d2e9a930c440728d2b8a0634a2677c3df172533ae6718023195a2dfc578c50515e12dfe6a38ccb19c60cfc6758d4b0d4634ac6778d371a9a2dfc42885df06f630d46a483b70f3600ec1c98a149a9b12cc5f289e29a971a7468a8cff1a6e0cfc2ed84e7114d33ae19f8d47199607f410982170f3634dc5bf885105d2177c6758d491a561a7468a8afb114d35266a38ccb0afa30d435183b7007613fc1c989db1a51351e454833f11bd35161b0821b19da35141b08373061a0b9401d4d45905e0cfc4194ad9802a2b626a1cd2712213506282891c9a7f0e540a9818295b7165456d4d3d8bae11da675c36106f633aa69dc42d0862264269cc8d310320cfc44e4cbf866e069c1994cad995a32fc4074d3791b60cfc4524d358ca61a12699c95f1a63141448d4cfd86c20e4467e4d2f91ba0cfc4534d2d91320cf443d4d2b91460cfc46c4d29913e0cfc46a4c35837e12ac61a4d278a0a250a68ec383040e0c1261bc6210ce91dde3bb861680471a5c34d86990046209c4078825103e30dc41088151a4a1f0441184490b2a3472692cbd906fa30844034d1d8bb612ac3e084ff1036348c07b88050a6606ec68e867c9a472b9c690c4c51a3e19041884d1f8426086c2134c378046205434c881f186e13fc40d4c3780461a6c4078979101630dc4048699103e209434b8827102a1f0441084490bb63484299880501c603d43ce82ed04561d6468f89e89a430de42558ae10cfa101c68ec7af0ece161c27c855b1392207261bc8150d2e209c4128699103e1a6c407880906f230da689c1fd1a1d34462a68543001d33f667e8674986f208441185db0b2a2b9c2608c3389f22072011c6990d36008c68585051a212b9e26d84d90856149c2d185a4907b136c26c848308791b0e0088009002632d2011cd1d05c6008c348c045008e0cda011c69115ce2e5c34b844900461b0c613894a8d87039407c8d210f3d008e2248b9717220b8c34c869b0d2e008c6918c330d860eac41e86690eb22f2c07c85050a06250a361c69b0d322e5c5c883611a4a176c61982e30d2e0e4407b80f30076344c32c822b0eb2312c33a83af0d261e943d584e90e421dc431e81fb04820d1c31885a5085e218436188d5095630da692c50512b5348e1b08c21007619646918503128a039407c8d210f01348e34c8d230a0a2572691c5db0cea1eac3b8869915821414361c94301ca03e469087a080472e5c0608b9106c21a6434d890d119e1f7447289151232245c0df85950bb6348c1328c21074600ec41c8b130a661ec43d587ad0dd61dc43be8a3d02d206bc2d28a8d029611d401189ef00c60ad43614d238d36233c34c8915037e2e441b08b9710b630cc6918759075e0f9467e8c2e9a471a6448a875b01f233de280891098672e5c5c8869b1a2e33da573c2e30d321a6c34b868303fa08cc109821b042e0cdc1998045075e0f94689803b01660c3c1b08c330cb22b9a348c2e30d321a0c673895f0ff6246c4b3896d0892165469182330426086c10b8337003621ac059811f0bd21a4435c852f1291348e34c895f172e348c27f89489a471fec07280f9003634863ac8c4b1a3f1a4c4e44d1d8d321a6c6718d1b9a360cfc28288a29a37338c28288d89a330dcc4194d1785d203841884cc986c2332268ac8ab067e2382671c8cf067e2262619cce311c224744b0896919c206fc20684ab0bbe30ca573cae7122e343c48c4ae795ce256c4338cdb0956178c5714ae78bb6343c4ae8cdd15cd344e3cc8bcb0eb61e843cf87810ec2194425582b906fa31ba539c22d07d60cca348c96d0b2a1a0c67382e30ff627a4199800b01ca131434883110c86085c4cd886b08c217a421e8a730d713446467834110f5343e2ed8c0f19892b661768ad88eb3)) (q (ReplayFast.packedGroup 6 0x269c545428d855a1544146869f11a50a3634f8b8719b2004c34f8875119623443eb827f10aa237434e88d905e217fc146822b1b1a1d6404883af11b6332c3068d2b0eda0acc3c8428d8d3e23742ff869d11b2336443a88cb11a21f5c13f885511261844270828d1b4a11bc46d8ccb0c1a34ac3b682bb056612ac4eb89b707922e2a146c8dd0bfe1a0c46588d10fae0e6433182f10b3e097c44b835702a20ebc15583f70b9a0a3415385cf03fa236c661860d0eda34ac15d879193ae3672308c69f0d3a17d66c588d68aa30ab45ce86830cc60e6434e8cd905e217d4340854f0aa215143088da50b3e097c2e682ab06ad184634183f905e21194045808d10fe24cc4958923125e18445cf83f71b462d9442f4611845613cc4938aab0a0220622fac69d0f22198c1cc869d12560234045846508b61a0c1fc861107ee2d942fa461188b61194308849d093e0bc411585f504ae07ec31e84e91b5f249c6d6c4f9121d184610885f485570aac30847919b5a369417886630b3e190c2e7827f0f2136b613f86830732198c66c82f10aa21a7434085cf090a1e4432181f906ba1a3426b84491b5e13a430a479199b20bc434183f91b5a13046d7886719b6221c4b2895b122e0dd42ff86450c321e1c3c889a10e6a36c42b78c35081218a4410833b0b66229410f8aaa9b630ebc3ac8d6e9b5f0fe46d785ff1b620ae466f885b15821dc43c58c7910c936c630c8789142e36c430688611582216a6d8c881158221ea6d7c869111233744a3895d1232081c55e8a138956284a6d6c61519ca25744a98dab89f22462672c5ff19ca22144328da985721832672c5ff1a8a33943068da79b4e218a672c3f9057233946d3c4f910b5185630a895a9b4b09fc1cc8663003215142fa8680973b0ab46d2827f173a1a5c4b54da58d2e24fa5cec2ad173a368634b8970973b0ab466c8b9d1b421a5c447886f1b470dd4169833b132f332c1038996973b08ac5ce4da18d2e22b25ceccd905e20ccc1f2888f10de0ae466585df0ee21e2c48f869d0c3e12ac4b1460d8bbe1832156c969173a0ab44704b9d92de3364446893b04fe21b466587750e22081c17883f906ea3654455822b06660f945ce4cd9872228525cec8e10572367c4bb85ff1b4518365ce8cca855b24ec13f886d12de241449c87fd071a285444686a10d3625844bb8da5055e0aec15982ad075e18345c584a71a5625a2306cda10f6d0ab61c682f100263364114825b06ae0ab4335860c9b4b17fc50a888d10da367c6d1c6190f12368650b8ccb12d1367e2ef89689b3b129c5c54d9585a60cec17f4d8d997e346c0474a5f86fa14bc4f24a5781ee137a193c949104a14044af427f864e0e54009825704fe297c5938a210422295c14481511b292816502899294bf0e5412b827f1b1a0d52193c3950026003452f825704fe00646c68896863f0c9c313831e9b371c3c35b89950f562a926ccc7b70d0d365e3d586310ee2169a380c39504fe2c9c1ca801304ae09fc38082f114ae05441aa835d1442327c6cac4890301364e4d089d70d7e2ed42218b5e9b2326744eb8c2316572cac3444701872a095c13f8211051109fe009800d14be0e54036827f0e010fce12b8013001a297c1ca83f30e020d540368d8d82a2295a67cc5ff19f1295e0098a57164d0fce009827f1b1a288414f8d9103460fca52cc65314b1364612b8013001a297c1ca8181112e153400c4d8f85a62b7a13fc2570026003452f839505e201b40338019144e29942cf88970cd6068c3e283f7054e0aac13f85cc9b1b095c009800d14be0e541788211164e26bc03680190b3e225c15381a3011d362e46c84f9119d327610a8c9c9b1325542ed89509b0f222c5c7888882e3135c0b884da9b0b176c2d64d83819606dc3854d8191c61a6446c4d7f915a1a644514d7d903e1a644144d7b878629da599c461166529e64c589a514f20c024f5c46113d535e606888ea94bf0e540aa866d11de297a601c161180535de1e8835497cb0b9c5f24d7585ca0c3a6b9c21b0f35225e33588969ae315342a18b9e8dbb094c14041118dba04426b7c96b077a2292574c37915d135b62f385310cf935ae65f833303f60a8c1fa466f979611a4233866e96632cc40e14d51949e2854676879e9a77085410e879e9a231364688883c824713044e48c69035220f4005812299d70e541ac4c238c92308a63fc155030514960aa85248a2b191428a48fb887223ea617c37d185d044e0088112983b107460e4bf180262fc2481c013120517de33486650cce2dda2f9c5f308c217da5e6c2bd18fd1616249858485830ff4160410d897a04324f7cbcd13dd23ee01888fa995f106c69d43cd892e0f3263dc49918f5312e19d8d50983b125c60e4c198c7a33aa39cc41b0e71171e00685c697e30054625441f883e30625d4c93517e120ee1a08ba88f8720ec3e1470185e21c0250fc691143d2b660098ad896270dcc5894a3d86fe28f25b8c2cb16e12bc60948af0985b2f6461642cd87420b324bcc979195d35a666a895e97ff03dc5ff4bd181d22f425bbc8b916ed327e3358c9e80df121c0374449809211226b3c395030a05fc03581530ed135962048411076607043574d49927e003c6a44be1897212ec358873f0e96111c5f04d63843e2e326b0c0ed04360c426afc4f51299357627989629ab7) (ReplayFast.packedGroup 6 0x192c4aa4da592ba192c4a74d9d92a2192c4b24d7b8c9a35ea327c8a70c9e254a6c6c8a90c9a25b26bccd7912ad35ee32588a09af3192c4b741238982048c2764d7185e61e8269cc52714b92b2656484e89a23189c68886b705fe07f418080c3019603340df8621113622543e7882f114a176c4d982030e8630dc42886a7055e0af415a87a50f621b24390873517f6102c01d83af0cd209fc1ca8c290f3601ac140828b04b217c46b8893a9a23188439887ab189e19d433b85db0bc214a4452892d0fe223e461f8bcc8107020c6c6427f810609fa635c0831a21286e0418a1a8e03020c38043f381060fca163c083058d068604181a096bb020c5ae4bf5810631aa485c0831215003e041800e802f020c00b48f7810623da089c0830225261e04189868663020c19849038106240a0abc08302ad00660418018967f020c59f4a21810628821f6c08307d929960418a6487bb020c1ee4a478106291a50fc083143d270604189c09477020c51d47c581061f12513c083144d023e041808e9303020c4c0499993320bfa5d5c03b06c62fd44704b9b92de0de446e4b2d8a0a233a587c8930c9a237253ec86f070625da0afc17b030a14740af497b80da0a045ad8033030924fe51f88e10706215249dc0f50872137a49bcca110960de44194933961e25da497c4d7006a1362495c5db181522e645c8645128e249e2818918924714044a3490f8a06246a474c50111a7140c48a48b9917219144b648b98c8a192445388b90c8a191c4a984c10d0611244e485170b122e6a45cc6450c92229c322864712a6297406082f50c4e22e4350896511ba0b3c34e896f06f2176c18089ad0c1922e634186450c8e254c44ec44910ff27840228cc090bf2cb417f481992a629744a347e197561042395c94b109615342a18bde8e0f255c52e894a893b0edc24e449f85d60cda24ec3630815020e041893b093a1a74495449d9b5a020c49d849d093e249c4e48923121e1a7427f892a8de72b0450c86168c230e5c14545fd8df22e9a2fbc203190912861758ab488df0dd44bd44658382118e15e841088b7074447f408b84362be2041c08311a6022c22d86a11255116e6d78653126624dc24e849f1392248c497890f0bb61842046c6591a1d022e04188d30d3624fa041c08d0bee227449b845b10be0ae4041892f0e0e02342fb83f908c6194c49f86991256020c0458d3901e21cac4914463926e116c42f82b9011a24bc2ed893319f22b8c49f8699125612ac487445b926602342fb889d0106308445c83b10cb20b6c49789370bb619d43d28721068e0d243d5877104ca0bd447487e10b2a331432685a5137a009c0f380b107df001c379820c811b2f641bc837d10fe308442f408b925e116c45c8659011617dc04683f907de24dc24f84a10bb619d43d289d708c61a5449f8bb71265118e041893708b622e432c863b1031116e2fb889d010624dc231846508b60b946bc8653127e11bc49785db18421a6442f830f12560ae41c885fd0a6606ec53e867c9af324bc04182e5126e206640c83109a0f0ae42f18c108bef17dc4974cd9826608fa40ccd1312651cae27f890e8bef24dc2fb85db0cea1eac3b88083103224cc2ca85a50e56248c217890e8e57127424f89c901e2039407c8bf10e55206649989370bee020c68781fd172d020e499892f1032020c34c892a936f0ad46424083926e020c45c86590bb6127424f890f0c22248c4e484f9124d206604188b9126e24fc4db8bb6810721fc041893f10320ebc1de889d05d624fc4998645126e17fc49785db0c1a341c3d249b7927e194c49b87b7134a369433a481990fe020c49f89371b4a194c49b860d0f4a275c5c78932892315f43514083893a127c25086cd113a0cec6bc80831af6102c248864f124e1a64264892b09e206fc08b8818892324dc250849f0d9a227419d8d791af6102c66c88e90fc212444db899311e61adc0c587ab1b621a6449585310a522f324dbc9370942127c366889d067635e40418d7b0816336415c885f056a0af46ce8db10f4a1ec44ce8711136e36526d8c9370cfa36962ed892e9b3b03040d6846308ca116c29381630bfa054c1ca817e9af711bc44e4083926e128424f86cd113a35e466c82b910be0abc19d8671010526de012833b11d21f84248840b10b220dc053818b0d57079435540838942127c366889d08b611942378699125617c422d846308ca102c0dd85fd072a26dc10c80829af3227419d872d0e5e26744c589a51b2a264c6bc864d126535e619d846f004a24dc63e88e90fc2124442c8837014e07943548699125611dc32b8c8f0e8d336619d846f08112f4e2f0853b0cf92e7e2f18674973b074420c4b779af20c1a4fbc9f71725295e26284268e0f24dc2ed846308ca116c155893f08de1a64204892b0e5e285c4d2867d0e0e149c299852f085617f452b892295f303b418a4a7781d22be2237c49f08b6128423747e3822a0cda3edc37717a5020e3f184630116020c232845b0812102c15781bb05060a2c2fe806b0fb528b61c9830e936f1f8c04580830e561f6c10882829197085c18a489785b635ea3c8ca17158118462978a2d158118361bc8a8a8bef118c232849f08b6128432c865316ee1b3449f459f814e0c922a8c33b05a60ef453b446f875e0ec42fb8694855b0e4c18642ab9526)))) (q (q (ReplayFast.packedGroup 6 0x87c2158b730ef21dec50b87b90b4a2edc2e78611007538e66fa8dfe9c5b1e54715c22b1c392e9609e8a2b01be03bc5abce2b0f291b2e6fa86cb1bfe01540298e2f01d638cc41e82390476045431e8641084e020c6b546cb9bea38bc7168dff01d632240a086150d46073c582808f096a08b468d8b57007613e432f82d5174a1b2c48c4b5792a6385c70e82c316ae1e5271bc2ef0f4138d607787a09c6703ac09e813b0272014c50f8641182a136a6d4c5ff1b512c160758b049c6312d426c4e2f808a011c04280871172127c1fa4e2d822a036c09e4e2b89f21d6a4ccc62d0c5226626c5c4491b162fd446b4e1f81d6387a714c4f910712fd608e8bf499071c4464184da9c4f037407684249c4b09040fd4e23871e21b26f5c1511bd5388608e813d0276027450f4e1f8a9e0ea45658680995719046558abe9c3b084411f82c30596023a70dc95b15a2257a31ac59515a21d5c31a4e1991060ddc4204e1792a233944aa4e15845a08fa709c21304361e82708c40b0812024c1588b309c1f039c7074e0582723812353c6a70dee0892707c0db0f413836109821b0f31382e109821b0f513826109821b0f29381e07683109c07014c0738e029c0b071404747e7884e1f9a09cc0550271380e09b8d7d838a35f2365c7b70b2a1b2a6f0c8b91bc20ce26ccc59b0c0a1b2c6cc4deb838a05ea5a2c01102a62d140474de386ee20aa6e3c15f034605ea5fcc0dd01da2f2a1a5c0e70f2d093639089bd06920d2c2cb83b317f209323e2c0250f8937160d881b90d5d2dde5bb82fe9b8301ac3d44db981d636e251fca3f111a0df44274dbf98762eac4464dbd81b6039c3cf4dbb81b6039c3ca4db981b6039c3d44beb82a605ea374cbeb0dd136de1888db3843620f26c6c0e501f22f2a6bdc449182d02fe0a980be9af317bc1454139839e04e2660c05310792bce579867498e303bc587c0530281189e2418552880f07640e5808e864f101c19386a10d3637ac6e78df5163115a626d802d1079101e2b48c71161e35ec6dd86230c42189c34c86971b1a37146df83790bb633043d887ab0f5e1c443b88767089235e427f84ab1b7a31bc2d284c115ce272421580c10ab6135c1808527080e161a6d6c13b0282046c02a808e9b4b1f74472890d122e316c3574d9d87720ad42044d7d839e023a6bccdc71131293634c895e8f8b02a43694525801e005c00c87808a37146c292450b8a9e142a39bc669072a1f122b4cc710ad21cdc522c449159d1cde34b85690d060c9c31186270046209c5228d7d104a20544108cc10bb613fc3d8881b0e2213046f146c189fe20522b4c6990ad1169e34883ed148d15a66dc86971af20de46d68da5064e380c34186230c42189c6ce8cc10bb61ec43d587ad0f5e1c4437587710efa1d9c2d285a7151a36cc2158027085a07f410384ab085e31bc6e082af1c0a030407583011b6e101c51e8533141a161c0ca8a4d00c613e42b487370d81381626d8641098a1a445398e05066608fc02a83ec9c0b08ac11c84271912050401c809b011d380e40e864b1045380627f88ce9bff37fc27984ff122537fe4a084f9122131c66388b189bfb227c6fdc4ff11312c6658c8df98c8a19244534df791c619244494b17962e192432388a09be7014c5b1813d144200cc11f4c719bee37cc6e7858d823a112455f84ef0c8216346388aaa9bef373c6f98df5823a11245fa4df3864e37aa6f8c0db0f3137be471864711ad2916522880e9bdb03ac2a787c5963e1f126e7cdcf0c8a191c4a94deb905237a6322882297570bd45d5436d86da0ddc1b188309177252c1b788ba9bcf23541bc894a9bcb23541b188ba86db22bc1b68832834306840238d2e9bc70c040608ae69bc308b40474ddf87320d62655c2ef195537761b6884a9bb7003c00b80190f29376600b8019001e1e3a49dc54d127529561758a549baf366c17f4dd1816603ea6e6c66905d6190a6d8c045009213b2660c62115ad22e602280470671193e4ad8ac112b90c9e45c83270c9e33026c0cdcd1b013306587869b1631193e32788b9064e3302688c96b0d32256a660cd7f0c9a2c644e5c69912b9193e19385011b7a0c9c6c688b9064e2c646e88379068219c40948d1108921934091864e864f22e44e5869b064e360434d8b2c864f272c34c81290046374445c86210c4e0de466083271b6227e45c28dd58d6e1eac33a8dd38bb6256a6d8ccc11a671404684c505122133064e586991a6604a44e58dd106f21a6401186230c4e34246d284c11982256a684c129139637441bc80230c46189c2828db3122e1304660c5db1b61272e45c89cb11c61a846e68cc11a11272e6e888b90c42189c1a08379139625345c286b70f562b9433a49cb917237441bc83410c46189c4b8864b12d62b944ac8c370982272a6e8c8b9158a37442808dc89ba322e46e88b190d2e36fa6e8c8b91ba21a5c48e850515893746562857d1983200c6608dcf92b2192c4b84dcd8d42372e34d8962958b372c56289769b971a5c34c89609b93253434b894a9b8f193448c4dc592ba19344514dc38572313a6e0c9470c9625026dfc96f0c9a22aa6dec89f0c9a251a6ddc9650c9a22926bdcd7b0c9d36e646b864b11b936de420864b108d36d60608d389b67246432589129b6330dc4e5cae70f6203044e54daf923213f44a94dad92da) (q (ReplayFast.packedGroup 6 0xea405688d90c22228c1de87ed11ea24a419d87d512ba257c4a78915088a1274384872d08de21944ad8ad10bea1dec42187b907322edc45f45f586760ddc204840b1b3a024c2a2c1b10d1912762ff89a113ae31621d4c0ad11b2184445183bd12be25741d488850bea27dc45f83a512b6197c24e886487531844056895d12be250c46c88a3077a1fb4494812905a60cec1d488bf0453197c1b18bb7139a1ef415e82b50e6a1c44393840b06022fec11443a9815a245430888a311b2250c17a83bd0752210c6128701020606b409d8b63020210ec5ab43a992be257446c88a3075221946d1895a8753257c338828d0fde15141d487a094af0ba406e831093ef28540458a090f4117d61c982e5142a28246b087a08453035459840ad8d4608a42fa87d501591f9e1b087db062a276c50a821b0f3d1f6e1b08d7517b1187627c887a8bdf255c2f6c4f9123908a635180ad04521f546a280f10a9e190426c8ce50cfe0c522a7c0f10a17295c5d284c51b6d096e71488408483295c5d24229815a184417a87d513ee0ef4169833b16da08a412081bb0fb61aec39689d704b613e448c8a911235096e1de833b0fb61cb44eb8e510e661df4397898b007e23c44a989551226088c2ff84ab0d1618742b182bd0d1a2542120ce290bd908a60758b050a16153c11484c51422049c03f81c5191205fc0be80531c9108a60758b050a9e290c09d863d0c8213140218053035a38143f3840b045208ec0fd872d0482096c3908a83007517b64a98841160a130c70b8e1f0bde17b46ed4b6d85ea0ddc1ba83631b4e00ec1cc8e291c3127de45084f911311f5622484c1139227840d4857908be15045bf468d8d921abc62f8b76815b02b435144ef942a022c00d44e1942a022c504879a87e3223450a808b14121e7a056cd79015a23541de8949128e0fc472983a707260e941b084ee87e302b44a489470bfe11246bc88d5077a220419d84e107e237fa277c83f0076337c0dd89f689c31f6c396899d13ae308c3458a910206156c277894087e302b441f89471292220446a8d790c2224444a284ab1a5621843468de507e102b67008d79077a2db427f80ad03761c0443d8393074a00ec32f891b1232216c48b85ff0572177c3ea40ad89fe20e41d380ac893b0ae42ef856e87e30cec16984e1077a04a41f8803b0cbe1272544c5df09562a225b6cd79077a13fc5b681bb0e0221ec50a8a0901161d6a5b6c4ff10722db4056c4ff09e637fc43d833b05a604a448d8919122e368c2ca885b0d1a00ec32f8363015a2edc4e687090e5a1edc15e82b5151e30ac61f82e11b492db65048a1501d233b418a875b03fa085c3b087811426006a380c33b1c711b66029813c893b02b4384872d1612127420480c1035a0abc0a0813b008608e40818dad10b21c5438b87230f720d1c343824116d91a36224868d0236011421d86710e020ea4213846717310ea610c83a88d1b198c27684ef0c821a3469b8dde815b0d8c32f82d3077a267439089d718460d245d88689015a144436c49bf85a626fc6c84c2b81ae30aa729ca1514121ea47058af89c13382418a4e518932125c3454e4f840e284e2ef82b914262e0a6bcc6111bf910ee2648117089213b21d4c3a900a6039c0358c89028200e40e7808f058635e421d4d7385861b7236dc2131ae5043e36d810e9c9b26b44c94e4b933a275c595885892771e9433b43f387e60e543208639098613142138357127609640074e498752121c0384e4781e2357271fc3571c7e0d721ccc50b0cc60e642a78681090a2c142618e470bda11b2723cb051c3e0fcc2a284c3084e17bc2f6800e9b230ef46c84e4583760dfc2054e4390da0da44294e4181da386a62ecc7b18ba1a1a71fc1a302b528b65168357061a03740768e3d83de1e6a5ddc0ed17751516331839901b60bcc0a98c2906ba096412983f702f605fc0368545002d38ee17981531aae005a67ac0e905ca33d2520c215148138e61bb80d51c5b28142054e2b8cbe00ea05fc0db017d2fe6172866317f228b270dc2150f3137b61bf8dec9be303544c94ded93521ca218fc03d007e0c7a018c0310879362e0738df0817f0bcc05f4d5d85ca28b205fc117017d351e3298be718f50fde0cf83f6812b0254598462780d606140bd80390a3a189a448c3bd076e224205fc4c9017d184630889631bea347e6a3895899cb20f401b84da97eb08643b446158c2225346fa8d5d12b1184630882e30d9611245fa86a30c2a278c6ff895d128624544a7886512be386c2ef8779142e193a365c2e314ae1b2c5d24a5780a6010c07883110426295c41e4ba581e204f41888d61008a084c68f842309b5077e0ef813e8d97037408a813c8c23362c71786cb12ba37d44a7861100aa245411c8e1b12be1dec3dc8bb7117e0bac04146118d9637d44a7895b12ba38bc5d2891512be1a8c70d8ce50ef61ee45db88bf120637b43088a030f4118460778c890c2137b61cb86631bd92e964a189151bea2d5e27a894e8d971b2c6fa8d448d9738bc365805300aa11245fa8e39047208ec5ab8115023204cc047883d1a3618f43208d6b084d2d5e515833705de2d5a365c6cb1c5e38e46fa86150d462e9408a81191c5a13e448c891b19ca1844715875a9c5b18544a98e1712aa38b4308c5ff0b2a03bc10c814103be027c04d8b710072) (ReplayFast.packedGroup 6 0x285c3ab877d014a10044b4893907e222ac2ca82a115822dcc1b0897d116617442ee831b0442231c3678a8309721162200cb8f0f6e26940a4814f02ca07aa057c9530d3a02ba1fdc0030d56208c412869d104e052441042a185723152017c0030d5600bc34e8917123624740a48918815f255c4a8814912a900be01786ab0d3a163405784f512ad02be1508003015e13d44a840af829202ba1a5c0db06950d0e329814f02ca211c4348c590c2107be1fc868303de0a8627a895284c310bc2ed8c0f1b0907be171811d1c4207bc5158e26848f177c5d741ef85c604747108abf1c5e28ac07680dd084d07b648b883919d205a442d41498bb605220f5c84510ce05a610b861082cb0df42c1414f86fe270a0a4c65309ce10142b740fd89ea246a057c4f512a9029620e84210b61017e68085db080a139a017c6ab00be202401783791046209427385db1041017e18b80030d560bd41a188250e3a208c0178817102234943298b8f09ce1edc2f085d3134a1d1402cc52b0ced000e35583bd0006016434e88aa80b3000c1db803b075e0bac02c86ab066a1a7408e805b92ae13d448e40598d5600be34e882680070fec1ff83bd000622a44538cf91149000e0018059076e00ec17583af07fe1aac0178335066604540f6805b0066043202dc01b00b61e02017c3af076e1aac01d82eb014a04341db803b05d60ebc19a8119022a0ccc45c83ff0d06017c098867101ce00bc55182a1011e02bc0f982cb05162cf425885f0815f11ac3358b48814b0edc01d82eb075e1aac08683af076e00ec17583350232045408e88b90ca619c41fd83ff09960fe409880a5075a04040178a4706622cf425180af01fa2594637896c81fb13d448b8d01123502be6c48a00814b0edc01d82eb075e0cd408a83ff0d06039c02fc7590036309402dcd010f1d01661ff83b7101a0bac41288231a022082001c3bd075e000c02c8891101622ac17283930cc628b202cc00310a609941db83af0d560b8c02c805b00be28246238a0911720b8c5e7803301d2084c3cf846908ce198c678835702b60224130405f875e22e41db830b00be311c08a8339046208b4373405f861622e41c9821304361c6c3cf405b901a209c6ae83930cc633c40198357016a07bc3ce405980060edc1d7805905c600ec4e98b91172e0e4c199811501da08ac3cf4059901a0ab4413400390a60fec1ff83bd0d56194c07e800311221f3c44d8895015e07f436d88a5014a037451885e90f622874382805904de016c417839103a62faa02dc65307820efc29c805d00be016c5d386a90b32091c0f589ed09721e4a057c3fb0802224417283110ca60ef44488cf5105e14e433b87b10dd6225444d87cf07820efc34180c101da03740b281690f36017402f805b03c62e9c35484bb029202bc4f687930b2e35ba001c3af076e000c59b803a800703f41d786ab00060c2c0a7471b822a0ce452982310dcf270409b46d784361e320a7c2e30219000e17180fd0ce2214c13283f900060eac074831080070e44001410d917232da001c0fd0ca6214c17a83fb08020f041de83b7075e274c5cb811d01822de429c867706861e943d8871d0e361c7c4eb86eb0dce1b5c5e3816902ca016c5d3804100061fa4086814e96f30fec42485e309ce211a500c95509ce254a07eca0103fa0fec32983b7101a132c42980fd0722201429c86770f561dc4412881517062082500c3fb0ca60edc40684cb10a603f41c888050a7219dc3d886eb0a720ef440588170f7e0bd41fd8401172e03040b4805b174e1c7c1a140fd876e20341de880b075e280417289d3179e0ccc0598033174a03f2459c3931c45214e1de83b716f2319c4298891071e2142429c3b7075e31ec4298217172e03744594cb7948e01540ed8140916722e407688b30456288c08c81331c3931ee1d7838f13a6047443184f510b5319e406838f100d2de61de8b7918be2244610885098bf0b8c1868a0918b3085c109821b0ec12de61db8b78966f0b9459b830c8d571a0c1fc86aa9733212c68b8315142a2e6442542ad85ca0ab2615c3bd115530161c88d508fb70d841be837f0fb630145ec4c25875e35bc6868780980b0c340198bdb984228546024ba587222f3c5c881ed17a12e66079879e920f241c21b4b778436084c00d4b6d81c203cc00d4b57942a0c54187821b042e0ba43b049e385c6278a582c5e118f516ce14c85b295f3332c46e4aa9901e0bd458a4a918a7237b24e8c98b14f20c042958bda8e170de432980cf06822a7c38586b7037a1eac3948be718fa1f4a096c12d1325234e05686ab1a86206a355c6ab015a234c40f46ab8a0202b436043058c5a0c12056c0ad0d4518460748cb68beb0dfc3ed80e9109916be4d985e91a99024e0128859014e024a2a8c1fd0b59139650a8a0919f62be43b4428f81ba03b43b440ad815a258c14787d51a3d0a3e056896315722532049c33b0812102c41b8093051e1aaa056c0ad0d450e6619d8653077a26744eb839910b2139459043a98a72210a0c6c33b0ca60b4c3c18379077a36641cc87090e5a1e946ca8993031a18343948025019214ac29a86ef155207943a687190aa10e6616983bd133a275c4de85af0aa106361de840b1c22062c0c689d1184502b6056861107520e6444287d50a9e1fbc0788d2105d20b9c63387a08733))) (q (q (ReplayFast.packedGroup 6 0x1fc447c888705aa016c41d8bdd036606f438486b70e42275c3d583490d0e2c842888d4680b724b43f8857d014a259200fc003003e016c4468bdd0e12275c5db896e80b7017c1f8401f80061aac2be801f0ffa24e444680a512dd007e1db865f00061aac2be85db00be19d43d287b10e42275c39a871116421024205818f057a22244d582d5019203541a481c30a22053437286ec800300bc00186ab068a016c4b487f111f224b4443814f0002259406783790ca617fc5c787bd0f6e1cd44d28a790812007c205400186f224b447c87f10afa0ef40008964829f0de4329892d0fe2000c355857d104225941108b8f0f7a1edc39a8719134a1024205814f057a0ad4598818b184607bc45242218d561a0c6b781ef8b1a254427a891680b7016c613805b03de08841f8c5db0ca6000c54587a50f62275c39a8711178e0fec3438b210816180c0c783f087f70efc1e083f18fea23f44448a9f170a082c101831b91d6321425d846283df176c329859500be0de40f78d870f6e285c4d285a5099e19ca0f7c379077a0ff443882eb1a01016e00186ab07f207bc3fe89051272209c446896f1b5221b402d8149126e0c6c425414984fe36f40e983950282014c0a4879e8637035417087510f7a2e3c316862b0cb6197418086b70e62102420582bd056a06c44f684330a6e134a170c7350e22102420582bd056a151202dc6ab077a22ac2c6805a83df1aac08781ef04430de444441ef8ca6176c54587a513ae2f1c3d5874f00061aac2be88230fea22240f78453077a229c2c6895309ea24620f7c5390f06035431984d3085e2462087c05f06c20de41bf8a3f101220b413f81d306960504125805308b21e5a02fc5ff0bb6194c5458afb19f2302c3d282bd056a124c4d089d716ea1a1c01f81e5077a017a069c6f9044900be001802f021e25cc4b3822100760edc06981ef10922fb450a8b6d16ad08864b38c2110d607be4b6831b1235043e0178003021e00ec0f7896917b225941db80d3125a23e43f883f9176e27343de87b719b61cd44d284b9096222920f7c003124e07b601d865f0bfe2edc3de87b70f761cd44d2877d15860a840f5886d1096085c1d18b9883d7176c5ec8674821f249c1728c210bfe08840b08c050722031c6768bda805f000c2c1803b0cbe0edc01789730ff224d44b3882517b2246c4b6831b10d6085c308884917fa14e43d287b11bda275c39a81b90362181c4c48408805f043c4b2810f076e197c17a80030d5615f4411891912de24c43fa88fd03de0fec2ed859715160ad40178452821f2edc3db89a5021e25a4410816517fa07aa087cbb70f761d5c3db89a50bfe197c00186ab0b2a2dcc170803f0b32043c48e8bfd03d9043e32f8bb70f6e26942cc87bb0eae1afc24a877d0bfe0a842ca8a170f7a1c6439a83b705ea10bc2958ac10b52176c0fe886d07e2255c30883610b1a212c4e6840b11560ad40d88609021e37122ccc8271a4a2b5a2c1c2e51842160c67a859912e6246c4b3896d063621aa2ccc3f90442211c4b7891912ca33741bf85db03de165a110c221123a245c42d87db057233e2110c2211096211418d882a8b2f25bc15588a6844317fc1108969018e219a110c5ff044221b4329814f0bb631422c1c827102a2084403831b104515be38c8ade8a572e3c4ea8ad089ef392c38444ef8ca6217c33b86310f561dc42d444e7843a2c2a25dc1b3178110861a381e9044d106e20d84210b4912e642283a317222f3c10e821519e5114e32987a50f62275c39a8687164210242058603031e0af4598424b84fe06140bf806b02a61e5a0a4c15308b205fa088c66d1851007e5f3852b056a06cc08840018ca60efc1e08001057a2e9c3688763003e2eb430687a513ae13dc21b8bb482232eb415e86c90dfa0ae45e687450f4a1ec42cd85c30e22092c16b8b84803f033c29584b916b100061e083bf019e17fc329800108a614d42f08a790c3613dc3db84a9120e2ed2000c3c1077e1c2c06784bb037a10443978731134a052453c86e118fa000400f852b0d5a13dc088812e89770f041df870b0bfe194c5d384b91902174c60844b9819e14ac33b87b10f561c443a78b8514e2009c47544b18ca62f9c1de8a931b3a102c33b8c7d057a06cc3e944598a7e152420ece3b0cd6005a1fdc37f17b208a667a88468293269463e89d081a706dc54840c786fa341a052c2d5076e08a202fc5fd0449000e0018341194e1aac34e83f900062bc417180a51232246c48e805f122d02962818002805f176c217814f0a720dfc3d582610e9e1dc42d2862f0b32134c06980c707de1aa46e28c2e80070fec0178003014a10040a48889080b0cec453440191160cec4544149800600bc1fd80a506860524057869d0d550d0e443833b114902be446833b1155029605289191236029435583430d3a2472052c6ab014a13d405743438ca61002052c4490d5610ec34e80a512de25b44b286530bb610bc1a187a50f56275c3a787710d1216b42d2855b03fa18bc6648311018203a42698539108d0296355869d0876029427788a912e6259c3298595063621ac5f68c21029e00ec3d282db13ae26f434484b516bd0c6e67485e918a10296355869d05ea17fc05286530cbe25a41f8803b1166088615085df0f221e22052c5ff0d561a7417a8b8f0f7a1edc3dd87b90e4e) (ReplayFast.packedGroup 6 0x25144a486530bb6017c44f8d29077a03f44308217184233fc01d81ed03d60aac22687a5056a108202fc0011296252417187db00be251a02dc031087a1214142404d806e108a001c3f90d06091c2e2810f064e02b4001804d0d3a25a2026c003048e1714356810f064e1a0c1fc80ad009a1a74057896f009a22ac16983270d060fe405689731b4621b402d8973099603ac2a3814913ce1c1c01d84b5123a197c31a405b92e617fc1de87fd120a24e442582e10efe1ef435f868b0886156c4e4895715a22472026c3270d060fe4056858d1c5e1a7448e895712de25cc5688da90ef621b43dc8bb70076346c48189c1022631c43cf4003848e1714356810f064e0de432980030fe223e4496896512ce013445283930686016c5c787bd0e6a1c4438c840b1b2a103c0c58092809b2594193868307f202b44b385ff125a23e43298379062e163448b8951088a031c433804d171e12742db87bd0f761e9410f87270eae18343948c7d0b62178429386310b3a2714041803b06920d1c287829301a61d1a041c90301062dc43c0404d8d060ebc1db875900760bac08680ef1849000e12385c50d5a043c193868307f202b42be816312da01342028002809b1ab42e283270d060fe4056896d0bb618343d587710e821e944eb88fd12621fd42c6891912a601341d783b70eb200ec175810d01be03bc3c74163864e0de402f81e9115210041de801f12aa0e64384872d0f4a264c2058729018206b40b1852709be04ec4248031142205f20f4c3270d060fe4056837900be1fe448089350ca615f426583170b1a38bc48d8955094a138c01d81e90c1a1ca42eb85e70a4e1594424853d03a603ac719850909be2ab4018817c8acb0de432981e90e52149c30685e70bae28c416a8595064e32543a386f90aca1db46a5856704061bbc20f814716d21d322b3c76d0e12326c59145658e4226844eb83470972181c68141e985aa165419387a50f561c844d089d7137a1dc41a384b90c0e12fc6a581e90d4d138e193868307f202b41bc805f094a38bc68d89c10226138c518886b120631c400d44e3888a165432987a50f5626844eb8771097216c43038b21043e18142b38565010602445d4842d0cb512961d783b70eb223141758335021a0454227c0ef003501363298379064e2c8434384a50ace15943018613057a1744357842d0d7a3614105804d09c6113a087c3f90d06221c37280ad021e1a7444646e58c8a2222087c6711112222c322805f021e30ea356c5c50dca1ab2370c32700021b82372c32700022514193800107f21a0c056869d1bce252c4a386e18db62522356c2470bfa22022e2c2471012171441383270002206c34186ac8b8b1b84410401f8ca60de4260801f0b8a149c49d46e190120de4370401f8ca60de419384c114ba030400f461581c603d43ce458f8a9a150c20e42478dca1854123868307f2163c58c80ac8b1f03c42a7864109b233042c7814087271a0c1de8d6f0db6229a156c2ad1855091e2fe86e50c2a0fe444f83bd1ca60d844a48945128e1b6c4a58393074a00ec4308cdf048d1ab634e881f0faa1ab440e46158dca17f41fc86e70d961a0c4a5869d128e191430a46e785c617f437287db0d96251c4a486db12891b962fe86831036205437288270d3a207c3ea8c328dcb349441086e1904a208c36dc64500bd1aee07c80e50f391ab627c88148d5717fc063465d808200fc2da465b8bce1692325c957023a209a07fc153069a03fc01989ae8b97172c0fc85a0884312ec4ce87210df21082156c3af077a224467882e50cc60e4c1568d5d06ae00cc05a8e3c8c8f003c00c8bca8c4b30a43c7461b930206122fec0010c8a249c0008683163200042fe86830c36191c32286248c3717f4000868307f2186a312c69d1bea254a30dcb191b9e163435145fd9bd200022e9c62d0645108616d865f0842225a17ec0d506ee264a049c2fd012512de25b85d285c30ddc17045c58676171213dc45f04f516be19d85ae8bbb0e0c64940a586fa0292041c2eb0105160e1a0858281270bec04945d38c4a2f822e8ce5118b917161938d9084f701fc13d45c385da35aa2dbc6450b6d16be19386ba8b5b0d0457440a586fe029204ac4930129092e1ca824a893b191424e45a9870616ba1ccc647073116661ca8b448b2f00246f940838d22020a2c1c3771b05151613f8d668a6f0c9c47945118012380a27bc0131c39133e1938c4a899b0bac53a44b98c962b6a258c38f148110761ca841c88c70e74601445983b22d32229c0451831103e193885887fb0c9c41b434b81d20d2a1fdc3f91b7d0fc61cf8a1486370e6c46542d785ce3272018c487006108861718be483df18b418041c380aa08fa064c0c903730b64180418f808a0484047418d857a05960dc8410829f0b5c18d414d837a0af420740a587f20da40528dbe81fb0df415c87a702c9033e17287da814b20c40b48e4280b70ef43298379171e1ecc4c9402f8b8a1682000c6ab0d3a000200fc3bd09ee264a001c6530bb618343d289d7178e1ec41bc87f511fa229c1de82e108a50006017800112e6222c48789670d5620944b685950006007c45440038d560de43298901126a1fe4001857d031a12dc4aa89bf0e121e944c984cd0e51007e2c680fd12a9000601780030d560fe40008dbf0076197c1db801f12d2)) (q (ReplayFast.packedGroup 6 0x13be32b865509dd14262f18a5e89df27b45e68bee89c70004281891e84c70034539818f0596014424d848108c2098a258c4f30f2912b610d8b96894b14844fa443d872230a43ac8ced1795082610485aa85bf14d42dc40598cae0162122c2df048a2a0a210c66b1aad0f8e69f806d08390f8672183c186fa29a21dfc2d5189a26aa1dec27f0f1d0ede35488eb03fe2a6a1c9c01100121e72000c39300021a0c34e87d50006000434e810c8727000c1db83930bfa349a1dbc69d00010e4e2fe891085b30ae4103858283df0b940f742ab8bd617643a5410f81ee043a149c207010507be1c889ba83db1acc0bd41e990f61414442410d80be04320a7c4fb122505362cd85b0825f0fe457840af864e234a00fc37d10a10006001801f0002012e48e850512c1000600f80af12d20bd4000800303d2082c101804b00760fec32f83b70ffa241449c834103da25bc3de89730e6a1c444e6814d179226da025c01f015e25a400081e9040e21b4001804b025e22ac16987ff06820fe40a7884b0a8e0a4c13f839501fa1314260879f12ae03d40358adf030a26740d68ad2829f0d040db80cb06ee38b2097c7fd120a24e41a083f9025e24dc4258973036e032c170840b0f7a1cbc0f6898b03dd012e0f4820710da082c3fe890512721ffc001834107f20ebc1de83c1077e012c455893710960bac065896f066625cc10f8cbd0efe1cd4388814f060107a6001834103d200ec1db865f151e1c244eb81ed92de2e3c4b941e98ffe0d041fc82d911560ef416981e910960a4c6ca8709133a2b7c4ab84c112e60a340f642938a8e1ffc1b0893f052609fc0f684c50f3e03d410c806b055606120f4c3bd06ee07a216cc34107f20bac4b789731b5221b409789371096032c0f48307075e1c2419989a10497087c65e40fd81fa1362097c5470ffe0a4c13f839507c60f840f68981011e1314033879f018f03d40c2404b875e0edc149803a803f000c0578341064e0bd400081290d060fe4329824b0982007c6d8804b114a1a8c4b2844912ce27844e485ff023e156c2c480c70d0a2974632892f10ce1ef406080fb08461c4413f89ab0075012e000824b000604a40f5800104961a0c44e8001015e092c260800306820e4c00080af0496012c2608653064e04bc344855b029311244e4412f840e194c1bc800306821ef43db87350e2226945a38a070c1a06dc16a85db029200ea025c0030d060edc01d889d06f210f417583af0982194c1a083270726082c101812f009612545e387bb0eae0ccc6b18930825f1084480404b868213041c982030416081c02584210291012e1a084c10726080c105804b084225b2025c0cb036e0d042608393040e0efc1e083790db611243fc89e102060b6439786df082204bc025898885b3080c105820706f20b621c9c379072625b42ca8a290a4e13bc394842b19061ec224ec42b18c90e662938a2884970e64125444d898a20f21ccc0af06f20e6421ec9190db6246a1ccc379073213f400142d993162694180860d0bae325416c86ee88430efc1e0865306f20d0419385db0db618343d287b10f56275c3888771178e106c20287f51909101615e84ad18dd0e664a986db12a90e4e1bc85db0c1a365c6eb414990d621242a3814885270fcc149434381c603d43d04149872a09fc0a48639098a29ac00d800901ea01ac30d41e9868206dc0658a350815052626c892f01c6006a057c001000604a4057888d029207a40f542ad93ae267432f8b2b0c1107a626089690d060fe4171889d116225cc42581b7055a36dc22480f901ca25bc4e4879f0bfe156c2c48a1504261d641158c65075e00c421e868b090a1ef43dd87350efa103415082af10da22cc0f48284855b0d841bd8b9113b634ec4364149815e24744b4888d00060fe44ab814911563454156897312de111435f852b0efe18b42b74149815e22344ab891d12d2000400181290d060fe40a4896f088a17fc35f89a10ef61e1c3dc82a1176e1d4c43640cf93b603e43cf40af8002000c094868307f202bc44387f304961304351844912ca259c4f089c9024604842c48c65048e033c3ac822b09ee30841fa8081146d092e001891709fa2542067c6ab10cd02be000868307f202bc1b0836906fe00ec0678a3f105a1a8c13f87cd0a8e07b426283f30f2e03d410c806b04960aae0c18a210d650a4e13f81ec848f24bc66741ed8a8e279c07ec4d7125e038c21140af8002000c07e80af025207ae2248122815f000c6d780af00050436086891282c70e8c5ab40af8db6246c36d80ae81fb000400180fd02c5043627d891481fb1a0c07e889d0982112444489e113920b8c4b6811f0ab636dc2c485db01f23194545878f08561e943d5875913ae1dc41d785a50c462c8207ec4c10d06191436d844910fe222c08681b701f9043622489c90ab6278408f868310fe13041fc82e30b122ddc6db8c65125e043421e8759045612141d78b210f7a1edc39a89a5081a28c4157886b0962016c0f4c1f90b85058e00080031b5e000c094868307f21b6c0a4c88b05c638bc56c810d021f34846db410d81f2039400d40fd911622c442440af89fa255202fc50509fa253a000c3f900be0c9c000894b128a379c370894681270c5418682e717fd020e2f48c9680bf017c32285fd128d017e00183f9000222043f289211296) (ReplayFast.packedGroup 6 0x2ed410f8443075e156c67141e9845613da0cecd590279063e1f088e110aa0dc44574125833a0492090c6950d3215da086c01503f212941af404b8d2e007e34c810d03d20edc15b81630d32012c22489c90d261d644f0811f098200ec34c801f04ca0fe40948121031e07fc104826e83ff149c299892f0f19063e5d0884311ea24a43f681ff12bd048622489c90d261d644f084c11b621a6407e852704de030467284db107a00c4016812102f2098c1968b71047e0b0c0c743b7856e058c34c801f021a0f943ac8a550d3213046e684530b422d4c4f542d98c8218f4592424f8a8631fa102c39500d600e447d8259050107fe0ff80cb040908260658505107107a615b81630d32043434c84c11b6211244e4868f0d261d6416c81e882c7093c15b415f84ca058a090c06b076e1a64104815f011204842e3823706710ede1778b668733085c5cb431f8bb6251215bc4e30d32350a14ac3b10bcd082604082cb0b8d08161bc89ab076a09bc35a86b70a7614b429541ff85aa19641bc840b0e5a1cbc390898b134a0d1c1a489ab151e2bfc33a81e70b7602a428780cd0ddd04ae1d88b13134e391200fc01f0d320c7c102810d08921a6434b8683098227246d8868f0d261d6416c85c904120a5409581ff056e3442104c69712e62934435888b1672082216cc2e31b1a36da15bc2d9110907fe1bd82b91b861ccc3be82b712d2177c0ff42b786f60ada14ac29510850c7e00f868309c6218441f837b13f237244a482b78a660ac2137caff135a26aa102c697003e08141378295056e21b41bd8dc30e661df448e8a8912d10ade1bf8533021e0ac62f18d52852b212c415837d0bc60ae46e187330efa156441c426f8c06093e34c81290892048c08642059a622932096c40b0e5a1cbc4ce89a5186e174c33a401f8d2e007c34c812b90ca043e282885a803f007c59c8d9f12e5007e096812b003e28fc08782091b861ccc3be82b903fe187c10284ab122d08264b989671962081c260896d0bd616541cc8af4821f21ec44588871b8630c4544401f803e04b41718565021d04ae00f812d0d322584533895b149a23d449487ed0572082444282071b3604aa104c6990fde0b8c08741ff8ab22472096c4e31296007c271894506fa0fe44a48cdf0d32250c10287431102196421e803a8257081c2f4837d0bba16b43d887350e0a1044636826f052a12ea082c37d0bc60ae46e187430e5e18b432b898b134a0c0406681fe803f1a5c0958105003e2144096820910e107fe62986750cfa18b429881fe841322ac428801f114a22a4102c5e91b860ae43978743131618b44d941ff8e8e0c0406183b6825b138c45588a90bfa178c15c8c430e85041609581bf08e628fc082884f03fe102c2f3872f131604b20ffc10510da04ac239884f147e219c10283bb0772138c430885d10ae1f1c43585db04121cbc23281ff0f621c444c98d95019a17da104c98b134a264c6da867c840b13ec43141ff989e11941604105825611cc51f8105111a25a41038d950d6e1cc46e18972820b06fc127840b0e5a1cbc4ce898b134a07fc082820505a6363c4d98950840b221c44185e90b050416397872d133a262c082812d081d04162608db10e5e2694629872d133a0c7c50b887d10ee221c2f4888b0cfa30dc33a85270a6214a42db862918ca03f43a581050856078c10486b083ff06fc205872d133a0c7c397898b09c624844768881081e2bbc102810703fe0adc1588606849f13bc23b812908de149c127447789f6249447888830fd211da237c46f0bb231dc39745d99116240449a87f908ed11be6e18c4f1116240449a87f908dd13be27189210fca23b4440847788de0812239c1bf09c611cc23b886d0bfa2f64205803b10d61cbc32c89a515ae219a23bcd4109c611cc0df837d08161cbc4d285fd0076196459c867488e70ec4155c5fd007508161be81bf189e1cbc4c589a515de264c62981ff040a030c35486b108ee195c15589910a622792237c3bb07720df415b82c1135a1832127c4c109b21124634412b88e61a0c095803b1afe1a644b0886514f62932095c683158a1a0c6bf84e30bfa28fc095869910c904ae27185fd068a1a64442824f149a1764237812b1409093e3f6892911ea06f40d983b908061b2437e860d0e1e1adc38187310f56093c52644798bd209c61038cc2849f314c2f1867d0cea13bc23c827104e6079c127460d95de07fc303caef040a32122ecc5d908dd16ae21585aa8c0b081c687447388e600ec526869912c2228c53d886488e7293434184e30bfa35fc51f869912c2221447a89290fda21942f182b913ca10443978733131626943be8aef132631f433a81ff040a030c32b899108e6187a301c68309c627e22fec39105ca293c0498ac71c1517ae4b989671672081c6eb45e7881617664cf840e8b3b082c62d44e38b3a138a2e8c0f301c21da22e4c5c91bc6213a2e4c37b06ea20b22e2c183013605fa00fc01f1155170e0fe8a12891f0e9c24745b98bb6193c48a45b78e5a1cbc4ce89a5064618b456b459d8d3223a22cdc865122a256c1038abc877f19641df443d85c61a4433483e5087916361f283328b072c7456f456f935219d22b3c2e31309159617186908a7b22fc1d888a28a6b0ec445542a58b920a9430741e188da005c323415f83c2057a295c7ab1799))))) (q (q (q (ReplayFast.packedGroup 6 0x2d407d860312de14cc1c2878f018225b44b2805d1112176c33e87b10e22264c30342cf81de00d441182c598ca13ec4a940b580ba037c41180b504d7237416785f6816b098c42380df104602cc05a82f301820e2c162897104d61a7c4b7426b80ba2c54444838516221ec438889931492229a131c0f501c60ef2120c27f07421fdc2c7854d0a861e3c6ec806b060908a616a836f05fd07c61c683cf173907be033806b00da289c3c7860d185105c648582b704a605b4143416789fe251a02ec05d11ba00044b8816708f6251a0b3c05d11ba00044b8869709520b940b384c502e2090441141718452017446e8001003e25c20b3c96f02e212a4172805d11ba00044b886690c86172c114816703de211c29989ca83df12a4172805d11ba00044b886690c861fdc30d839103de13741ae81f102a60132114c64700ba237433187f7025e1ac4411416780ba237400089711396259435685e900ba23741be84a905ca00044b886690c86172c2c9867d0f621eac39a86eb0ee208a41d7835706be0e440a18847147a06ec0b38263018209ac2d584dc845312a402e88dd1c8a2adc11446ad90d23084254417180ba23740008971139612a4172805d11ba00044b886690c861fdc2be817103e21ab407885ea8d5b12a4172831082e30b9433486430b9616844f5839103de0d740a9804d02e108a611488228c8f017446e84a9000225c42f582e50cd2130432180f10d3233d4723831114ba27ac4cd44a980ba237433187f7118600044b884a90c8e25bc1b486590d5a03c434c895d12ca25b456b87af0ece112469089190d62330427484d9095605042ad8527035a161a358c0f11a42114a356c05d11ba00042f589708c8f017446e80011b4112a64a3805d11ba00044b8847b8d32191c4ae44378cae14a433942978056028a124c65f13e1022e1b88b9e80bb091402e896d01160e6c434839f12de0e7442383891186198c45383c30d4225742f383df14b1017602e82458d3625c202ec95301160e6c434839f12de25b41c488c30cc6229c1ce884706c237e41e1805d0bce1e944eb8b210ab60524345405d926223f43fa83c30bc6196416d8a8b13e6184c3d287b10f5e05140a3814b0e42275c38284371506091414b875d0ebe1d8c12486b10e8a0d6c02e853b057612a423d802704e5022e60386ad1046282450a808b0f1d1ab649189db142a1e3c355c21b0d4703e418a46638cc61a064ae86a10d321a02331c6630d17191c4a3468192e2000446e46638d96196e411864f8a0a2462323c4ff123118d60dd8377082118c6176822b0386169a311c11505de04e42d3461b81ee03a44a384e31045184e1a489c70ce9031e03580c68c230e5415b81808c1b19b43358dd88c0f240c45346038d3e1a742fec697015917de000804b12e117ae1db88228373176c2d240c3818606e22b6cbab127e09fc6c5839504fe06140bf806b02a61e62264c327098e13a42b685710159045e264811709d9179e29983e08bbb0f6c4ec4453907a136c00584528bb329641c287b7134a2c422e9c3f912921a6c66a8d690b8e2554260844913c213a408d85c9983615e22e3c4f9123516ee25f84bd083e32bc32d45b78972268c66145ad852e009454183490d0e17040f380a90dfd160e14b80250786182444b8a830d0e029c0f28b7c8acb0ba40728db688db05941dd830682cb31f464a8bd313da2f340b2434186760b4c32c8aa715ae1e943d887210e6a0b845fd836b081504260848b4b1bb904264468373105900661a0804a802f0424267400f88da006400780170846109c26b454b9bae26643188af28a572aac3208abe8a07186430f85ff09563602277c65f17e512ee08e8a54815f1a7434b80ae84ef0d6413b835e88ef141440744738a06203a237c2e71471110e1c88832887b310433d438791be236c22188e1070e10f446a80f10fb2176c46e85951a45114e016819c888710f446a80f10d2e1a74221443d887a114c34e88e088a7236c467843d0d32238c1c38cd50bb62f5c3d587711582237221ec43d119d110e0568def1bee0b8c710443d89fe23621c3c361070e282421e88af06e620cc308821d1c350e1e42a8671070e063c67a8832887b0b941c7830f061a282472043e18bc60e1c33e43b982520ede011804a86db09fc403432185b61c9c38c8321068e087c7124195878e0d240ca868886d70af415a8b30829b17ec0a64307992a102420581b117990c1612c8157050d0ade1ca890b04a635da131c1bb06f6104212fc25f06ad0826000894d09c620a20ffc20906c207f446d81ff0d32237446f88e30d3a2bec47041ff83fe21d415b821104120c9c46c826301d602b434b83ac84c70adc108885511b608241b081ff10ea03040fe826311c62aa418242638046098a182c3070e1e265457c88de856f07fc01987990166037c05b8263195a08cc19b426384120d840ff8875018207f4183870f0d6e26543d5826311c2236c46f85db1549098e13188ce852f0f141a382970d0d082646f81ff10ea07f410488cf0182236c46e826311c20a362ed8d0f1b360c12131c69d0d2e23643ea8d2c841307fc43a8033041221541b58383070222bc41980e3051a1e62104c1ff10ea00cc1088799016a02dc071893706da198c1ae827d0d0215042a587c883ff039470641f99342275c65e86bf171e) (q (ReplayFast.packedGroup 6 0x4745b14047863e2522022c009072a11fc244806b02a205bc4c3897b0516260c129835306a209ec047404380860004025876880870024021879f07f2109c214833f196a088400086610ed1010e09480010ed2008c3388001003e1da2009c3851325004656484ec8013004c004801100921e840438799008e1f043ef804309fe1ea2021c08500fa010c0228a4303bd011e0098009002200043b48047062e058a043c7df0092021c3f580130012004427c87a0810f1a6c58d80498026002400886a10f32000434c8768808f012434f804680931f4402486831c5d0126009800900221da434b80478ffe021c3ec81ef0f9a01243f580130012004402387a909e61a843f740478fb21f44022804706720f6c40183af0086004c00480110d421e842ec878d148613ec1c940878026002400880010ed2021c1c983f900921f4402389e905c61b0c00f40878ffe070c1b486590026002400880010ed21a643d080870f5a1df401587fb0fe6011c0218d0f0bb607f411f82af0c3e12ac3ef4087810e021403e8043002600240228011162609ac3c68a4313fd01263ff87d10092011c0098009002207b43d481670f32138c29587c082cf00243e88047008a059c3e08cab066d059e0f787d1008e004c00480450022059c19c83db0d42200c58a87a082cf004c008800903da1ea40e181ef0f9a0dbc19387d10092011c0228bdd0e12275c19b83390c820ebc1ed816709e107be3e8800904421a420e1c7d1010e021403e81c3165d07b6024804513c1070e0228047093d059e600880281371dcc56b40998e42275c38889ab0b5a0bfa045c01505e212941ac405d8cb2022a015c6810056026c48c81671232112427c802b00ba22240e188a70676237434d80990afa254c4e489e1023622da0e1c91902ce35ec0f641058cbe160a05ac65f0b5900ae02e802b12de193c411857d016900ae48c84ff128e25b404c864f1046017444485270056230c13780c115fe246425584490f5e1d9c08284d5198205040d685870ab607ba082c4db098207b2015c91912da04140e180990a4e00ac43485e30cfa1eb43be864f1046059c4b681f311ba2a244b241f38132150c2be869b03e632440d4857883870264293802b12da21a42f1867d0f621cd4338857d108e15540e1869b03e6112428b8579035227842ba41f3889224640f7c9c903db13e44a941c392da017444488dd19ba18d2082c1c300ba2224193864f104615f408280ad0cd223744b6802b0132149c49888fd0fee1fd4122805300aa229c5328919095625942ed867d15c21ec40f682bd056a1cd43888847187e1a320f6c39504fe18920e1c10503da017444483270c9e208c2be80ad11ba25b401580990a4e25942ed867d0f4a1ec43d6899d0e6a1c443be84650386082c48c84ab15c2185c15782b50bf208fc10f81ef0602030427c813d12a6040c08e8325114d07be334805d111224c447e87f505a623ac45386af07ca12ec36681870a2e04820e1c05d111225b401581c283db25b402e8889005607ba082c96d00ba2224338802b0c9e208c0f6810503df07f44b281c38bb6152a082c2c9071602642be87f705160414141848b0aae094c306851d080e2a7447f87a30386289a0f6c38b0c9e208c33880990afa12240f9810513d617c2082c2c90716074422d810503de07b20f9c099091215f43fb827d043208442f881590f1e10744f5402b8c9e208c04c805d11121fdc1b082c512de2e6c1c2836f070607cc42388c310d2074413f81ef02f637ac28e8153130e1e3c01584891bb20964542402b8fee261c0f780990afa0904143828b0aa6094c015847f0146023a162c64f104615f402e80b591120c9c05a41ef84fe1fdc0f7426b8a5e28ba122c055048a0bbc2d340999232026427f84f91031098e10c8d72848b1fdc02980550f1e0fb43ac416b82d60ada04cc0990d1507ce02e888906de0e0c1c288c310d2211c082c0db01ce0ef204cc65b1b56026205ac69f0bf9026604c88c3016a2374075869b108e25c434f896f16261e944eb895300ba22241938d7b0892229c4e4855b049102d64a980c100ba222400089710bd603ac42380b50676291445340b580ba222458486b70e622f546bd83b1114d026e411805d0169026604d882300ba026405acb15004625c204cc245114e0174444809910d202d44b7896d0136208c49888fd0fea041446e8a49016607cc1c680fb006a0b120f9ca49016634bc1e782eb04c61e3c07a8035154631940f980bb1601098e1e78758848b0174444809910d202d44b7838312da178c04d8823018224c447e87f5067a264c08286b711ba1eac5458244816b026c411805d0d3e09aa04dc09910d203044b6805d111203ac42380b504c6229c167809b12dd0b3e1c08e4d0bcd026e02e8889114e0b4c2be83270d2e026c056426381de037c3c7857d00ba098c44440b581de037c3c780eb013203042be805d111202d4453826385e20c9c115858d1a5e02b205ac05d11120cec16988dd013721a402e8889108e25b434f896f0bce1ec43888d1d12c9026602e8889064e098c42382cf016a1e3c07d8257060a12a44b783851206229c19d82d311ba0e2c34d82c904222c9c4b8848d013602645888a6111fe04fc3d2821f075e040c4ce832889530174444847b864e180a182c263108e01744448327059e) (ReplayFast.packedGroup 6 0x2fc11f821f021908be00f8641099e168c573410d8b2a007c2ed892911ea1fb463e8c9517a619d433e89910c5a149c06283010e121c3c4d08995097206e424e894e817f0edc40f805500960d04442832707f202b400f837912be256c2ed854b03fa0c0c165823f043e020448a802b0892210c0018669125223d43f687a50f62268417084b9075e253c25089c909e210ec3d1822f021a2a82025c341110a007c4af89430b9202fc421804b0f561dc42dc895a817f0edc40f80030606007c338827f072a383c48a835f129e02fc3d082190a79172600f8dd312bd14f6029806b0c4e35cc21343418006308418140a5822a2952001c0030a7a228c45f8295110a007c1db881f0ce2029449488f50fda257c1a0895a89a3196455386130ade06241b543418bb60d02001c003076e207c00f8295110a22fc32c8671014a2c2435b87ab09a2256a001c3b7103e00ac001896312be22fc14a888505aa007c19386590ce2029449487ed089224544ad8acf09a2343c2ca894f0f4a1eac0128203088a26844de8771029a16ea2dbc0f1062116b655782848b570bbc3f144d1803e2b5c4af43038606119e14a888488b3054404243d183b22cea1c6c2e50a9d04de1718a2508b20f6c0f68b03026d0c0e4af895b003e21942f183d10606228c1c18207122a366c1c6896307aa250c23382610ee218b43d58d1d09a219f21eac01f005635ec687894f0cb216dc45f821f05d616321c6c865040e007c1c1838c87a3007c432838312be178c4ad82070a96256c4af801f0046258c1c6cafb00550c0e43283030676256c103801f12be23641c1802b15f6372a1a1cb8f00550c0e43282d306061c3c4ca801f12b617a41038cc300550c0e00f83831362256a07fc843010e07541e983d1071a09fc03380ff02f616641a687a1043226ba07fc0ff108609fc00f83d512c6021c1e788a3075e19c45f48e0f0686221440f8b3306060b3424485f086070cf416980c1003e19240fe803306061e8438480b3017226744eb8adf16422ca44a740ff9086021c033827f03aa0e340c2842917d2383c1a180fe84f3055c162827902a210a2025c385009516a61b7898e863b007c14a88850b362b5c3d287b11342275c3888301067636045c7831d1979168e00f8295110a03bc073894310860e1429c895b003e24544af85938bb6117622e802a852b164c40f829513ed0ea650480f1061e0c5432082e70613013426d42958b26207c14a82e70612153c4a1430992b6007c4af8593103e245414a82e70bb610bc18487ab0e9e1dc455e85a503fa18bc18880c101d20ea4269445d8b462b02184c01f06c20c2433e429592be24544ad8593103e0a5452b87a101da117420a8b0e88bb164c14a881f14ae1e840768b971c0e0b44172803b08ba210c00f83610cb22b5c3d587710f4a1c842ed801d05ea19c43f688f511b20eac29e82650c260d1c0a3802b198a079c1f7445d803e0d8432c8ad70f4a1c842ed87ed125205841ce874911b214f42028c2f0c260d1c0c4824316610a5614a802a861333f41d4429592b6007c2cd81fd06c22bec4b1829511460c241858593103e007c33882171c2604542ee862314aa0eaa14ac593103e0c5c709843b129e117414a89428b3735a452685a88b27164c47489428b2700ac4ad859b12c6257c2ff801f0bb6000446c86450ca61fb4494859306c20e241cd8cf91516343c01d886505760acc3d282011342275c65e8b8f09de2ed41128199190d164e50a85928b5300044b143b7825200041db89628b3704a434d83b711b1164e4ed87a11c261a8a2bac1f7066514ae0268b348a3b19041ed81d907ae059a28dc3b50362102a136c08706b109a613682690c31133e1788d7088cf256c43285df0b35100608c808486bf13d44a1429589ea245200fcac50002333200dc4c1123611244e4801b066e159446f8b77000225d434c8a4d0d2e15c4282882501e2297466084db107a0c540a0843902f2155a00dc4490036305c41282950d061a5c011801f19750a56224897510fe000466a401b898213c422481231392046c00d8975000233542e4401b8892048c21d84f1023600ac4b385951116272408188a909821a0c34c86970d1e15c43498cbb19ce10041bc829514ba24bc51480c101d6006c10384cf094a0d7c435429586f2259c45482d30a4e16a44358295018203bc54c84cf00360d7e462825708ce0d7a14ac8a91982136c672883d028210e401881ad0aae0a540bc84271ae6231219bc9c90d4213c434d81a910fe15e419b8517159913c622489e089ab0e1458844a9802a095c13f8e3e893f1224371446984ca17ca233c2f105e6006a0b5c641125d0026004816a82e300240b8445d80121ac2214c0090c210ade00482b6884f00246be404d8012013207ec00901f9091e004824687e700241f9442380123482203c00917f10fb6004873687bb002428d43db8012101a1dec0091b190e4e004866e858f0024163438180122d7219bc00913bd0ca6004890a863f002460a430580122f2a167c00911dd0b16004898684fb002421142458012119a120c00908d107ce004842682b300240ac41578012055a0f7c00908b907b60048b3e83bf00241f641c3801229920b7c00907b9059e0048a46811f002451d40878012289a042c009011d01f60048a1a809714e433e40499956))) (q (q (ReplayFast.packedGroup 6 0xe0c1494139827200aa194c3670a350bf619d82fc8643192427742498c92092218ec33d1b1d04261a28108860715f42ab42958afa154a13ac57d0935098e2be8578845f15f42bb42238afa1552001c5910005076e0ed80028393072400141cd839a000a0f8c53f000507760ee800283b3162c00141d78b12000a0e9c5490005072e2a380028347074c00141a183ae000a0cbc6a1000505be34e800282af1a6400141438056126424a8493064e24b42ca8157028624e20abc15711a2056e00086971279055e0ab869b1279055e4968495064e24d435f877b0f72125c24c8d350d3e24e20a1c9350bb61dda09cc499092a124c49a892d0bb616543bb4135927a0004468410d89fe248207fccdf1291034e0aa8cea818709fc1f980fc815b03d431c8c9f0a9a10e426e409987860c8202fc0f909cd01461c581570501012e1c581c706520b1436e401f84ea055a001c0510096207c001801f052a008c4428cc71a16257c69788bf11d20dbc4a1802b12b6258c48a801f08920262028c04b103e000c181829500a20b2468540518096207c02f884300060c0c132801f052a008c4428cc71a16257c4b1822d0056302419481a1083222fc1d7836f17261edc4d280c280970c0c00f805f108605a4442810d0006012c451833b1502099446c8c09083203fc45f836f1b0200ac069895a8097043402f8843060605a44428327026a04e402587590f42383c10c805300d600e411f822d084e0214028847d0935012e02f8843060605a44428327009602b409a813907d6077c02a81e90f4214441978b708097017c421830302d222141938135027204341328c0903a207c420c804b03da1e841158a608273045406d81390c4602146f083d7015904d6086805f10860c0c0b48885064e099404481c50232144409a87a11c1e188c0568c09149504d608c8211144618c41ec80ac821b017c421830302d22214193800305960b24161810511b202b419d88a303be04642d387590a2238da082c2cb0586021206ac3db045a04d451240d3803e194c14a888505a6166c18e82fb15f5026643f8b61129d017e02f846680df072c645405f80de250c17a8003122a112404c881f0046017c43f8cc68133166c04c8129000601bc4a1802b003e0e1449488f501a6253c2838d7b09821d54451895b119a0cec3d28d810ca6364a069c01f070a0354293853b0a5a256c4e28915000600ac2228099003e0c9c181892911ea16545b089631b020cec45183d50406034c3bc8a17134a06e42d4842b117e137c4818e3481a716540a68b8d0b621d1c14d80d281ab2454001802b088a026400f8327125223d43f6867d0f4a1eac4d08771029a256c2ca8ad1171a330c2d881b91a9636040f282f7053610b42dd833b044a1e4c37b86570e8902666e9801e80df035400f8539070a256c00f859b0bb619f43d5874f0ee22454003c42f09a618bc0dc40038006001c3418d80800f258c0038843003e01bc45f83730606099447a87ed12be0a5444281050f4a1ec404c89a10e220f0c1e289ab04520344062895b04061a9c0864105803e001c421806f117e0dcc082409985aa0c9c32c87a501321ec2037c00311b20c0c0378885042e2a52037c06f003e001c4218385000623640158d2f0b36360410f80c30f4a268465e895a8187041400f406f8186007c0038843070a228c037881f0196264c35b87ab0006007c2cd8d81020b2f5c4ad406f803e001c421838500062364181838b03960f6c0ec84130b363604129865306aa37541818253000623641c582d3003e001c4218385059237c44c982ff128603040fe8d73091a01bc005815b152e148c26e40c380062364181838b000e210c164801f11ea1fb420c895f1b020ebc1e780871146024406180c101960f4440f40c38ca60e1419389930a6e1c2435b89d70f561a243438c950cea065c58240078606000c46c82c902c20e8400388bf018603fc20c40c3860609fc1d08329056e054c0b682630f4102fe2e785a8800f119c00f80070e421e942e485a8800f007c1b780bf103e23d43f685c90b521e943d8899d1342275c38880c3135608a4066895b0406001c37d820305aa007c1b783270606000c13288f50fda166c6c08bc3020a0894086ccbd005502fe181800311b20e840b082c9003e2a040b4845b110a0ebc07f88bf0cb20dbc16a80bf0182383c4d582110e121adc39087ab068e2dbc2d440bf85aa007c1b78659075e0c0c1d0826511ea1fb405f806702de07b44b188a3021a149c0bf81430346184c1a480850b9e1c9415186b7050607f4114410d85aa0dbc32c832715fe09bc42f87a5133a1c844eb8582817f0b541b78659030a05ec2938b6a8097002c073806b1b8d000e181801f0ce20fe41db881f00060d044428327015a19a402580bf01d60e54086821900a601ac1028deb1ae60b2c042410d86060e5413f84cf0f42054c2c7808f8b8a023c0bf40bf9086012c1a08885064e0fe41db881f015a007c1bc895f000624a447a87ed005624544ad85db0b2a152c1058203045e02fc2d388a3021a1e943d889a10e6a1c44170897d031a0eec346410d85a6007c1bc892911ea1fb463e8c9517a604344c88223018a0c0435b873108d902fe1db881f0006007c1a0888506f2012c4ad895f0bb600ac2ca854b03fa08bc101820b122a210c18182cb00aa) (ReplayFast.packedGroup 6 0x252a118ca2507b604fc024823100aa07b419c42c789f236ea136c0df01de1e52037c4f51291012634d82c7043e08ac11682cd00920f6c167831d00560fe413689751b022e2414784ef12ee223c426896b003e14cc2ed867d0f4a268425c806e84db065c34f82c7043e08ac11682cd00920f6c167831d0bda0b1c10f822b045a0b3402483db059e0c74329832d04da13cc4a4432d858e087c115822d059a01241ed82cf063a157c01584f9176a1eec3ab806e863b00ac6dd869b0d3e25540cb884112b2255c4a8853319710b3e08e8ab307010b361ed83d1080204ea163c2c7047e01540f6804902cd03564a48945107e252c2ed8d4e80df246c48b8cbd123d0126024806f047e0354196813e846b252c077879e80df0124037807c8093012411a82c68093035417782ed00a61d6c15b80490f290ade27c81968507221c4b488c110ce2ce43da41cd83b607340424279898a07ca06dc669072a036c61481c307ce0fa40e7859884db037c227424387a2021a0b8c27f0485048e406880506da1852088c1110712110a088cc13115d03ce081813c817321c4231882e809725dc0258ac480a317a4272404b8d3e2bdc02588ad09f225646bd8ad480971124001888f062e012c27c89588097048c022c9e1139213240c4401f8ce20dbc1c28a7d11922134004c27f001211842358259083a1da4035821900a100261c5801f04f20114004804b1a9219b40aa842900ce01ac167826c809709fc036818102a605443b4803312f600a414582530902028c0424045803e09fc2a282b702da054c5fa804a803f0e2c02282b7003e12246a485190a2e02e41ee80f302f502e600f84891a9207c4141894d04fe13bc55d401f8716007c16680870592044200fc045056e09fc1c581fd003e0ebc04383d3079e019c456817b01821744019888f0ed2036c05c80b31052334c5758709133a0c744ac81711a92074c13184ea82e3145c275404582aa01146a4401f8716007c0b88418808b09fc0a980450ed10a0e2a685431a91044613f8ab105160a0c03582590ed204446a444e5840e152a229c327160d000e4b580031052141c271894d08a613945cb8cfb08461592272c4530a2225dc4f1886f000620a428384e3129a13941b080f901ca010c3ac8975123e0ebc15c85df186a2b12288c0031052141c271894d0a2233ec28dc4c50ac914464b584530a0e000c41484e3129a2e5c07c80e5008603dc42681b70ce213941b083f900562fc43ac8595089213041d784e912ea12440eb8c65085606e43ba87710e6a1eac2068ad7057219644378c211191141e2838d80870307b45a183808a0f000c4148505123d114e001882908a625340f58d55123d139e1d882db161913964ed8a1519f61a8c3b4445d83962132229c00310520cde27185011b01076607484e6800707644a6896b123e13941b0800310de05a41d2884d12ee14e42c989748007000c19b84e506c2076448f894d12d629dc1cf839b109a25dc43785390bd2117219bc1d9123e253467d843b1ab5076607884231b6613940ec8977074a0e7c43780038006238a0ecc0f1062219c42118a5705ce1da40298b970892076403b83370921076626c845302820764664413781ba045409b44ef81ce036c3b441a183420212273c1a30281128e1da8c3c89370e6c5dd87a901ba232a13bc10507d21a540d28276891f2354000894d0d2e379a121cdb904850d4e1a9825310260d3404280a1013a09ec01c84850515090e13f817f030a054c6e0408f8cda055404741898236098a001c96b123e0fe44ba85df0006124454482430f12213450b84e7129a0ea4078867f09b2137c320842b0aa20c42001c91f12d625d415c826507f205bc56285f5031225341d480f100060e344644003868a19641d58c6f0346072c251813b14ba000c50781a90af506262fa84e7031221340fe8cf504c219644644243891e12420c4c4e7109a33d446480e902520c4418a8b9705a20d841d388ad076225dc2f4865906be33f43d28721068e090c4bb83f9100225d42488c2f080a062424d44e786f625d42ef84ff158a14e422e44dd873a293a269ca5d138a0672268c7670b0d01d603a84d0899f01d42dd436b80ea0daa25bc0751771059603a8164860f01d418344a180ea2642170c07505c1127603a868c849b01d412643cb80ea0f2a24dc0751661126603a84b6857f01d415f449780ea359224ac0751a79124e03a8cae891b01d45e6447d80ea3232236c0751715119e03a8c8488af01d436342c180ea0b0222ac0750dd1107e03a841e88a301d460f443980ea27b21ecc07517650f5e03a874487ab01d43a543c580ea1b421adc07506b5056e03a86c880f701d403d414380ea1d1a09cc0750d5d04d603a8bac815f1a7c05740fb82c203ea086c55f176903ce033808680f304d4074807901c203cc0868798826b03a403c80e909c603cc070879d021b0e8c5c04079900e138c42a4075826a243403a810c80ef03c42298ce5172d01d603a815b027224e203ac90d028621f409a807506c20ea41ea407588ae1154228807900ee01d41e28be287ab141440b43c5926a18840ad89390932124c4954135832e055c09a43bf8a2e147c26b43b789822dfa0adc15b0d3e2342183c37f060d0ab632482ac86bf196430941958cbe0652158c37d05610d0619383be8527)) (q (ReplayFast.packedGroup 6 0x2d040c44097810616542ed865907f2058404b8197064e0b541b785a9023a1e943d587ad0406082c4d089d7178a26f43b8877d0cba169421582cd01722534224891f0956302c2fd84cf12b213c44e481a9077e098a04bc1970bb6196444780970f0e31e443d4097911e17fc0cb89d7012e30340fc8882823b176c32c8d0f198a0dbc3b6877110ee223c4d089d70f1602e663c82a0812f223c19080b8810716542ed865906e20bb42ff8293023a020c67c813718161f2c14c83c3078e080404b822b04490bb61b886590c0a223a170c5ff033d0aa650a82a885bb20fc27f8838859f1a7c42542cd8b2a10bc2198498858f1a6c42642c387860472154c9db0dae1a8c3c642a18c8a165432e8bb10cbe17fc5e186bf050630340cf84470e7a12da14dc2e30eb21aec6db42838aba318a0e0c1b50382056a0e4c29d0b6506860e481a08133197c04c4275806a2282138c5ff088e1cfc39e827114de186404b84a7078a0f2423642718baa179460e8c63028509b6006852a84bf1304696424b8cd60bc412f42418b02185a0d2c521034a08ba119c62f099d08c62df85bc831b1c4439a837705c206346ce83bb093908ae37c813883bf169441a85950ad5077632a86570285076e16e859e833f18640cf861683572b5c6c987a4833f025c15f41698056092c199415d8b6216d414d8224821f0ecc24e408b82ba043c045415d832e022c0ae885482cf0aa4199408b900e00ac224886b10b6219c0b3886f0d36055c670869710aa13fc4308169033e194432c803b035603c404541ab89fe21842ed859503562b9a045c0df01d603bc1d6800f09f2218c4e486930115067e27f88610bb612ac2ca8ad71a1e302c63784050f621eac0fe8601055e1cd43758771037210ac218842d18ea213c0cf84db0357130427c8862833f1f1c06080df01d603bc3b0882b0c6206ec299885108a20cec205416986c20ea451f41678056219c224800110aa065c43585ff0c8a216c2558da70d3e21b42ed84ff0ca6218457689dc82bb00041dc886e827f04fc1a4850f0a2610f209fc7250e421b3c3d2850d0cf5049632084c50982049419a413799662f5a098c92f1ba2136208eccef00b9040601b8b34814b36e441f407380e600040ab888e811b177c6618a19054101f6320816680e7187401a406989e600d601a807d00d201cc01a819f00de112455f84c7159e098a039c069006a047409f8b6300aa32ac555822d011901be0348035023a01bc6558aab045a01cc046c085035601f62248b5480e701540ed813e80df00d4034811d16c6165c0ed832b143d01a601a8ab50c82112455f40498002223a01ac03311ae00d40248069117a01bc1ba837d1106101c4ab406f820200cc46b803500d222f452a8119009202943ca82eb0b4e19a41f2836110c6317c5a8833100ca086470c828b1b76034c1f684891bb501a61b1836706ca220c420816910c5012601a81010066235c176822b0b1a04dc45e836510c500d6080808d006a0bb4115858d117a00ac215895112aa026c34b8956806b00ac08080690b560234026895504fa00d402489510066235c4898b97110607640ab4069811a01a413e8035020201cc11680490066244c13281dd00dd01a6046810100160bbc08a80a50262169c519805500fa117c0ae843f01be27f2024c08d0202218c02482ef014a16ac2d38055059601f4119806880fb002c501844080d3118424280690b590126431808d020201cc026827d009208fc5b8810503be3262024c863020201cc046803500fa0124037c06f108101264a88863020225540158595011a10ac0b0823100920e5c4ab85db0b4a1dc43d5867d0a66055a024c66907ca0bac1ab8359094a0122118c02b011a10ac4a888bd013608c44ab409b8b2a176c32c809b0b4908c634b8100826f04042d580730b4e32fc5b881e90f2902364a881010066235c015891312aa04dc2d382e305de0bb40ab888300e61e540ec8863043201f4042811909fe02344a041d995122864665413792aa244c0158951020200cc46b8055026e218c2ef81dd1082073c11887750ee21c443d5878b1512076434b81411106255c0608b1d1a3908c61388ac111061b2c4a041dd92aa254443188d702ae2a243c489a50d2e179c4ab413780aa01fc489810103d204dc10c8065007209b44a084ff02ad04de02a89130f2a045409b8795128209b422641318262040209bc13f09fe076a098cdbb0c45040601988d700022562046c79504da1b62039c05300aa01cc3ca407d85863852024c2a5009101ce17685a680df109c0a040498d2a1b343328aae806701240fe802b006601bc43d869b123e1a7c1198917123a246c6978afb06de22d2037c033009204dc4bf403380660474118403384620124037803303ba14740988ce509f213fc4a0406f84760122019c231023201f40248141006607b40428419032e08b4185869b1a5e1d64163808c8067065c0248141018208c40fe802b02521a6c1198d2f007600cc07580e90d3e0b1c10888e700dd00ce118811900fa1a6c0248033022a023410b821303de01ca046c03b009200cc0608231022a07f4015810109961a7c084800f04220a0c2e98241011a25da120c4f915f6255a039c27500e62cf2007c241048a07bc181800e80df01bc6af895880df0a0c1668afb00de2552166c64b09ea) (ReplayFast.packedGroup 6 0x1e0ab80068533087413c421585460a7c14041ab8532236a047c08f07c5001e0038099871600ea003c16f08b60ab40608345032e0c2c0b788e3070e238410a8893137230b4419809917fa14e43d5874f0ee20bbc00388ce81330b8c3298197061611041c080e501f202641828643005607dc17781ab174508560b7819711c2238c3298387055a0c2c1e1844308820b5c223821488872ff403c88328787065c1a588e306161e944eb8b9300550ab60cb830b02de118c1cc846d11c6238444983c3042e057c18884471066190422788d517fa1e94156844288db05bc22d44638732065c0b7845108b70004288897688a32bc4111444f972e13640eb819705ae111c32c844309d6040c10a81970f4a267421f88e30c12224a221c659032e2e5c21f88e30446235c44982db07862b7c38a89a5042b2b5c17740998c82026410a8279043a0c4210ac641042a0c4204cc4c1098a130c32082d7032e0ef417784430076111c04c844f00021442227c4c104462fc4578444786d2346204cc5db17e20262221c38f04ae38fa04ccb17042a065c32c86750f62026421fc00100050266320863d11c60264449404d842a013216bc3a3087e072c07b82d70c82131426f804d0625110610488d4887f072c2b043818a22065c00088330056065c00086510c720e2c467803b06e60bbc5eb8b610f4a364c46b408b8702022a15bc2b70115003e007808a84ef09dc04540098012022a0b8c17101150d4e1a9808a81b7036c045443d8936022a1f1c3e30115017e02f808a84cb12a404540d381a6022a07fc26501fd0416082808a88672e0404540c7818e022a218cceb011507a60f4808a885f116c045418f84ca063a214c46f01150e661cc808a840b081404544219ae6022a20ec58f01150b6616c808a8833159c045415f82be022a203c4210115016e02d808a87f7099451f43f389ee022a1f6c41d01150f76132893e84ff09fc045431b8636022a16bc2d701150f6e2a2808a84f709ec04543d584ca336a1e7c7c901150f2647b808a878f23fc04542c5858a022a1e2c90301150efe5ad808a87672c9c04543ad96a2022a1d5cb1f0115019e033808a80cb0194045425584aa022a128c2510115096612c808a80d701ac045425784ae022a164c2c9011501c6132807085130a240454285850a022a143c287011501b6036808a85170a2c04543a584ca0eaa1c7c38f0115086610c808a842308440454215842a022a10ec21d01150b2e165808a842f085c04543a18742022a1cac39501150e8e1d1808a87370e6c045439796722a2a1c0c3a108b5006e1cb830b12360e044a4801b12aa13e40ab4381872e0c2c1c08156872f065c1c08949003625542e3819687173084045438189fe246a129c25301150db62608c65138a24bc13e43658406082c37f42818502022a00fc671003e24ca061c0c301150d2e1d88a628187072c0614339874a022a199c32d00021a7c407433188ca128c194c497056a04e2087c329021d0cb634b8828865712cc045431d861a07fc18742918c3e0a4430b4111807604446ba430b92ea000446f42ef92d60bb600088da856f068c5d5856d04fe07c40e9841d0f310a8635b87ab0e121c844ce82d30ca60f0c1b78aff0b521824298845484531c34114407780ee022a14cc4e3104108ae15b891c82b316545df8bb480ef085c14c815900760ee411580770537008c412880506ce06ec4138659102a20842ed84f9025615bc40e880b075e130414d407781e231d42248423090601dc181857113910a660078245870e2cb4407422b81ee057a0acc2e5071e2c2c02f8669077a095c0ac84a8841b209c10688aa84470e1c407420d837e0cfc27388410256255a0f7c1ef048a0c0a049c3a913b61e740218798801f09941cd8b81032e08344ed8c5913b6132c18a8093001d08361cd8b81044613745de8072801f03e4007407383de091414a4049809201cc282887a837314bc3394109821201ce039880882131a6c08441898bae10e2084c3b910e902e61c5808a80e702e4084807310e9042601980b9817201260cb8157009102e6443887b0456222c2ed8671021221c443b84ab03121a6c43a80b90ab61a3c01585950c9a06e443983fb0cb2026c16d83b1181631bc33a8d0f086210b409f85fb05721e941ea87210dea0d1c0f3820c8373221c015859510f6222c27f88810956176c33881b90eca1e242ac8a89055e022c112882d01d60fcc41e8cc119ca0812112c53318ad06e627f88810bb6285c4d281b908560a6433e85270a66089426f42998ce20d841bf8a3f16ca20b41f9834b09b502e605c887a831321ec443818904550a4e131845f0a2e0eda024c04910e9042643d81090457223434b89fb0002012a084c88710f6042443a869b032e0626447888b0ca6176c27f8881031200aa112c0eb10590626445887b18f2351408ec7870982364a084c001111e21ec0ab8693017313fc4408449139233da041c5330105025e1f38356810706ec4f240278bb6196433883f90b2a020c04b810915ae1e943d689a113ae1df401385ff0c8a1a1c5e1865d078e067a013c6590ce2025c0848d0f0b2a2b5c3d2888f064e0b5410189bd032e20042ed8ad70f561dc420d85950b4a1e944d08d0f004e0b344a6891f089212d42158505095620a460585fb09ae133c4ac84f11392)))) (q (q (ReplayFast.packedGroup 6 0xb4c4848801131626944c982ff01920b7c02c8c7d01ae1284101896a812b016c001888f003e20a4021872f0e2a043404a83bb0316103a086c1a307f225d4021841108160ae41d7834b119209fc1ca84ef07b605040e981f100a60f243b4409592ea000c447801f00861cbc6ce878910020dac04a8add0c3d032e17e89ad02c900e6035803880df30fc09c4043923e010c456806f1052026627c803480df1414021c16f0006223c4bb801f115a006c0218829006601bc471896b0056026406080cb1a36232432c8d0f0036000c447801f064e2004105820305f2026c48f40cb839a050409d80550801026e22285950bb62bf432c809b0f4a10b44d089bd029a107a04cc8ad12d600ac2ca801b00de176c01988e30006223c00f83271002032c146820704060bdc04c88c915fa196404d87a5134226f425e84bf123e124c222814c813322b40378d1b078a073448f84f501322532065c003111e007c00d88ad12d6176c084806f0056247c0288595068213d4464894d1a360f140e68099822631c43b44043915a000c4478977003e04a40cb88e30e260824015891f08922b944b580510b2a010c084834109fa23244ac84f11392130408f81d7125e04c413f82ac808704a44bb819711c60824456896b0006223c389801f15ca152c0fe802b0b2a014400d80c101960264573805b0856190426084c501362b644f488c9008608dc11c8204821318cc3158a8706010366329810c800b083c00280d881db03c407280f900861aea06ec0ed161d024e255847c80b700ac06e8833000221341dc880502961a5c02d8109000e153c15482e50749016e08e884901ba20cc000814b107212ac422884d0772201434b884b0bb6165449b81d902be024c04d85a510621dc433487ab0f1610dc33e85d71ada1564546861705221f0c29382af0bf2061c4e2816300b60034077805304da0db4507813d09a60cbc090405b80b6095c3c6415f81ba20cc000884d0772201410882190f1a09e406f883c812720e421581d90956212c2ed859502be058c33e87b10e22024c26b8ae70182037c07781ef0c6220bc19d89928127130404941639072149c632809282bf0abc0828237047a2b845718c890a4e196406f80ef09ae20c416c878c82970b7408ec0dd106600040ab884c81bb065c16782c71072211442484ff107e176c329802b04b6047463c40998182032c22e84de812713e44204079892a35b40ee405f800e0122011c82709c6252a008c81509c62442007c5011041001e00780070022017c03c80230a021102011c00f00460e6c0498419113d024e0a580798022003c0b1800680bf004434d800f000e058c1dc8ca88023008c008800f000e04a407680dd0442085c02f82230002000c6fe85a7059618c43d48425159e12c2011c09902be0044007800703ce088c21f86970126206c41380790045024e0af81e7044610fc34b800f0022001c07480931296196441f836705b620fc4a585330376006c0d58765134a03520d5c9110956161c6ff855b005611244a2864d0b2a13a425a87928127004406e81ab000e024c0a3c4ff0eb5024e008815f03ce088c21f8697003607cc074844703c6024c1d8800704d6196416d87a50e420d2400880e905ea13fc47287dd107200ac0a38d0f013610d41f741f39946001a0f3c1ab02be0044007800707361a6c34f843300362f440f3843d051e28243cf842503e61e345fe84f30f4a1e544eb8b5f0491079e008839b08662f44007879d103620a4413880505d2194c1b9805f03fa208413088148357057c008800f000e03b40b1c6c11035057e0a5800f1a12001a0a5c501000d0516467869f1239004618d8010803b06ac4a24011803a0044049c00700ef13fc48b401d8022003c4a24011802200040078007003a25343f286971b92006c02382170716057c5ec8399062200ec41f80d5113e0b441d88659037614cc3d7835f122229fc3b381450296101425582b506b613e46248586803b007400383991bf500760038b57071e0ce400e8ca28047008c402404d886a0b3200ec01109c6001c36084ff11ca1f74008803b07620da432c82db000e09ac3d28721068e29b43d587710a5e2d5c1d1801b09fe20e40dd8145028e052c53f82bd056a04e40ad801d042e295c18882e70eb5007600e86a903ce0f62008c00f000e32a4111400f800e0044007839b0489003e5ab80e501f200440078a150f31003e34d804d001e0ce4195809301f2087418a404d8d3e003e10b838b00ee0134007824700bd013603b8011000e088c01d88e3070e0134171845111262e540f588d6809b013418840778022001c173824500bf0e6c186401180020044001404d81f203941c940118d2e004417382e90c82013415680f9000e01dc33c404d800e03c41d48339053d0046003869700ee004407885b7138a013426f4011800e1a5c03b820d0022058c02f803b07720a6a106c0f7041a136202fc66900be190a106c3a301ee083202fc639071e017c1328278841b10a414c831282c7199c4e740118c6e001c34b807714a2039407883bd02c600442ba86930291004631e84490021058e31b802b000e1a5c03b8a51077a07dc07880f70c7a135c215800708662e8c1b0838f007608340b1882101362092123c641048d0ab6021879c8047008c09542a386d2139a14fc07709b1) (q (ReplayFast.packedGroup 6 0x1ea204dc5950cb20d7c095809b027e06445bd40d387f2001c024848f064e252408d881b128a000400187e501ee252c0238157023e2444255803901a619443348ae300760ffc16a83b10a96227c10582030056026c01a40d38002000c4a483f9000e012424780f712960ebc4888121053a12ac47687e50d2a156c06d85290a6214cc02d80d3017a049a069c0f7129614c4294829d07f225240038049075e123c000800311da1f940698127807619641da8405087217ec01540db8cfa2b843d7840309a1034e293853300b6034c06d827f072a10c46dc87a906ae05c40a8816d06a5048625582af18de2b8432886590a6600ec02d80bd04ed047e000800302ae046c40d83f901ee001c024848f0bf2244401cc9451292252c02384ab0c2e302c3c486290cb2285c4d2803b154a169406a80db04fe07f421587a91b72014c01c411d8d2e000a08dc0010772000a089c3270cb20b545e2410d988219d2022c69b0089041e34d800281fb061402d40b981720d5a078c54300b5039607280f90f2902f605e80eb82ae002205ec2f305e202f4320814704fa1ea46dc84da817b02f407540e7820a086414040bd884e03c400d81d1017a068c073864101fa380463588d481fb0bac17281d101fa01241ee80bd034606b416882b9020e04343f082070a1225a2086c33b114a393c44c410781ce1904083833b18d6227a083c2b901ce190416887e1040e31ac4a240fd83a20b9407b847b10e903de34b80cd8002000a05ec0cd00061a5c213825d017a18ec31f85cd08d203c61ca806b01b3086421040cd8d06002205ec4270c160022057c0f700b5023e20e808e80871a6c004c01b0012132c0018001008602bc34f83870091010e02280090006000405e8049064e010c06686530bb606e43d287ab0f5a26844eb87710efa00ac2ca85ff199619745da8b8f14de18642b181c9095e0afa066c04319460022021c003000203340cb80030012011406c80bd009200040788043000503c649b81a3056e03ae0738b0e81b3011400180d9001202f40248383040e194c1308001032e233a06cc003000203360cb88e0817b00040948223017a065a061c2670ac6161205ec0070bbe02f432981b90f5a1df43d284f309fe00ac48987dd11ca275c4d086450b2a07e435f8b8f039209c444c40bd800e177c48e84ab0056022e2ff86f2808b000c02280758002012e0cb88da808b01dc004401794220d741aa81a70179002600480030002334400480030002005c02588e10892233c0b784f9008a235a025c69f0012065c115895709e2052408d8292802f0004094804904460ea40788423198210540a040098ce2000c00080090036005c1c388d510ea012c0e581a30ada010e17786530085012e0018001070e21d43298671126e236c021c5db17ae1e943d587ad1342275c3b8877d00020e1c43a83270fae00ac2ff8595176a2e3c66581c9006f06640cf4027975600dc49b4017832e002633880030922002400b803b000225240138033113e1f943298945008e010c3d287ab0f5a26844eb87710efa00ac2ff8595176a332c4be8563033d010e3298ad709aa19cc1b0838300b6149c0e88170804f01241c48e52802f000c00489490ce2124400b8049000e394c019802b073a227c2ff805b064214cc1ef83e0802f00244a4867109220bd401580271289002633884910006194c00d802b0c8a17fc00480170086178c003804900961e944eb80d90d0a01c62ad805982922542025c6530cee135457f836100b600ec21780eb0485010e32986730056006c3d6877d18f2245a00bc0330a4e14cc02589c500b603ac0e88c9114ba0f440ce81271422014c0d3817d0116121c03840098bfe191432985db0b2a00242d2876d0ee2275c3d5878b0d0a090433940098bb6194c215804b0a2a19ca001c003111e010c004833b067a20a400b894d123e11246c084f912b2130427689c90236098c22f8b41076d012e293853309be007e075805a802f2ae4001888f0086002419d8d80801325ac00b8059129a25d4001888f00860b4c1938909100200ac2ca891f009619c400f85db0922265c2a580271192002402d85330cfa1e943d887ab0e221dc44c985a5018203142168ae70b3a12d40ee89bc802f25d4001888f00860b4c4848801158a007c6c0801700b6025435b899305fe031403a872f134a31f464a8bd3028616744b540759002242402189750006223c00f80750f6206344b540958e621eac03acd9d17a605941dd8306802f000c4478059129a2b1400f8017119200dc028896a802f01644a681cb02c23604001888f158a007c4ba80431212200432c83b100ea005c26c80c101d609bc4c9853710521c2435b81070e421cc43d58a6d081216a42878134802f01644a68ac50cb23604001888f003e25d402182d312122004260827912b2078c00b809513161c8c4c982ff0f8a29b200bc3b105a62b7c00b82a30e2a267406681bd0366262c3968d9d08cd01d602183b1158a19640e581610006223c00f897505a6200449784c112d625642ed8ad700ea26343d24037839609fc1ca80c301fa09e407a806b018e137c0d080370429035e07a820480b32ae45628ab900b23602065c3a100b50166001888f003e2ae419b89750086242440080590e5e02546ce80cb03620eec380405992ea000c447801f0086) (ReplayFast.packedGroup 6 0x19d4687810d0f561eb40fe8207096a1dc43be883d0b4a140c07d842b055e03ac27c84d711ae13244f0817b0266127c24580db047d014601480b7001a009c22488cf11be05bc47085db02fa01fc32886531b0212ac29985050cfa2b8440787ab055e13e43b888d7198a13044f081fd0c8620f409981f7047d009e04e887511260b4c46788df02de23842ed8595064e05f403f8027021a194432c8653115e3604017847900a21dc44bc87ab09f2007c33e8d3911ad00be06a80f8804f12d441e80c1003e0202006c0b7119e027443a816f02fa01fc1b0802719422eac1ee813f0206003401780f984ae02840a8835c805f05f403f879904f2038c41e400d82fa01fc006806b043200bc12f8642805f172c0178288816f027443a816f02fa01fc32080b706c2009c6508bab07ba04fc17882f30f3224bc03580f102a60f3c073813102960d5205bc641013a21d4014889305a6233c46f816f11c2176c2ca817d00fe2b9c06080b70166360425580f90cb222bc178879901de11da07cc09d10ea05bc47088df0b2a176c320817d00fe2b9c060828d0406082c05b81ff0052224c1698449119e0c9c3eb8675021a31bc60587ab02120abc2fd877112f208cc07788d70f3227840fa8cd881670c9c329813f021a03ac040ccad021100a646788df02de23842ed8595013a21d4193817d00fe1f5c014864119ae0bac49788af185a149c32c85a915ce343c3d287b10f5a030407a80ef040e2684375877d101e06bc281850518c20b846c0402982fa01fc04e887502de00a41b0802717560f7409f8d1b023e040c1d6875906b216843078643030213040d2402982fa01fc46788df02de23842ed859500522b9c26088d716c2015e27c8d80805305f403f8449119e027443a816f11c2237c060828d040e00a402b80df0166203c278850511ae2d846c0405782fa01fc04e80570f3100a60be807f03fe05bc47088df01de00a440785051b02340409b82af1369015e0068a2b0eb2069c08281e9026603ec56c8057139202040338121027a03541d9409d82de23840be807f11be0e1c00382230bc600ac07c82e3013a233c28d831d0f32236c1b08bf10a0a36043298a8b03f21e9207cc02b02de238446f80070bc605f403f851b11b616540c2864105ca0b9c0c7879901f22b9a0c2c38711b6233c0be807f03d6235c015822302de238446f831d06c22d840c1c5051b01017602e85e7015e04420c0c103023e000a0b7cb8702de05f403f88cf09f2235c0a484f1035204e422f8541076d05fe27681a9027105f6467847309fe03aa0b0c161074905ee0b0830280b705ec02d41798302016a0bbc17d00b505d60bf805a82e7071402d4171838e016a033c06700b505b60bb805a82cb05e402d406b80d6016a07ac0f500b5058e0ba805a82bf075402d4159839e016a0abc1d100b505561d3805a81c7038c02d40e181c2016a074c0e900b501b6036805a82a7153402d415182aa016a0a6c17300b5052e0a8805a828f05b402d414382a6016a09fc683092104f634183f482731a0c13140038d2a000a09ac3e7000504c61f4800282570fac00141278ae6000a090c6930005047e1f2800282371a3c00141038cd2000a06bc64502b1033619d818c818f081c1b2408386fe020a013c3dd004d02f619f84e6815b108c6db405187060142051c0230b5d02861788264813f008c6ca409d81f212b2004c6970011023e25d8008811300e4668407f80722352012c0231b2a1adc3d587090e4226741698327076219641148a6d15fa0c8c28785e108a9001616a801900461cd4388833106020bfc36a86f1004a0012037cd9d00dd011e000832d0033000400c80028047033434b837700b60de41ba836107f22eac011807f011202f4000800914b6070c02384590861022613f8dbd00ce01541d581cf059605ec051815508fe2f7a03fc3f917560ddc02d8023017a0de41ba827f06c211842358259080e0fb40a8809e80470ddc02d837507f22eac13f837906c2008c2658103011e1e7c03580ad013a1cac12c80a1011201fc0a884cd06aa05ec0e183f681430dd41fc8bab06f2008c2658377013a1cac12c805b06c209fc081808f013f1e7c03580e6813b0dd41bb805b07f22eac13f837906c2008c081808f0f3e01ac06381830336046c04e80a1013e039c13f8103011e1e7c056806b049e09641a8834d17be09ec06b411b84fe008c081808f0f3e01ac0c180c703360364042408f85e6023a081c0f501c61e7a01ec03d007e114c3e740ff86c6128a06dc7a3050903561ca805a80c30e4402d40398002000c1fc89450072252407f80611102372434b815706fa244454484ab0f1231bc4d2865905560352030c945129200ac01c80d303b22442010c02100c1034e000809b82ae000a04bc37d0bbe2a243b78788808f094c04b4039922200e407b894a8073011c2fc83f9000e012424780010006046c40d86710072055a023c0d30002046c4a28dc9008e206c00380490002000c4a483f9091e37240ab81210136026444f409b92920004001815709560fe400380491b92123c47687e5067611f415a82bd01361c5422b89a5036a10dc64781888137001c02483f9091e00046e4833b0a96080c10581fd05a6206c4a4800302ae0c9c3f2840f07fa040c10f823f089200ac029809b007637fc21d84ed05b2))) (q (q (ReplayFast.packedGroup 6 0xe48b801d110e0064410801b025204844b48003070a23e43f8809509fe1adc38b89450026027c06080c501a2002c00780eb0d49003e00e888705a60c9c0f181e50f020c9402980f2800704a400780030066037a001c003003a003c6828821006a03ec0944003804a005c09089690006006c59c80290f5a1df448b802d98f200aa012c075002f041c0128945003a221c46d80191042007c007809b024225a4001838300362ce41ea8917002e15640d68c44804b026c007850100d22082007c025024225a40078653000600b400d80290f4a275c01585ff176a30340384025804a208400e88870032012a016c01d110e00944108003001e229419e82d3024225a41c18945170a1adc3d58029803a221c090896907060e5a012c00f00860bb2007c8a5003a221c007833b067a019446d400f803a221c0078821003201ca007c8a50136011446d801d110e04844b48003070623e43f8896716720ae4049891680070074443800f00322084001833b00022294017801f002e05640b98085020a04ac116807d107a040426d4017801604ec0a081190ad20154029823b010a18f4320807d054e1e02002c0d502060bac08f802901a608ba001c00f00020074443800f003220840948967002e06b40ac8173010a00c44608039128a007c01b8005159619e452e822f004a04ac0b38002804b0074443800f0032208400f867909be29444e2812112d223e445284d30762009401680a303fa1e0410f825103f500e603b812880630074443800f0032208400b815902e6021406a8103026a094c05b811506aa0bcc3c0814701cd005e4b3801d110e003c00c8821005e007c01b801702762ab400284df006205da002c12112d2230400e88870996003c09487f10a4e2bfc00287b0802f0074443800f00322084017801f006e035408181090a4a096409d81410072005c028c11f075900e62608568805f003c09480770071003e094801d11b601cc0078043162a2082007c073001e236c094802f118201440ab805900da236c209806a80db236c028815f02e2021420b802f1182003c065812112d2007444380c101c603d40b189ab0f021adc12887ab017e0a1a035c82114ba25445ca88a5024a136202cc8db00a2057c0b88085082e00bc09b88c080a304844b4801d110e00bc460836f05aa01cc46d80cb02520c9c47c87f112ce014406089ab04de1c2435b85310a521c844eb87ab054206545e18c7d114a10e404881ed078d014600788db0086208401788c100e6032c094805101fa05d452e806700d6254405d8b95114a07b419a831f10f1014646d812112d20074443802f11820dbc16a807301960c9c47c87f10a4e2bfc13782290f4a1c844eb80b5075e0f1a017c8db019600bc209841702be05c406c8084805f003c017813100a100be00788db01960bc412b802f0c7219b4335852500da054c0bc814b058a127c1434051801e236c065810900b203e4028817504960544292405991b6032c007810901e214943358259014201641e480b906aa19040a5814d058a0c241404059801e236c021882100e604a41e984fb0272016209bc00f019604844b4801d110e149c078815302da08a429281fd04aa0a0206cc25306aa050c0a380d907661e02039c10711b50196021882080b7019c07e805b02a2050c14a83bf00ca095c039400f8252251446d8043001d03e607c813181c603d43c040518196021c098834f00a103e606a817501fa050c07c413180ce014407e8151028603d40508780825301d404d41218d3e03dc46d411585e200ba084c15300da03f207cc06b0f01037e07c8820803b007446d8043104203e40cb401d800e259c15c8001003a0dec06f8109104206dc09784110e5e26944b3811d0136179c4b44109800e0004075801c81f713e448b40eb81d6259c15c811d12d22ce42f387ad0efa156448b40df81be00d40008821013603e6282891681bf000406f882109f6026a06fc9670002007400380eb01be1cbc4d285e7023a25a206fc00712ce0ae400e837b01d606ec20683af13a604541718d610eb21e0200ec3f901f6007407c80df015903ee07c83f901be142c01c807701d503e600382e511820b8c45283b105ce0ba43c0808110420fe406f821b062a05544b48659003630bc06ec1ad01b903be10d831501ba059433c40b7820604d405b40df81d202bc00e40d381aa052c1ac40cf8a6a231a040c081000e034c07b808105ca0fe40c780cf0a4e0b8c09780df003604bc1588dc30e661df4544891c81bf25a4158896681b7001c04040cf810204a417382e9055a0fe4271816b00fd0196032848908fe0a5c14540b784a60d5a059c389142a033a04ec3610fce2854076400b80161132040c0190091015e34f816e80a3019c0bc400d8056003446d403781e2283a014c11f03020a941ab40278cb20b5408640158bfe1e943d689a113ae1df44be8bb5006e2e3a006c029119e003400a809d10ea224c16988df02de23842ed8595064e05f403f802715ce12d4260810d11ae194c02b4027813a21d444982d302de23840be807f018203bc0134015801a027443a802911260b4c46788df02de23842ed859502fa01fc00a879904f220f406080df004f02cc0c1880e802b003405b809d10ea00a444982d30892233c46f816f11c2176c2ca832702fa01fc00a802700a2) (ReplayFast.packedGroup 6 0x14043604021994a007e002800100ad005e0028001001a005c0cb4019800a00040cb800c802f006c00280490006005c2558d2b0055005e002800102890046001801b000a17fc2ef876d0f0e1e9400840138076044454a80e11c15004666282691515003e00286490f5a1df43d587710f4a275c4d0801b0ca6000c2ef85ff0b2a33145da897d0c32185c14180c280170e240598d74801300cc44f4005820e0034004800b000a0dec04d81bb0006047400d85df05720044007807f002e004c29980830f621eb439a877d081a2a241d78815025e00ac3ac859501da1ae200bcd41104d004600b802b0572177c1bd81bb09fe24743ee88e50026020c3d287b10f561eb44d087350ee21df4206801100d22262008c2b90c9a0c641dd8010802f01fc1d4838d02c100462ef8595198a16944f78201009a195c086400f89960042004c0050136000c0248019040e00244128333104e025c40a40098092002c002809b0006002400d85df0056332c0ec891d0ee21eac009400b801a03dc00d800d000a026c001800b002e003c00f80af013a008c030803b0042209c04080ac8043177c57e86590f5a1df45448024803f004403f400f8016005c006809b000a000c074801f001e01fc01080610076009c455891d0b862e5a013c4ff0cb2009644c8b971a2600aa010cbcf09c1005e005800d000a000c04d8017004202bc18b81eb013a008c030803b004a209c4ab81bf0179009618b85df15fa29ec3d6812f0efa2a2440a402397ee020418740218016005c00fc0af084620f4077854e802f003404d807f002e004627f8010802f01fc005800d000a026c074801700c200ec00780030572007c0fe831105ce328c0fe8a570a5e13fc53f80dd0eb5007e509891d0cb20076687802a802f0014006800b01d2000c03f809b062a07f410d8213142628243ad400f86c235d41e0400b801a001404d800307f6012410382b90bbe00ac0ec8ccb011a247447287750ee217ec687828d0e0a1e2c32b82730042187a002c00d000a002c023805e80170024002c00d01b60014413800d0136001c024800b067622ac2f680348017001c0028049013600344138017123a002c007809b123a000c00d89050ffa03343b584f90892132c4ab80230292130408b84f10236049c11a8133169e0fca005c09b123a002c007c0991155002e00f801d0016026c00d891d0006003c3b584f90047026c00d891d0956132c4ab870702921304293855b0ad230e42c3401d820a08f4644400f85a60c5c0118327120a1ff439a87110e3211940378993013e07f42ce80a703b60c8c10f80cf047e003c029879e802f001404d8ca300fd0016002801a802714cc5054005801a001c02480230006176c04d80290026005c65688150956007401d80050a6619f427c87af103a1d9c0a4855b0449007625587bf1022008c19385db05aa196457e8c0b18de1e9415a83ff0e420d7c1a385c100561654687810d0162031a002c3450246001200bc33b0996008c19385db0056165400b8533037619f43d287b10f561eb44d086eb0ee21df466285a5151a082c10182fb141a11d403186c50e761be4027844b02b9005e19d802b0b2a008c19385db003e2b9c25a84c104ea13e401780270075004e001809b001a00a400380490046176c00b85330376020c33e82b5057a1ec43d587af0e6a1c443b887671c8a106c00987bf093a066440a84ab0b0d004e2ed80230a6619f43d5877108361ec439a8e450f5e1d9c37587110f4a267404182bd056a06ec2a582030416132c00e8025062e00d401587dd0b2a004c24e83cd0b4a064c2c38471147a031439c4025913200f4066401d8046176c299867d0f621cd472287af0ece1c443d2899d01060af415a84ab09f2089401a8199007a127200bc003000e0124006809b0046176c01484cb002e20443df801d0076048c002880b00622052002c0d502060144175802503c200140a98a5c806312ac01185db0a96080c19382d308fa0ad415e804500721e943d887ad133a1cd4388877d187e01bc180861702b601ec37c859d03b61e14055822703be08c42ca842d021a195c1eb40178006003404d80290006001c024809b0046176c2a582030416132c193803100762bf43d289a10226005c020803f171a00aa018c01f0046000c2ed809b001e00c46bd80370009011615e82b50046176c21b8c8f00f2175c16083d7091a16740e0810b025900e63ba87710e6a1eac61f8437191e1232018c003005616540058ae7098209e4029819c8053001c02480230bb601fc27f8c730f621c4401484f305fa004401a8898805301fc27f8007009200a401d8031067600440348dfa8063176c0118c730f5a1df454687ab0ee2106c3d887110e6a13fc2a580c90fba03fc011859d065100a603f84ff000e0124014833b002200be06a8103005e2262014c5db000e0124011807f18e61eb43be8a8d0f561dc420d87b10e221cd43d2899d09fe152c064801101aa040c014802f85d6009404780048053008c01e859d00de2262012c11f02a20d6200ec54b0416080c00bc32705aa19642d487a50f621c8439a871117f6119418086d3015602a412640138046043a007c1030229000e09480df008a0bb4083801d110e236c00c88210252245c001833b001d000e0948917003a221c46d80191042000c007c0991149)) (q (ReplayFast.packedGroup 4 0x4e0218332801b002400c400180020032008cb41001f05fc27440098012008c699881a801300ac01080030036176c0028001001a002c16486530ce2001c0248595001e1f94004801509aa2a2c065815711760f1c043806700b60ecc052400f800616542ed800d0066002c00286530a5e13fc0dc8cb9007e005444c400b800a00040068197003600140058003002e00042ef800f00ba1e943d689a113ae1df4008802d000a194c01280028023000c005801b000a005c000800d001e01743d6877d0086177c18b81eb005a00040068043029e2052007c00b002e0014000801b003a12ac27f87e5001e227c171802b0036001432980030bbe17fc32280111a02302c4ee89d705660aec1b8856307962e3a007c02b0036002c00e84ff0fca23b400b80050002003400782c30bce004a00ec01b000a002c32980170006177c48881b90f4a26844eb801d004b22641718169075e0d0a00ec0030036177c002800b0ca606e447287dd001e00aa005c005000200340cb802b000a00040068017003a009400d80030bbe31e4013878709821a7c6c9800b1c55009e01284f90bde0e7c1f889db01ca3822012c91d073e0fc44ed86ab0eb5007600280010112051400d84ab0056000c00d85df0116001200bc003000a005c3298049040e0e0c00e801a8047) (ReplayFast.packedGroup 3 0x190012002c00280070092000400c8003003600ac00f800d0ca613542ed8514801b006400284490bde1304008800f08be0eda000c00500021a7c00680131a820062009c019000a194c001801b0bb6004c33985150055004e001801b0bb6002c00c800700920c9c0028653005617fc2bf400d801a004c0198332802700340158013104e00640028653000620942ed881509f231e440e81f90f0d004e019800d802600ac1fc800d0086209c4058019000a194c00187bf0b2a002c0038049104a0b4c2ed80150ce616a4293812314ba20742af8e3101ad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296177 : (runProg 6 (evenMask 217) (s2296177,get4 s2296177 0) p2296177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h58 h60 h64 h84 h92 h122 h123 h124
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u124 (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) 124)
  have u116 := (R u124 (R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have good : Claims4 f s2296177 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3937,(R u1 Z5 1),(R u1 Z5 1)⟩,Z871,Z1612,Z2813⟩,⟨⟨(R u71 Z321 71),Z4025,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1123,(R u101 Z1934 101),(R Z3209 u122 122)⟩,⟨⟨Z491,(R Z4095 u120 120),Z491,Z491⟩,(R Z1311 u58 58),(R u44 Z2236 44),Z3525⟩,⟨Z702,Z1517,Z2437,Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3954 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,Z932,(R u37 (R u1 Z1678 1) 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z369 71),Z4042,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z538,Z4114,Z538,Z538⟩,Z1363,(R u101 Z2317 101),Z3589⟩,⟨(R u71 Z742 71),Z1540,(R (R Z2537 u114 114) u115 115),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3972,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R Z1763 u114 114),(R u121 Z2944 121)⟩,⟨⟨Z440,(R Z4059 u114 114),Z440,Z440⟩,(R Z1205 u20 20),(R u121 Z2093 121),Z3372⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4132,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1406,Z2361,Z3654⟩,⟨Z778,Z1563,(R u37 Z2716 37),Z3896⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4008,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1072 u69 69),(R u101 Z1892 101),(R u121 Z3132 121)⟩,⟨⟨Z472,Z4077,Z472,Z472⟩,(R u57 Z1254 57),Z2170,Z3434⟩,⟨⟨Z652,Z4151,Z652,Z652⟩,Z1500,Z2389,Z3756⟩,⟨Z809,Z1590,Z2767,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,(R Z1628 u64 64),Z2832⟩,⟨⟨(R u71 Z330 71),(R Z4029 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1127,(R u101 Z1939 101),(R Z3234 u64 64)⟩,⟨⟨Z503,Z4101,Z503,Z503⟩,Z1319,Z2276,Z3563⟩,⟨(R u7 Z707 7),Z1527,(R u128 Z2464 128),Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3959,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z944 84),(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z392 1),(R Z4046 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1174 71),Z2027,Z3321⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,Z1367,Z2332,Z3610⟩,⟨(R u71 Z749 71),Z1546,(R (R Z2565 u52 52) u58 58),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3976 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R (R Z1814 u100 100) u115 115),(R u57 Z3012 57)⟩,⟨⟨Z450,Z4064,Z450,Z450⟩,(R u84 Z1219 84),(R u121 Z2106 121),Z3384⟩,⟨⟨Z606,(R Z4136 u120 120),Z606,Z606⟩,Z1470,Z2370,Z3666⟩,⟨Z788,Z1572,(R u101 Z2742 101),Z3902⟩⟩,⟨⟨⟨Z289,(R Z4012 u115 115),Z289,Z289⟩,Z1087,(R u101 Z1899 101),(R u121 Z3144 121)⟩,⟨⟨Z478,Z4082,Z478,Z478⟩,(R u121 Z1271 121),(R (R Z2217 u108 108) u123 123),Z3449⟩,⟨⟨Z678,(R Z4156 u114 114),Z678,Z678⟩,Z1504,Z2404,Z3763⟩,⟨(R u1 Z823 1),Z1595,Z2771,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z891 84),(R Z1632 u64 64),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨Z334,Z4034,Z334,Z334⟩,(R u7 Z1139 7),Z1958,(R u128 Z3241 128)⟩,⟨⟨Z519,(R Z4105 u100 100),Z519,Z519⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2291 37),Z3570⟩,⟨(R u7 Z716 7),Z1532,(R Z2483 u108 108),Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3964,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z999 84),Z1728,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z405 1),Z4051,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1184,Z2052,Z3327⟩,⟨⟨Z573,(R Z4122 u115 115),Z573,Z573⟩,(R Z1388 u92 92),Z2343,Z3616⟩,⟨Z761,Z1554,(R Z2615 u52 52),Z3879⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4000,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1050,(R u37 Z1873 37),Z3105⟩,⟨⟨Z457,Z4068,Z457,Z457⟩,Z1235,(R u44 Z2130 44),Z3390⟩,⟨⟨Z628,(R Z4141 u114 114),Z628,Z628⟩,Z1490,Z2375,Z3715⟩,⟨Z796,Z1581,Z2754,Z3906⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4017,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1100,(R u37 Z1906 37),Z3158⟩,⟨⟨Z482,Z4087,Z482,Z482⟩,(R u121 Z1279 121),(R Z2222 u123 123),Z3491⟩,⟨⟨Z685,(R Z4161 u115 115),Z685,Z685⟩,Z1509,Z2420,Z3778⟩,⟨(R u65 Z847 65),Z1601,(R (R Z2800 u114 114) u120 120),(R Z3927 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3950,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z902 84),(R Z1653 u92 92),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z4038 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1974 7) 37),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z525,(R (R Z4109 u100 100) u115 115),Z525,Z525⟩,Z1342,(R u101 Z2307 101),Z3579⟩,⟨(R u7 Z725 7),Z1536,(R u57 Z2497 57),Z3839⟩⟩,⟨⟨⟨Z87,(R Z3968 u100 100),Z87,Z87⟩,(R u116 (R u84 Z1006 84) 116),Z1756,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z422 65),Z4055,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1197,(R u57 Z2070 57),Z3339⟩,⟨⟨(R Z594 u108 108),Z4128,(R Z594 u108 108),(R Z594 u108 108)⟩,(R (R Z1392 u92 92) u123 123),Z2348,Z3632⟩,⟨Z772,Z1558,(R u37 Z2703 37),Z3883⟩⟩,⟨⟨⟨Z247,Z4004,Z247,Z247⟩,Z1058,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57)⟩,⟨⟨Z462,Z4072,Z462,Z462⟩,(R u57 Z1245 57),(R (R Z2166 u108 108) u122 122),Z3424⟩,⟨⟨Z644,Z4146,Z644,Z644⟩,Z1496,Z2381,Z3746⟩,⟨Z801,Z1585,Z2762,Z3910⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4021,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1105,(R u37 Z1914 37),(R Z3182 u64 64)⟩,⟨⟨Z486,(R Z4091 u114 114),Z486,Z486⟩,Z1296,(R u44 Z2228 44),Z3501⟩,⟨Z694,Z1513,Z2432,Z3786⟩,⟨(R u65 Z856 65),Z1606,Z2806,(R Z3931 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3938,(R u1 Z9 1),(R u1 Z9 1)⟩,Z873,Z1614,Z2815⟩,⟨⟨(R u71 Z322 71),Z4026,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1124,(R u101 Z1936 101),Z3211⟩,⟨⟨Z493,(R Z4096 u120 120),Z493,Z493⟩,(R Z1312 u58 58),(R u44 Z2238 44),Z3531⟩,⟨Z703,Z1518,(R u44 Z2440 44),Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3955 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,Z935,(R u101 (R u65 Z1692 65) 101),(R u57 Z2920 57)⟩,⟨⟨Z386,Z4043,Z386,Z386⟩,(R u71 Z1169 71),Z2011,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z540,Z4115,Z540,Z540⟩,Z1364,(R u101 Z2320 101),Z3591⟩,⟨(R u71 Z745 71),Z1543,Z2560,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3973,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,Z1765,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z443,(R Z4060 u115 115),Z443,Z443⟩,(R u84 Z1209 84),(R u121 Z2096 121),Z3373⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,(R (R Z1418 u20 20) u60 60),Z2362,Z3661⟩,⟨Z780,Z1566,Z2722,Z3897⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4009,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1075 u69 69),(R u101 Z1895 101),(R u121 Z3138 121)⟩,⟨⟨Z473,Z4078,Z473,Z473⟩,(R u121 Z1265 121),(R u44 Z2175 44),Z3439⟩,⟨⟨Z665,Z4152,Z665,Z665⟩,Z1501,Z2392,Z3757⟩,⟨Z811,Z1591,Z2768,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3943,(R u65 Z21 65),(R u65 Z21 65)⟩,Z884,(R Z1629 u64 64),Z2847⟩,⟨⟨(R u71 Z331 71),(R Z4030 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1128,(R u101 Z1940 101),(R Z3235 u64 64)⟩,⟨⟨Z505,Z4102,Z505,Z505⟩,Z1331,(R u37 Z2278 37),Z3564⟩,⟨(R u7 Z710 7),Z1528,Z2465,Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3961,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z945 84),Z1712,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z396 1),Z4048,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1175 71),Z2028,Z3322⟩,⟨⟨Z547,Z4119,Z547,Z547⟩,Z1378,Z2335,Z3613⟩,⟨(R u71 Z751 71),Z1550,(R Z2566 u58 58),Z3876⟩⟩,⟨⟨⟨Z159,Z3978,Z159,Z159⟩,(R Z1044 u5 5),(R u44 Z1820 44),(R u57 Z3013 57)⟩,⟨⟨Z452,Z4065,Z452,Z452⟩,(R u84 Z1220 84),Z2117,Z3385⟩,⟨⟨Z609,Z4138,Z609,Z609⟩,Z1472,Z2372,Z3670⟩,⟨Z790,Z1574,(R u101 Z2745 101),Z3903⟩⟩,⟨⟨⟨Z290,(R Z4013 u120 120),Z290,Z290⟩,Z1088,(R u101 Z1901 101),(R u121 Z3149 121)⟩,⟨⟨Z479,Z4084,Z479,Z479⟩,(R u121 Z1274 121),(R (R Z2219 u108 108) u123 123),Z3458⟩,⟨⟨Z679,(R Z4157 u114 114),Z679,Z679⟩,Z1505,Z2408,Z3764⟩,⟨(R u1 Z828 1),Z1597,Z2773,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z892 84),(R u128 Z1642 128),Z2869⟩,⟨⟨(R u7 Z342 7),Z4035,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1141 7),(R u37 (R u7 Z1962 7) 37),(R u128 Z3247 128)⟩,⟨⟨Z520,(R Z4106 u100 100),Z520,Z520⟩,(R Z1339 u122 122),(R u37 Z2294 37),Z3572⟩,⟨(R u7 Z719 7),Z1533,Z2488,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3965,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u116 (R u84 Z1000 84) 116),Z1729,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z415 65),Z4052,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1186,(R (R Z2058 u100 100) u120 120),Z3328⟩,⟨⟨Z574,(R Z4123 u115 115),Z574,Z574⟩,(R (R Z1389 u92 92) u123 123),Z2345,Z3617⟩,⟨Z764,Z1555,(R Z2616 u52 52),Z3880⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4001,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1051,(R u37 Z1875 37),(R u57 Z3106 57)⟩,⟨⟨Z458,Z4069,Z458,Z458⟩,(R u57 Z1239 57),(R Z2142 u58 58),Z3412⟩,⟨⟨Z631,(R Z4142 u115 115),Z631,Z631⟩,Z1493,Z2376,Z3716⟩,⟨Z797,Z1582,Z2755,Z3907⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4018,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1102,(R u37 Z1907 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z483,Z4088,Z483,Z483⟩,(R u121 Z1280 121),(R u44 Z2224 44),Z3495⟩,⟨⟨Z687,(R Z4163 u120 120),Z687,Z687⟩,Z1510,Z2427,Z3780⟩,⟨(R u65 Z849 65),Z1602,(R (R Z2801 u114 114) u120 120),(R Z3928 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z904 84),(R u37 (R u1 Z1666 1) 37),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z362 71),Z4039,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1988 71) 101),(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z526,(R (R Z4110 u100 100) u120 120),Z526,Z526⟩,Z1343,(R u101 Z2310 101),Z3581⟩,⟨(R u71 Z733 71),Z1537,(R u57 Z2499 57),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u116 (R u84 Z1012 84) 116),(R (R Z1759 u100 100) u114 114),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z424 65),Z4056,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1198,(R u57 Z2074 57),Z3341⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4129,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1395,Z2349,Z3635⟩,⟨Z774,Z1559,(R u37 Z2710 37),Z3884⟩⟩,⟨⟨⟨Z261,(R Z4005 u100 100),Z261,Z261⟩,Z1060,(R u101 Z1889 101),(R u57 Z3116 57)⟩,⟨⟨Z467,(R Z4073 u114 114),Z467,Z467⟩,(R u57 Z1248 57),(R (R Z2167 u108 108) u122 122),Z3425⟩,⟨⟨(R Z647 u69 69),(R Z4147 u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1497,Z2382,Z3750⟩,⟨Z802,Z1586,Z2764,Z3914⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4022 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1107,Z1931,(R Z3183 u58 58)⟩,⟨⟨Z487,(R Z4092 u114 114),Z487,Z487⟩,Z1302,(R u44 Z2230 44),Z3505⟩,⟨Z699,Z1514,Z2434,Z3787⟩,⟨Z859,Z1607,Z2807,(R Z3932 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,Z881,Z1617,Z2817⟩,⟨⟨(R u71 Z327 71),Z4027,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1125,(R u101 Z1937 101),(R Z3232 u64 64)⟩,⟨⟨Z496,Z4099,Z496,Z496⟩,(R Z1313 u58 58),(R u44 Z2241 44),Z3534⟩,⟨Z704,Z1519,(R u44 Z2446 44),Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3956 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z938 u20 20),(R u101 (R u65 Z1698 65) 101),(R u57 Z2921 57)⟩,⟨⟨Z387,(R Z4044 u114 114),Z387,Z387⟩,(R u71 Z1171 71),Z2023,Z3317⟩,⟨⟨Z541,Z4116,Z541,Z541⟩,Z1365,Z2325,Z3593⟩,⟨(R u71 Z746 71),Z1544,(R (R Z2562 u52 52) u58 58),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3974 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,Z1773,(R u57 Z3010 57)⟩,⟨⟨Z446,(R Z4061 u120 120),Z446,Z446⟩,Z1210,(R u121 Z2100 121),Z3375⟩,⟨⟨Z602,(R Z4134 u114 114),Z602,Z602⟩,Z1447,Z2365,Z3663⟩,⟨Z785,Z1568,(R u101 Z2732 101),Z3898⟩⟩,⟨⟨⟨Z285,Z4010,Z285,Z285⟩,Z1076,(R u101 Z1896 101),(R u121 Z3142 121)⟩,⟨⟨Z476,(R Z4079 u100 100),Z476,Z476⟩,(R u121 Z1268 121),Z2183,Z3441⟩,⟨⟨Z675,(R (R Z4153 u114 114) u115 115),Z675,Z675⟩,Z1502,Z2394,Z3759⟩,⟨(R u1 Z814 1),Z1592,Z2769,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3944,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z885 u20 20),(R Z1630 u64 64),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨(R u71 Z332 71),Z4032,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1129,(R u101 Z1941 101),(R Z3236 u64 64)⟩,⟨⟨Z514,(R Z4103 u100 100),Z514,Z514⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2281 37),Z3566⟩,⟨(R u7 Z713 7),Z1529,(R u128 Z2471 128),Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3962,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z948 84),Z1724,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z398 1),Z4049,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1177,Z2030,Z3324⟩,⟨⟨(R u44 Z550 44),(R Z4120 u114 114),(R u44 Z550 44),(R u44 Z550 44)⟩,Z1381,Z2339,Z3614⟩,⟨Z758,Z1552,(R (R Z2567 u52 52) u58 58),Z3877⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3979,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1046 u5 5),(R u44 Z1833 44),(R u57 Z3014 57)⟩,⟨⟨Z454,Z4066,Z454,Z454⟩,Z1222,Z2124,Z3386⟩,⟨⟨(R Z621 u5 5),Z4139,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1487,Z2373,Z3677⟩,⟨Z791,Z1579,Z2748,Z3904⟩⟩,⟨⟨⟨Z293,Z4015,Z293,Z293⟩,Z1094,(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121)⟩,⟨⟨Z480,Z4085,Z480,Z480⟩,(R u121 Z1276 121),(R (R Z2220 u108 108) u123 123),Z3469⟩,⟨⟨Z680,(R (R Z4158 u115 115) u120 120),Z680,Z680⟩,Z1506,Z2409,Z3775⟩,⟨(R u65 Z840 65),Z1598,Z2788,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3948 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z895,(R u128 Z1648 128),Z2875⟩,⟨⟨(R u7 Z343 7),Z4036,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1143 7),(R u37 (R u7 Z1971 7) 37),(R Z3263 u123 123)⟩,⟨⟨Z522,(R Z4107 u100 100),Z522,Z522⟩,(R (R Z1340 u92 92) u122 122),Z2299,Z3574⟩,⟨(R u7 Z720 7),Z1534,(R u57 Z2490 57),Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3966,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1002 84),Z1732,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z418 65),(R Z4053 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1191,Z2064,Z3331⟩,⟨⟨Z577,(R Z4124 u120 120),Z577,Z577⟩,(R (R Z1390 u92 92) u123 123),Z2346,Z3619⟩,⟨Z768,Z1556,(R Z2618 u52 52),Z3881⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4002,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1053,(R u37 Z1879 37),(R u57 Z3110 57)⟩,⟨⟨Z459,Z4070,Z459,Z459⟩,(R u57 Z1242 57),Z2148,Z3415⟩,⟨⟨Z635,(R Z4143 u120 120),Z635,Z635⟩,Z1494,Z2378,Z3727⟩,⟨Z798,Z1583,Z2757,Z3908⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4019,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1103,(R u37 Z1912 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z484,Z4089,Z484,Z484⟩,Z1288,(R u44 Z2225 44),Z3496⟩,⟨⟨Z689,(R Z4164 u120 120),Z689,Z689⟩,Z1511,Z2429,Z3783⟩,⟨(R u65 Z851 65),Z1603,(R (R Z2802 u114 114) u120 120),(R Z3929 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3952,Z35,Z35⟩,Z907,(R u37 (R u1 Z1672 1) 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4040,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1997 71) 101),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z529,(R Z4112 u100 100),Z529,Z529⟩,Z1346,(R u101 Z2311 101),Z3582⟩,⟨(R u71 Z736 71),Z1538,(R u57 Z2503 57),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3970,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u116 (R u84 Z1015 84) 116),(R (R Z1761 u100 100) u114 114),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z427 65),Z4057,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1202,(R u57 Z2076 57),Z3353⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4130,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1397,Z2351,Z3645⟩,⟨Z775,Z1560,(R u37 Z2712 37),Z3886⟩⟩,⟨⟨⟨Z264,Z4006,Z264,Z264⟩,Z1064,(R u101 Z1890 101),(R u57 Z3117 57)⟩,⟨⟨Z469,(R Z4074 u115 115),Z469,Z469⟩,(R u57 Z1251 57),(R Z2168 u122 122),Z3427⟩,⟨⟨(R Z649 u69 69),(R Z4148 u115 115),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1498,Z2385,Z3752⟩,⟨Z803,Z1588,Z2765,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4023,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1109,(R u101 Z1932 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z488,(R Z4093 u115 115),Z488,Z488⟩,Z1305,(R u44 Z2232 44),Z3519⟩,⟨Z700,Z1515,Z2435,Z3789⟩,⟨Z864,Z1608,Z2808,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z882,Z1623,Z2824⟩,⟨⟨(R u71 Z328 71),(R Z4028 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1126,(R u101 Z1938 101),(R Z3233 u64 64)⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,(R Z1314 u58 58),(R (R u44 Z2246 44) u60 60),Z3545⟩,⟨Z705,Z1520,(R Z2459 u64 64),Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3958,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z940 u20 20),(R u101 (R u65 Z1703 65) 101),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z389 1),(R Z4045 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),Z2025,Z3319⟩,⟨⟨Z545,Z4117,Z545,Z545⟩,Z1366,Z2329,Z3596⟩,⟨(R u71 Z748 71),Z1545,(R (R Z2563 u52 52) u58 58),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3975 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1030,Z1787,(R u57 Z3011 57)⟩,⟨⟨Z447,Z4063,Z447,Z447⟩,(R u84 Z1213 84),(R u121 Z2102 121),Z3382⟩,⟨⟨Z605,(R Z4135 u115 115),Z605,Z605⟩,Z1469,Z2368,Z3665⟩,⟨Z787,Z1569,(R u101 Z2736 101),Z3901⟩⟩,⟨⟨⟨Z287,(R Z4011 u114 114),Z287,Z287⟩,Z1077,(R u101 Z1898 101),(R u121 Z3143 121)⟩,⟨⟨Z477,(R Z4080 u100 100),Z477,Z477⟩,(R u121 Z1270 121),Z2196,Z3443⟩,⟨⟨Z676,(R (R Z4154 u114 114) u120 120),Z676,Z676⟩,Z1503,Z2401,Z3762⟩,⟨(R u1 Z817 1),Z1594,Z2770,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z887 u20 20),(R Z1631 u64 64),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4033,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1135 7),Z1957,(R u128 Z3240 128)⟩,⟨⟨Z515,(R Z4104 u100 100),Z515,Z515⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2285 37),Z3568⟩,⟨(R u7 Z714 7),Z1531,(R u128 Z2477 128),Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3963,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z969 u115 115),Z1726,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z404 1),Z4050,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1182,Z2031,Z3325⟩,⟨⟨Z567,(R Z4121 u114 114),Z567,Z567⟩,Z1384,Z2341,Z3615⟩,⟨Z759,Z1553,Z2607,Z3878⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3999,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1049 u5 5),(R Z1841 u52 52),(R u57 Z3015 57)⟩,⟨⟨Z456,(R Z4067 u100 100),Z456,Z456⟩,(R u84 Z1225 84),(R u44 Z2128 44),Z3388⟩,⟨⟨(R Z625 u5 5),Z4140,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1489,Z2374,Z3710⟩,⟨Z795,Z1580,Z2753,Z3905⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4016,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1098,Z1905,Z3155⟩,⟨⟨Z481,Z4086,Z481,Z481⟩,(R u121 Z1277 121),(R (R Z2221 u108 108) u123 123),Z3488⟩,⟨⟨Z682,(R Z4160 u115 115),Z682,Z682⟩,Z1507,Z2415,Z3776⟩,⟨(R u65 Z843 65),Z1600,Z2799,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3949,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z901 84),(R u128 Z1652 128),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4037,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1973 7) 37),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z523,(R (R Z4108 u100 100) u114 114),Z523,Z523⟩,Z1341,(R u101 Z2304 101),Z3575⟩,⟨(R u7 Z723 7),Z1535,(R u57 Z2493 57),Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3967,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u116 (R u84 Z1003 84) 116),Z1734,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z421 65),Z4054,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1196,(R u57 Z2067 57),Z3333⟩,⟨⟨(R Z593 u92 92),(R Z4125 u120 120),(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1391 u92 92) u123 123),Z2347,Z3620⟩,⟨Z770,Z1557,(R Z2619 u52 52),Z3882⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4003,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1054,(R u37 Z1880 37),(R u57 Z3111 57)⟩,⟨⟨Z460,Z4071,Z460,Z460⟩,(R u57 Z1244 57),(R (R Z2164 u108 108) u122 122),Z3422⟩,⟨⟨Z637,Z4145,Z637,Z637⟩,Z1495,Z2379,Z3733⟩,⟨Z799,Z1584,Z2758,Z3909⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4020,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1104,(R u37 Z1913 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z485,Z4090,Z485,Z485⟩,Z1290,(R u44 Z2227 44),Z3500⟩,⟨⟨Z693,Z4167,Z693,Z693⟩,Z1512,Z2430,Z3784⟩,⟨(R u65 Z853 65),Z1604,(R (R Z2805 u114 114) u120 120),(R Z3930 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3953,(R u1 Z38 1),(R u1 Z38 1)⟩,Z917,(R u37 (R u1 Z1677 1) 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4041,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R u101 (R u71 Z1999 71) 101),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z535,(R Z4113 u100 100),Z535,Z535⟩,Z1362,(R u101 Z2313 101),Z3583⟩,⟨(R u71 Z739 71),Z1539,(R u121 Z2532 121),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3971,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1017 84) u92 92),(R (R Z1762 u100 100) u114 114),(R u121 Z2943 121)⟩,⟨⟨Z436,Z4058,Z436,Z436⟩,(R Z1203 u20 20),(R u57 Z2080 57),Z3357⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4131,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1400,Z2359,Z3651⟩,⟨Z777,Z1562,(R u37 Z2714 37),Z3895⟩⟩,⟨⟨⟨Z267,Z4007,Z267,Z267⟩,Z1067,(R u101 Z1891 101),(R u57 Z3118 57)⟩,⟨⟨Z470,(R Z4075 u120 120),Z470,Z470⟩,(R u57 Z1253 57),(R (R Z2169 u108 108) u122 122),Z3433⟩,⟨⟨(R Z651 u69 69),(R Z4149 u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1499,Z2388,Z3754⟩,⟨Z808,Z1589,Z2766,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4024,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1121,(R u101 Z1933 101),(R u128 Z3200 128)⟩,⟨⟨Z490,(R Z4094 u115 115),Z490,Z490⟩,(R Z1310 u58 58),(R u44 Z2234 44),Z3524⟩,⟨Z701,Z1516,(R u44 Z2436 44),Z3792⟩,⟨Z869,Z1611,Z2811,Z3936⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296177 ok2296177)
