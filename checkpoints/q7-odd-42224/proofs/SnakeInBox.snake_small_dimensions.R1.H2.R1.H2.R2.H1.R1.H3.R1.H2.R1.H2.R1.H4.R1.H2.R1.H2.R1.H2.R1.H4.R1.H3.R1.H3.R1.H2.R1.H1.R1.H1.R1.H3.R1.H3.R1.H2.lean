import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2479496 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125358687682646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8855234388183685070992) (lf 105784551419033653416149022) (lf 3440961)) (node (lf 1269907) (lf 106115691405495) (lf 860261) (lf 3473789)) (node (lf 10805829783) (lf 12175328519692063703106) (lf 1974385) (lf 123155772080156)) (node (lf 11342766217) (lf 1777753) (lf 3227907) (lf 138550679928886))) (node (node (node (lf 1368199) (lf 139653412798566) (lf 1368199) (lf 1368199)) (lf 1396149973036711958) (lf 123710025113761) (lf 3391829)) (node (lf 84023517438318590189256710) (lf 1581121) (lf 8255299691) (lf 12483354682)) (node (lf 106113677910169) (lf 15906513101) (lf 1007699) (lf 123156577386536)) (node (lf 1417261) (lf 5973385241) (lf 3211535) (lf 13893107776))) (node (node (lf 42334217805837) (lf 11585104751532957909034) (lf 57731139264581) (lf 3228003)) (node (lf 14563877015) (lf 581699) (lf 139104396091627) (lf 16107044871)) (node (lf 1400995) (lf 6510223437) (lf 8389615675) (lf 125355869110316)) (node (lf 11879702699) (lf 14832853147) (lf 3490077) (lf 15301640259))) (node (node (lf 1140957193) (lf 105565599924380) (lf 13208364209916567371846) (lf 3342703)) (node (lf 1286173) (lf 1630279) (lf 9298226494919463764140) (lf 117657945423896)) (node (lf 56628540137507) (lf 12544200349672429731908) (lf 140203773386943) (lf 15435874356)) (node (lf 91882494649641645491191824) (lf 123709890928797) (lf 3391797) (lf 15302516836)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 123710025195679) (lf 3424585)) (node (lf 14295474323) (lf 106115691372719) (lf 7584161833) (lf 3277185)) (node (lf 12819095703) (lf 1925325) (lf 132507192107241) (lf 138548935098396)) (node (lf 15637815465) (lf 48934106603545) (lf 3350935) (lf 12482895930))) (node (node (lf 22541666164741) (lf 12819292327) (lf 123709622460577) (lf 3359063)) (node (lf 100615985504407) (lf 12953575609) (lf 16040943787) (lf 1695751)) (node (lf 123705863938201) (lf 14832738445) (lf 679987) (lf 138549740404776)) (node (lf 1450157) (lf 729113) (lf 3326223) (lf 125357211287616))) (node (node (lf 9961593105864873607174) (lf 12819325099) (lf 1603338648727339076) (lf 3457381)) (node (lf 119307817394313) (lf 1630403) (lf 139104127639725) (lf 17046757502)) (node (lf 15369347241) (lf 132505178579089) (lf 2072701) (lf 139649520484396)) (node (lf 16040452267) (lf 68725718605853) (lf 3457315) (lf 16107724912))) (node (node (lf 5436219409) (lf 138551351410844) (lf 1071984270166769830) (lf 3375481)) (node (lf 1279072873855819788) (lf 5973270597) (lf 132507192090855) (lf 131951596797976)) (node (lf 100616656707747) (lf 14832836821) (lf 1040481) (lf 102266795671606)) (node (lf 132503030849705) (lf 139103053717709) (lf 3522869) (lf 16912449615)))) (node (node (node (node (lf 1170973287317045253) (lf 138553498501216) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 20669964338) (lf 8265145767599913156766) (lf 3195211)) (node (lf 14228357266) (lf 140200686117023) (lf 128108608659625) (lf 10470088732)) (node (lf 18144022470681) (lf 1925315) (lf 132507191877809) (lf 100066832859176)) (node (lf 32438747504683) (lf 729175) (lf 3482023) (lf 123157785346106))) (node (node (lf 1677860873) (lf 106115288719513) (lf 1013431976446263456) (lf 3539287)) (node (lf 7896026205551422750854) (lf 106115691323553) (lf 68726792478765) (lf 14228185172)) (node (lf 123705863905425) (lf 647239) (lf 2089143) (lf 102266124582956)) (node (lf 15906218125) (lf 123159866687700) (lf 3277079) (lf 139650862661696))) (node (node (lf 1695889) (lf 12953542813) (lf 15906709733) (lf 3408231)) (node (lf 32437673631771) (lf 6778691653) (lf 139104396091597) (lf 10200973336)) (node (lf 1368103) (lf 1080978823360118928) (lf 2089087) (lf 548916)) (node (lf 8781505959783715651750) (lf 68725718556701) (lf 3408169) (lf 17047249022))) (node (node (lf 14026940553) (lf 35738356211743) (lf 7047274597) (lf 3473785)) (node (lf 1286285) (lf 7047012361) (lf 132507192058031) (lf 94568469331996)) (node (lf 8486285992611741450374) (lf 1761367) (lf 1024065) (lf 12214460470)) (node (lf 106114751766673) (lf 9298167940976811344028) (lf 3506487) (lf 117661971955796)))) (node (node (node (node (lf 319495) (lf 138553766936676) (lf 319495) (lf 319495)) (lf 1499191) (lf 123710025212121) (lf 3440973)) (node (lf 30238650343447) (lf 140200551833775) (lf 128108541542568) (lf 425991)) (node (lf 53328528777233) (lf 6241755205) (lf 1085498367919390896) (lf 11274936360)) (node (lf 129204361732267) (lf 6510288981) (lf 3547567) (lf 138550948364346))) (node (node (lf 83572548509830) (lf 105565532897432) (lf 7181492323) (lf 3277151)) (node (lf 10330573015638421454856) (lf 106115288670369) (lf 59930162339885) (lf 15033491552)) (node (lf 1335331) (lf 1695943) (lf 860249) (lf 13892943916)) (node (lf 3154468903) (lf 6376087579) (lf 3408153) (lf 14362001475))) (node (node (lf 1695903) (lf 12953428125) (lf 1892455) (lf 3211631)) (node (lf 120407060603027) (lf 55531042021381) (lf 139104127590573) (lf 13087473688)) (node (lf 30239724216359) (lf 6107619411) (lf 14093884496544365527102) (lf 14227767348)) (node (lf 26941055115281) (lf 139103053766869) (lf 3457325) (lf 14362992726))) (node (node (lf 7674638256168252833928) (lf 69823216672815) (lf 7047274537) (lf 3219847)) (node (lf 4228112411) (lf 12101532535098593296392) (lf 8855513644349823500462) (lf 13087506460)) (node (lf 1333122667527872550) (lf 12617996333166656897046) (lf 7584096321) (lf 123157516910646)) (node (lf 132504104607913) (lf 1826911) (lf 3244351) (lf 131955623329876))))) (node (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 3691421747) (lf 105785658228184424664121374) (lf 3522881)) (node (lf 10403111059) (lf 106115691405487) (lf 7047258153) (lf 3539325)) (node (lf 12819112095) (lf 1695949) (lf 62129856946257) (lf 125354795368476)) (node (lf 15637749927) (lf 53332287348821) (lf 3252619) (lf 139650191573046))) (node (node (node (lf 1630343) (lf 138554572243056) (lf 1630343) (lf 1630343)) (lf 1396146124410372118) (lf 123709890961617) (lf 3473749)) (node (lf 84023517546408279781031942) (lf 4362592305) (lf 7181459499) (lf 12886007872)) (node (lf 123705863954585) (lf 14832738501) (lf 1007667) (lf 125355600674856)) (node (lf 1351139265060642828) (lf 794713) (lf 3244303) (lf 116561118134336))) (node (node (lf 9887797121270329483268) (lf 11585104751532957909018) (lf 59930430971973) (lf 3375461)) (node (lf 88520954929289) (lf 680003) (lf 132507057873069) (lf 16107233392)) (node (lf 11611218083) (lf 6510223377) (lf 8523833403) (lf 126455380754476)) (node (lf 12819243183) (lf 122060556427418) (lf 3522845) (lf 15302418532))) (node (node (lf 2214731785) (lf 138551351525548) (lf 13208364209916567371814) (lf 3482023)) (node (lf 1279072873855819802) (lf 6912925767) (lf 1957999) (lf 123155503644696)) (node (lf 56628540203047) (lf 1531274456747122770) (lf 140203706269886) (lf 16107044916)) (node (lf 106114751783085) (lf 139103322218701) (lf 3424565) (lf 15436734566)))) (node (node (node (node (lf 1597603) (lf 125359358771296) (lf 1597603) (lf 1597603)) (lf 3959840803) (lf 140202833862871) (lf 3457353)) (node (lf 14295474329) (lf 106115691372703) (lf 7584161833) (lf 3342721)) (node (lf 14966841503) (lf 1794255) (lf 132507192107217) (lf 139648446742556)) (node (lf 8560118009301034123400) (lf 6510288983) (lf 3391749) (lf 13893058618))) (node (node (lf 1677795333) (lf 12819292311) (lf 1013431976714764496) (lf 3408215)) (node (lf 118208171548823) (lf 12953575601) (lf 130857723322538) (lf 1105999)) (node (lf 123705863938193) (lf 15906480269) (lf 1666398938913718322) (lf 139649252048936)) (node (lf 1417357) (lf 123709622509781) (lf 3440913) (lf 126456722931776))) (node (node (lf 1187975) (lf 12819325083) (lf 1603340847750594628) (lf 3506533)) (node (lf 119309428007049) (lf 1613893) (lf 139104396091621) (lf 85772107743256)) (node (lf 11544101026) (lf 132506252353681) (lf 1711436586065690716) (lf 12214255668)) (node (lf 12819226791) (lf 53332555767837) (lf 3522851) (lf 16912449603))) (node (node (lf 82209907429036952849055752) (lf 1564735) (lf 1908841) (lf 3408249)) (node (lf 10805813403) (lf 7047012421) (lf 140203907735787) (lf 138548666662936)) (node (lf 100617059377319) (lf 14564368581) (lf 1040449) (lf 105565330604086)) (node (lf 132504104607919) (lf 139103053717661) (lf 3359031) (lf 16913129596)))) (node (node (node (node (lf 1105927) (lf 139653010145376) (lf 1105927) (lf 1105927)) (lf 20669964338) (lf 9371950412022486253726) (lf 3244363)) (node (lf 14228357272) (lf 140200551866551) (lf 132506789404841) (lf 11275395112)) (node (lf 18143888220177) (lf 1925339) (lf 132507057856721) (lf 102265856147496)) (node (lf 32438613270563) (lf 5973401625) (lf 3490053) (lf 125356808634426))) (node (node (lf 2751602697) (lf 101717107875993) (lf 1013430876934635680) (lf 3359067)) (node (lf 1253401) (lf 12953526449) (lf 68727060930661) (lf 14362001415)) (node (lf 123708011454617) (lf 778319) (lf 1892567) (lf 105564659515436)) (node (lf 1433647) (lf 119311374647448) (lf 3293463) (lf 1695811))) (node (node (lf 1302663) (lf 16980123835) (lf 15638241477) (lf 3457383)) (node (lf 32437539397651) (lf 5704818693) (lf 139104396091565) (lf 100065759117336)) (node (lf 25841275035683) (lf 5839167571) (lf 8523735135) (lf 1597492)) (node (lf 1450033) (lf 123709890978005) (lf 3457321) (lf 14227767375))) (node (node (lf 11879587985) (lf 34638576148527) (lf 57731273498665) (lf 3506553)) (node (lf 1810589) (lf 7046995977) (lf 140203907735727) (lf 10469408796)) (node (lf 8486322024707295297670) (lf 48934106587159) (lf 925793) (lf 13893025846)) (node (lf 132504104607917) (lf 9298167940976811278492) (lf 3522871) (lf 123159530176596)))) (node (node (node (node (lf 581639) (lf 139653278580836) (lf 581639) (lf 581639)) (lf 30239992635415) (lf 123710025212113) (lf 3178833)) (node (lf 47832447000599) (lf 140200551833759) (lf 1925227) (lf 1105972)) (node (lf 53330676293657) (lf 100344827939109294114897932) (lf 1085498367650955440) (lf 13892911144)) (node (lf 129204227498147) (lf 53332287332377) (lf 3383707) (lf 139650460008506))) (node (node (lf 92368641532038) (lf 101717040758936) (lf 6913024035) (lf 3293535)) (node (lf 1261056276323049480) (lf 869299194036617376) (lf 68726792233005) (lf 15301640199)) (node (lf 2886000675) (lf 1827023) (lf 25233784920) (lf 116559775957036)) (node (lf 4228243495) (lf 6107586587) (lf 3490073) (lf 14362894422))) (node (node (lf 1695919) (lf 16980123821) (lf 57731273482311) (lf 3244399)) (node (lf 120407194820755) (lf 125908377247941) (lf 130307497500845) (lf 10201194520)) (node (lf 56628003282983) (lf 5839151123) (lf 17114718431) (lf 14362001460)) (node (lf 62125695672361) (lf 121510733455517) (lf 3522861) (lf 15033172047))) (node (node (lf 1812127763) (lf 69823216672799) (lf 7047274537) (lf 3391869)) (node (lf 4228112407) (lf 12101532535098593280008) (lf 9372026984762365821102) (lf 13892812828)) (node (lf 1333122667058085896) (lf 12617969311018801217558) (lf 14167666970339222224960) (lf 125356540198966)) (node (lf 132503030800529) (lf 53332690034775) (lf 3277119) (lf 138552693194836))))) (node (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 3959857203) (lf 123710025195735) (lf 3547567)) (node (lf 10537345171) (lf 106115691405471) (lf 7047258153) (lf 3359103)) (node (lf 14966595743) (lf 1679555) (lf 62129856946225) (lf 126454307012636)) (node (lf 128105521160359) (lf 5973401685) (lf 3285391) (lf 105565599039546))) (node (node (node (lf 1122313) (lf 139654083887216) (lf 1122313) (lf 1122313)) (lf 1396149973036613654) (lf 123709890961569) (lf 3490133)) (node (lf 100615582834835) (lf 4362592289) (lf 16040960235) (lf 1105987)) (node (lf 123708011454623) (lf 15906480325) (lf 811091) (lf 126455112319016)) (node (lf 11879686315) (lf 6510288921) (lf 3260687) (lf 117660629778496))) (node (node (lf 112711552868493) (lf 11585104751532957843482) (lf 13134568226422340206660) (lf 3391845)) (node (lf 14563942553) (lf 811075) (lf 139104127639781) (lf 16912539772)) (node (lf 15369314467) (lf 101553901350691461298487312) (lf 8255266875) (lf 131952938975276)) (node (lf 16040468655) (lf 1810525) (lf 3178785) (lf 15436636262))) (node (node (lf 3288473609) (lf 138551351525532) (lf 13208337187768711561254) (lf 3359091)) (node (lf 10478164982626875817996) (lf 963883583311200390) (lf 110620845065368920025317422) (lf 125354526933016)) (node (lf 88858040197222780681601030) (lf 1531272257522516036) (lf 1040509) (lf 16912449588)) (node (lf 132503030849709) (lf 123709890863261) (lf 3473717) (lf 16107044943)))) (node (node (node (node (lf 106663500726406) (lf 126458870415456) (lf 106663500726406) (lf 106663500726406)) (lf 20669964338) (lf 123710025162911) (lf 3490121)) (node (lf 10470228114) (lf 140200686117047) (lf 860201) (lf 10200743943)) (node (lf 8191210140627843104918) (lf 1925327) (lf 132507192074449) (lf 94569274638376)) (node (lf 1400875) (lf 6510288983) (lf 3416479) (lf 116560715481146))) (node (node (lf 2751537157) (lf 855785096552431766) (lf 1013431976714764448) (lf 3473751)) (node (lf 118209782161559) (lf 12953575585) (lf 1941613) (lf 1695879)) (node (lf 123708011454621) (lf 1695823) (lf 2089191) (lf 11543150636)) (node (lf 1941677) (lf 123709622509721) (lf 3211543) (lf 131954281152576))) (node (node (lf 1302673) (lf 104466155389082) (lf 1603340847951945796) (lf 3539301)) (node (lf 7969822190145161576584) (lf 5704884293) (lf 132507057823949) (lf 92369177608216)) (node (lf 15302230178) (lf 1080987069898670284) (lf 16980484317) (lf 12482723892)) (node (lf 16040452263) (lf 68725987057693) (lf 3227943) (lf 16913031292))) (node (node (lf 10805715081) (lf 35738356244535) (lf 62129454243941) (lf 3424633)) (node (lf 1286299) (lf 4765294601) (lf 132507192090799) (lf 139648178307096)) (node (lf 127005338443943) (lf 14832804037) (lf 1024113) (lf 12214362166)) (node (lf 106114751766697) (lf 139103053652125) (lf 3408183) (lf 17046683727)))) (node (node (node (node (lf 73735) (lf 126459138850916) (lf 73735) (lf 73735)) (lf 20669964338) (lf 1843297) (lf 3260747)) (node (lf 1237015) (lf 140200551866543) (lf 132506789388457) (lf 11543085063)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 1085498367919587536) (lf 105564391079976)) (node (lf 58827831877675) (lf 5973401625) (lf 3514795) (lf 126456320278586))) (node (node (lf 2751668233) (lf 106115288604825) (lf 6913040483) (lf 3211615)) (node (lf 1261056276323049494) (lf 12953526433) (lf 62129722662957) (lf 14362402902)) (node (lf 123708011454609) (lf 909391) (lf 1892535) (lf 13087637548)) (node (lf 4228259887) (lf 1794139) (lf 3326231) (lf 14227767363))) (node (node (lf 1433735) (lf 16980074669) (lf 15906676933) (lf 3539303)) (node (lf 50031738724379) (lf 6778560517) (lf 132507057627309) (lf 102264782405656)) (node (lf 30239321546787) (lf 6107603027) (lf 8523735103) (lf 647220)) (node (lf 26941189365801) (lf 139103322218715) (lf 3522857) (lf 14228774996))) (node (node (lf 14027071633) (lf 34638576148511) (lf 7584161895) (lf 3539321)) (node (lf 1302559) (lf 12101532535098593296452) (lf 140203773485287) (lf 100066027552796)) (node (lf 1384489) (lf 52232641470487) (lf 925761) (lf 116560447045686)) (node (lf 132503030833297) (lf 9298154428528259072156) (lf 3359035) (lf 125358553464916)))) (node (node (node (node (lf 1122439) (lf 131956831289446) (lf 1122439) (lf 1122439)) (lf 34638307581975) (lf 123710025212065) (lf 3195219)) (node (lf 47832446984211) (lf 7084410014100092207262) (lf 7449976939) (lf 12214255623)) (node (lf 87046201075363972919820304) (lf 14027432133) (lf 1085497268139327664) (lf 116559507521576)) (node (lf 837765199746654370) (lf 729173) (lf 3195149) (lf 13087801408))) (node (node (lf 24740957921293) (lf 1531963) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 10805780631) (lf 1597507) (lf 110016824881924623630630988) (lf 15301927012)) (node (lf 10699552943005631823907) (lf 1958095) (lf 8389615723) (lf 117659287601196)) (node (lf 7449468967) (lf 104576584825608357357961242) (lf 3522841) (lf 15033172035))) (node (node (lf 927837191354318982) (lf 16980123805) (lf 61029942616103) (lf 3285391)) (node (lf 120409073868947) (lf 116561924366530) (lf 139104127393965) (lf 13892780056)) (node (lf 56628540153895) (lf 102157552558725185994768402) (lf 17114718399) (lf 15033172020)) (node (lf 35737416605713) (lf 123709890928845) (lf 3309873) (lf 15034081376))) (node (node (lf 5570224147) (lf 96114251527134608856825886) (lf 7584161893) (lf 3416479)) (node (lf 6375596055) (lf 745549) (lf 9372026984762097385646) (lf 116558702215196)) (node (lf 1333122667527872520) (lf 12617996333166656798742) (lf 3187075) (lf 126456051843126)) (node (lf 132504104607889) (lf 53332690001951) (lf 3350935) (lf 139652204838996))))) (node (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 3557187603) (lf 140202833862875) (lf 3408201)) (node (lf 14295441555) (lf 140200686117051) (lf 925801) (lf 3383707)) (node (lf 10671579287) (lf 1794253) (lf 7584211025) (lf 131951865233436)) (node (lf 11879653513) (lf 5973401685) (lf 3318163) (lf 13087752250))) (node (node (node (lf 1140924421) (lf 139654889193596) (lf 1140924421) (lf 1140924421)) (lf 105015642742935) (lf 123709890896033) (lf 3539285)) (node (lf 118207768879251) (lf 1441187619047604256) (lf 15906726059) (lf 1597575)) (node (lf 106113677893785) (lf 15906611405) (lf 811059) (lf 131952670539816)) (node (lf 1417387) (lf 6510288921) (lf 3293455) (lf 123158187999296))) (node (node (lf 112161730035853) (lf 11585104749883086422042) (lf 1603340847951945826) (lf 3424613)) (node (lf 14563877001) (lf 1614019) (lf 130307900350637) (lf 17046683655)) (node (lf 15369347235) (lf 132506252353741) (lf 8255135803) (lf 138550008840236)) (node (lf 12819226795) (lf 51133398294557) (lf 3359011) (lf 16107044931))) (node (node (lf 5435957257) (lf 138550948757660) (lf 13208364209916567142438) (lf 3252619)) (node (lf 1279072873654468620) (lf 1035941177349128326) (lf 110621361578709332567638062) (lf 126454038577176)) (node (lf 88859811084653856798556166) (lf 1531274456747122756) (lf 1040497) (lf 17046683700)) (node (lf 106114751783081) (lf 139103322218653) (lf 3506485) (lf 16107823216)))) (node (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 20669964338) (lf 140202833862815) (lf 3162443)) (node (lf 14228324498) (lf 140200686117039) (lf 132506789404901) (lf 10201653272)) (node (lf 1318945) (lf 1794243) (lf 132507192074417) (lf 11274715176)) (node (lf 25841543503907) (lf 53332287348761) (lf 3449251) (lf 117660227125306))) (node (node (lf 22541666230281) (lf 106115288719529) (lf 1013431976714698912) (lf 3490135)) (node (lf 6715326495144419672198) (lf 106115691389089) (lf 68726792478821) (lf 14227767303)) (node (lf 106113677861009) (lf 663631) (lf 2089175) (lf 100067101294636)) (node (lf 15906218125) (lf 123709622493337) (lf 3227927) (lf 138551351017536))) (node (node (lf 1433745) (lf 12953542829) (lf 130307766132933) (lf 3359079)) (node (lf 1269787) (lf 6778626117) (lf 132507057823917) (lf 94568200896536)) (node (lf 15302230184) (lf 1008921229322190992) (lf 16980476124) (lf 12885426228)) (node (lf 16040583343) (lf 51132995575837) (lf 3309863) (lf 17046683715))) (node (node (lf 11879456905) (lf 35738356211759) (lf 7047274597) (lf 3449251)) (node (lf 14832345243) (lf 5973270537) (lf 140203907735783) (lf 92369446043676)) (node (lf 127005875314855) (lf 120960776315076) (lf 1024097) (lf 13087719478)) (node (lf 132503030833321) (lf 8265136760400524181660) (lf 3473719) (lf 17047347326)))) (node (node (node (node (lf 188423) (lf 131956697071716) (lf 188423) (lf 188423)) (lf 2523189) (lf 53332690051105) (lf 3342667)) (node (lf 30238247673875) (lf 140200551866527) (lf 131957033582820) (lf 11543830572)) (node (lf 53328528777241) (lf 1679437) (lf 1085498367919587504) (lf 13087604776)) (node (lf 10994736874783114616866) (lf 6510288981) (lf 3522821) (lf 131953878499386))) (node (node (lf 92919001391241) (lf 105565532897448) (lf 7181475939) (lf 3244383)) (node (lf 1261056275853262856) (lf 12953460897) (lf 68726792429613) (lf 15033171975)) (node (lf 7084274890716363292816) (lf 1712335) (lf 1761463) (lf 11543371820)) (node (lf 7449485359) (lf 6376104027) (lf 3375385) (lf 14228676692))) (node (node (lf 1433759) (lf 16980074653) (lf 129757943210180) (lf 3178861)) (node (lf 10404369013426501148690) (lf 46734412128261) (lf 139104127590605) (lf 105563317338136)) (node (lf 56627600613411) (lf 5704933395) (lf 8523604031) (lf 1695796)) (node (lf 35737416605737) (lf 123709890977949) (lf 3309867) (lf 14362001487))) (node (node (lf 14027202705) (lf 69823216705591) (lf 860263) (lf 3187075)) (node (lf 2080595991) (lf 12101532535097922191368) (lf 140203773452463) (lf 105563585773596)) (node (lf 57727649128457) (lf 12617996333166656897094) (lf 794689) (lf 117659958689846)) (node (lf 106114751733905) (lf 9298167940976408625308) (lf 3440955) (lf 126458065109076)))) (node (node (node (node (lf 1237127) (lf 138553901154406) (lf 1237127) (lf 1237127)) (lf 1396149973036711974) (lf 123710025179345) (lf 3375445)) (node (lf 47832447049751) (lf 9371806279240076607646) (lf 7449960547) (lf 12214919222)) (node (lf 123705863954589) (lf 14832771277) (lf 1007715) (lf 117659019165736)) (node (lf 1053937981860438178) (lf 5973385241) (lf 3162383) (lf 12885549120))) (node (node (lf 24740957888517) (lf 11584834533905444192282) (lf 1876069) (lf 3514795)) (node (lf 10268893321) (lf 565315) (lf 132507057873125) (lf 15436144742)) (node (lf 1368227) (lf 1712209) (lf 8389615707) (lf 123156845821996)) (node (lf 7449600047) (lf 14967087323) (lf 3195163) (lf 15033983072))) (node (node (lf 1187857) (lf 16979959965) (lf 57731273252903) (lf 3309935)) (node (lf 837756402579759250) (lf 125358017388738) (lf 8855504637150434525356) (lf 116558433779736)) (node (lf 30239724199971) (lf 1744981) (lf 17114587327) (lf 15301640244)) (node (lf 62126769446953) (lf 139103322218709) (lf 3375413) (lf 15301640271))) (node (node (lf 1237139) (lf 96114251527134608588390430) (lf 7584161893) (lf 3441021)) (node (lf 10805829787) (lf 876635) (lf 9372022478413690945710) (lf 117658213859356)) (node (lf 11879653543) (lf 999917878962077846) (lf 3195139) (lf 131953610063926)) (node (lf 7084346957107568115856) (lf 69825364418591) (lf 3408193) (lf 123159664394326))))))
set_option maxRecDepth 524288 in
private def p2479496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11dc44bc39d112d255611a82bb12970a1c4a54953878a1dac10182110bce18fc312839d06c614bc1a987a490830c244204951873a14ea4a7c33d066e146a4a6c1f9050e0aea2dec35306f5163e2c785bc87ef15241af80f307e30fdc18383f0929703cc13345bd8b7a08524a4c52f0ffd25161d083c5042e17842f3867d0c7e19ac312836306a614ec2b2894507420f142f3863f0c4a0d8c1a988090bc219f4335853b08ee14cc41049478a5e20124a2c52f08ee14b4401494383f20aea4a0c6a100b924fe23b893d8a5a1eaa254c7b10a621daa1fdc4a9033d0d661ac83fb06ed24ee04d80b68c8b19ac33e8645089924e6268854e916708bc45949358a82152c2b684ad126924de43f83628c2f185c18049358a3a2092499c39b0419174621a84730e06174422349318406088a497c3d9078524b61a182f88b7b148c293854b0b7a111a495c4390876212a48cc099012e160a486c2d1123118862f086211157084c29483628ba722ac2e94681813608820f8c2e308c9078e0f881e300b9192623084e30a3116f63408648874b0e9448645998b3216f22d0c5a10091220e4568446841b083444180ba92530c7428e4927886a1182492c26b0575248e102885c92431ec42bb88128ce319c42e945918b22174a2f5c8670a75166e2f5846f0b36247e334853a92371494223489786a614ec44b8362908b211448d491d889222d41b246138c260c0248dc6210c8a244a440c8810c41174645385d0923310d42224917919e0d8a20bc417016911fe168847f089924561688913889214941b249118796243e1cb890e91470b44451490f85a20d9a486c1171211242e39581490e91242601a80ba920f215c3cd490584ba1ec2481c79b120322c433548ff8aea209247ec2110b1b17842c688fb8cd623e61ce88f788ee14ea47ac1f90a39185646783648b0b0c042c286148b7718fc2dd458f8bc617942c785910cfe1924479c54b0a3e111a477c15d043d21461d1853a8e0711cc0ae81788dfb057423d817a8c531a1c31444a7864e129c18a46f7825e07dc11a82ba8bf7169432e85fa820b0414039805c8d971be437d86cb08d61bf438084870e0e11dc38284810e0614b4385848d0dde15ac37b856503f21c24265851709d221442a746ff89d61bfa447c125026a231237fc4c10a2907a60f4805c8dfb15cc38386fd0aee1bda37ec6fd0ade1c2237ec6cb0dfa15a438546fd8dfa13bc23b87048dfb11ac296870508f211bc377888f0e051b2e29d88f30e1615ac2b485670aca1bdc38087070e121b2c37d86f9073a0e4437e86ff080a23ba365c381073a1bf41ef842d02660ea436548f38a7614bc1c886fe91e307f40f5805c91df0f7c2a784c109a20c52476c34b0861183e29083628afb15f4307830091d719e42bf449d893a127c22248e986a60de2033c2f700ce0bd2473c39f11cb0844294836491c7150c12048e189e607a428d48df839a07140c548dd84ee08822e0c1cb031516563088300852f16542e04295852a0a5c02e48db840a233a45bc7a909961eb2141c283116d23662b686e891af15dc2ba880e91ab0a3c148805c91a704fc0c548d18c4a16542f38216919f21fc10a489b91361c32466c4490c9216442f282168bff17fc10b48cb895a23261e2854e918f0c94191854e90b3080c42c48c589e60172461c4cb0a9d230641184d90a9d22fe003814c8ce3164433846818cc61a0245ec3810a7522ee21a846f089122b645686489173084c4308448916f0a1402e48b58c92198c31148b382d622ca0b4c1690459070e0e1810300b922ce144822c9163081442c48af83ce05ac0c548ad842a22ae2c885e48b8716642e145d98cc6176241cc8390c8922a60f3805c914f19f432245b3831604fc0a645878b0e16ca452c38711470d4c1b248a187960e641b345bf8cf216fa44fc8970a75227600380909137096c39445ff906a17fa44cc365112f214c3354895846a1d3a3dbc7b70019191e33786468f0f1e1c350800c912707e428b489183f2062a447c1f90996145a446c5eb0d0e16da445c0490602168433c86108be716642f946858d0e1a12336c66f0cd9041e32786688107041c04180ae91130844443c5990bd12216285842e91071784440c67d0b7121fe43585e6907f080c42d4665851a20fa295c6650a5521f60fc8121057516a623185270445162602485890b5121ee092813500b921e61078877870221d62f4853b0b3219d241fc235052207e402e8037107d21ce2f5859b10dd21c60fd8037031521be2ef820e90db08142a58211107a19fa435c5950c4919ee33e867a90d30d2c217486790ca19a2327c6870c9d219634385ea90c703a4071803f01a603442c1c001009215fc33c85a08b0300042c1858090c3179442fc6630c91217629d885b8cd621662c685e1041d215e102820e90ab080c10846038b32180a429c67d0c4121461ea83e30629213e026804f0539213621a8446907720ec29d484b80020c042c086670c2521261ef854e908f152c33d88458b1a210e335853a90830c4c1fa483f831604fc0b9483d8b1e178a41dc66b0b1a191422348398cfa19aa41bc66b106b19f42f0416f892605bc0c5483385a20d82188c311001920c6293821e905f0de42948220905b1fc41c687f290570e8c1c887fe905320a440a8475102d20a623e846f1039) (ReplayFast.packedGroup 6 0x1f14006462f8df2003230ec7c3001918663e8800c8c1b1c5c006460b8e6a0032187c30f00190af615e800c860b0c1400642c7858e0032024c63d0091181631e863a887b199c21e45cd8cce17322d7c6670b5d0d7633c835c8b2b19e42ca457f8cf215fa2cec6790b39167e33b859e827b181409e40118c0a00422eac6050ba9176e30285da8c1319bc304458b8cfa162a2c9c63f0b25172e31f862e8b9318fc30645a38cc6168a2e3c6630ca516ae331860a877b1a1c1de45a78d0e169a21ec64108790ef631983bc86bb18741ae431b8c320c6a09ec5cb0279169e2e3813c8b47172409e406b8b5601aa024c5a70091167e2cf80488b2f168c02440118b2e00422c9c5930021162e2c5801091bb0cec4b048af802e2462093c335024d21f6162892a8bc70e242f1482d874202ea32cc23510f91896237884c8c43082446e44ff845e22ba0b2c01902c9059e00c816686bb0b0c1ae443d858a10f2273c33509cd139619a84e488030ccc20044038666100a1a2c32f0689028e00b80a28143005c05041058676041216ec2c705b900ee00e803a8073007401c434f866e0d3a1a6c337069902c600f80b0815f007c0574171804205c227cc33d09f105ce010817289fb264441642df858e0b7a27dc33d09f5104e19e84fc88230cec20942e586761042164c2c905c90fee19e84fe85cf0b2417341c983920fea041c01f0105118e21a84628c2311dc3ca45fd851a0aea2fac40b0859178e1a9809b06f116962d280488003000447585ac8b6b16d42fe86608aff15fc000452b8906122440b43f58d0e17d20e1c07303850c06343852a83cb07d40f2805c824f0c0427286110cf21962077c0ef0c4a049c1f8c565036314c43a441278c4a03cc4cf81a90a920d7c1fa83f1078a049c2b2824f0362178c298810f0d921bb443d83a11166188404a867d0b7202d20d8c1270362093c15d822f0bc714c44d245e1891a14ea0d8c54906be0fd41f883c505020a342b2896d0d921bb43cd88d907420d2c42b85e10bc619f4337866b0cfe14ec2358934824f15241af812704620aec1af85490bf60fd4146828111b206c44d2c5650e561e6c4d1c39d1083123449141b1851a15241af812707ea21041f8896d006e0a241468231069605bc21384ff036214624cfc99f0c4926862798518933f14c44be499d91b60d8a4a0c0ad06fd23ee3c589408c4b03bc312872f0406159410887490bc214b433e88fb0e85266e0fe834b0a312656240853a8c4b15944ca86250f06093c3b482050422178433e866b11f22666296877c8c4b0f14312839d107e14ec47c848d090214b43928149102918961ce82030c4a084440d85e10cfa19ac29d848d02921caa4cbc2870ac526561e2876b04060e7431282110f52178433e866b0a7612340a487148b8b01242cf86770b89197619d8337086117a630285e910ad17ee001809087eb0c0c18583f484fb09f42fd80488b4b19742d24993840623ba4c8c399070e1ffa4c7c4d50a312636277851a93170d4c1c38916931303841fa498789d6130c28c498593061c7a312c203042217842f185e70cfa19bc31f866b0cfe189429d836306ce1484221854a9307080c241885c93030f141a9897f8406245a4bdc15d12df084c2e98178928b174c10940ef928a03bc4b7897b12fb15943d8497b83420f142b7856510261bb44bb872b0a921fbc3648133046a07e415d80f304ce0a0c1a58979884e0ca40234977873a12344bac53b12e719ac4b8c67d0c4124de49b8216824f049c09983f092df03bc4b6c56d0aca20924b5c35306c525561a9838706c52366145828900b90fde30285e910a903be077853107ee2364454856d0e4d23662b6877e87ef0fdc46c80ef12a925a644b877692cf0cf419d87730e361f8c2b1896584d623ba4b1c203073a21724aac95512bd0f061e0867492c3106c20788f10a31257e10b85e10cfa19ac4a8495b84a21bd24aac95509de256624684770e4925564aa83370696106c4a588d50ac525564aa848d0e352556235851b03fa252c478895391aa103c2b1494b891a1a4a46cc53101de1c543b588a984061a0e1ce84a7891a217214dc33d0676158a077c53101dd0a660fb88a8833f0a6414d805c81df067c4a280ef11b21a0c0d0854906a2252c37b4351863e043619b835081df067c4a288d9033e0fdc0d08683026608d425381f703ce254c4aa8419075a2564077856d0fcd03be1af854911aa01744ad80ef0a5a257c04a810c92bf15b4402881d06a60b8c47c837b12bb18a4334495b8ac6210429684f892b315b4361495588620cec207805d003e0074066495387020e1c218833b0816103c35a805c8d0715b43d644a78a92129a0cfc3f7128a06842a4895303f2067c253c13312a9109e01b8078833f068421381f9078a0d7c2a4868f0dba1b4c1018959033e0a1c14786d510f61504218838111c21474256854b0d060f0630285e9042d067e36982030dba1a3c36c81f90342129c02781350ac610c4275838111c21474193831509c20f5c1e08267049a05140cf49598dba1b6420583bf0dc20e1c470851d0a360c9c275831491c311ac42e44a783f2256420e83bf081e0aec02e84f311c214640c284a703a125662b184f310f610c429783b2884f07e41e28549066e0d2c213841b12aa1a3c46a856309de14bc37386e112af)) (q (ReplayFast.packedGroup 6 0x107e2b2879b083e14b43ca441f8ade1e442b687970ae21e142b2879b13fa1e3422c852f0f1e0b8c1c886110a7619a4335867310ca18a433d85c90b0627441fc83770a42152c1e2850f067e107c4eb82f48a1f14bc3c783910a7619ac453850f0c4a1e4a4e8c9fd0f1a15943cd85710f0a15b43cb856f0f221e2c350856304d60a3414788d50ed221ec1a5886908620f141d7854b0daa148c340458393fa1e342c187130ce61724334864f0c521a843c5856f0f2215b43cb85710f0a15943cd84590a5e1e3c17183910c22138c2798461142621ec2928435078a0ddc3c983f9092a10bc19f850b13a20bd22c1c6690c9e15943cd84590a5e1e3c17186110b06138c233815d0a621da22c1c6730b921a843c5856f0f2215b43cb85710f0a15943cd84590a5e1e3c17183910c22254c3c9850f067e0d2c17a88d50596158c20d841f06dd143e3c586a10b06271428a850f0a3127163c589c48b07101c1e985630b0610ba4fec56f0f2215b43cb85710f0a15943cd89fd0f161a844788125081e07f446a85630a222842509c6690cd6193c33d84610a3e152a4fec5650f3615bc3c889fd08161e3c1a9838707f214b43ca82e306ee18a4503c66911f127f650385650f3615c43c2856d0f2e15bc3c8878b0d420e74509834b11aa223c2b1852f09c613bc298878f0f2a18443b482e311f219a4314864f13fa119c36a815d046a1c4a509c5650f3615c43c2856d0f2e15bc3c8878b0d42146c279887b1423283c2174107820e119a507c0ef0e9928364538842941714ec4a9c66b114e1892287c1fd11e2143c4a94a09840621721b0c67b10a60d84290854a940f0e74235874d140e18543c94a078e9a15b43cb848f0f2a0f0447c488f8576223c2b1485987122162502c09b0e2d280e31a84028b070a3c43d415982b205542c14859813621624ebc2cb06dd222644486548c5b026c1c982e30c5a0dec29485250446275c232462d8c6218b42f985c70446149c2324a018b72214c4b549ff8a520dea4fec09b05c616f2303c4450c0e0bd2467c203119d0a8e15181788c2b0b4430a49fb85a20d92426c46d109927e601a89ad817626b42dc40af80fe02ba4fbc2dd08ad27d61a9837693e71494230444b8a4a112a4f8c5e70b7602d24f7c64f08c127b629487be93d70ddc294821093d30b8c230490f8796084c43f890e90b302dc42c85b88c570d4c1b1837710a618aa4f3c2170df2088a4f2c8b506c1113e227832505bd278e1ef836e93c31494224497b840625ea4efc117016923960a3831083f7046c49941e983f607a230ac8e50a4e149430a49dd90aa1d924edc09b016927660ae88ef08ce275e2e385ee93ab0b7c1b749d387ba0d1c219498f87a6101c2164029805202ea1a4c1db096a17420fac1f50692263a4e8c2cb08ad273e10785e50b221bf2223c4b7088d2736222852506c125ae1c4896a893f127c18049c5899a12fc3e44437886e1112489c209013227122eec52508c90b6616c891283c317740f049cb8d8e1f3c44549c98ba6171444549c782aa05e23dfc21f0f7e08824e2c2750441270e3f5800b0012198a4e0c675110e215c3ac46778faa19da48cc9b9123126fe3e684d10f5926f60178113017526ee26984dd136d26e626584d7136f1f9c00580090019246640b87e109a2002c48c49b58ec6132c3af44d989a6136213dc74509961d020efc1db03be1cca13cc27b04f216823b6c9b104121db200ac017002a02e226cc4d9102d0f1e014817c86330d8c18c8364877b0d5406a83c7076e0ef24d9c3b70801171616182bf06c90ede1aa83b706c500061a983570002028a08ec5c5023926c616182c5060126be38d800b001218324c8c2d113211bbe12e86ee91cb1124326864b110e21ac47249ad906a085a3e6c7a10f9924561cf8914935712140be49a9868e14722e9c017002a02da245c0350916085c2e9817c8c0f229c30349a78c9a11223e8c7570fa1269625284f88c831dcc00580090c81267e31485b6932310d445c41c5838a13e22f1c15d08e6178a20bc09b06a60e6c2ef85e70c5216ec43584168bc710d423244178bc6105c1b14915890a24524b0c035091605f22d3c1930876169a49ac1d9007a068a495c7390e8a1344305491980121872475c35706c521ce12e86f28fa3002c004863c8f9b002c004863e88ff12d423f460b8012002c30547c9801600243c347c5801600243174677801619da2c5c03f05a600b42c547bf82b21efa3ddc2730f751f0e0c885828f7f055445747bb8412056410f47b7869610ca3cec34b0a391dbe1d187dc8ea7194c1ca863a8e6b199c1d386528e2f080c439867c8df320d42f646d987521b4a358c3a90dd91ab61c883a90dc11a9e1d183a90dc51a961bf853305cd1a46149824c8d0f10dc180467d8406088233cc203043d037606e830e8cef00243374665851e1992006c6c30019199e35c86668cc71b1433146538d1e194a320c69f0c8118fe351863e8c7b1a6c31e466f8d621eda31dc6b50c7518ce35f86328c5f1a44317461d8d7a187230cc6c90c311836349860c8c171a5c30543158d5a0c5215ec6a505790b2619c82c885cf0ce417343158d4e0c52005c00b062900260048314801b1f2400646678f7e0032331c7cd0019194e36c800c8c831dbc006463f8f3a003231ec753001918ee3dd800c8c67) (q (ReplayFast.packedGroup 6 0x10ba02cc46b056207bc02d83810a761fbc33a888700b215943f542b18fba15a402d87ee80b30c2c18683030eae215c12987c880a30144228805100b20ac43d0878b06721ce23c5c2b10f421f9c18589b90ae227b219cc7e1061a0c0c0d084e106721dbe2bb87dc8673075c23584ad066e0cec19c86dd117a1f541ef83af08550ce62358339117a1f5219cc33706760f7c2158381006a27f44d542b18fc201442358059095a0ac419c876f0a6a1f8a3b7c05b0fde0cdc19d8a0b0ad20e043ee842b03de0f7c52e43398fc211ac0ba87730ede1fbc3c587e1060622f43ea8a1506721f642dd83910ce614ea45ec39d0c8b0b44322853a8f1715a43ee433987be0ce23b7c52d0fc607fc51c86248563014423587eb056214ec2b2856f07021fbc3ee81ef0dba0e5429787d8856312b43f582b10cbb159429687ee86730cdc19d842b085e0eac1d78381021e1f6451f86dc85631f8433588a70c4a1f8a0ffc773132e259c104878a80b70cec19e8a5880a301643f382b100a21f8424184ad061a0cdc181833d0a36074c0f984e103fe1f8c31288a70cd614ec02d876e83ff1f84241852d06721fbc0a885690fba283c02dc33706760e0452b83df0855014602c81750fce0c2c02d8051066e0cf43d085710a361fac4dc81fe856301643f3830b09b21fac52d8175066e0cec19e85650fde14b44cb87e30a36158c3c5847905620a343b9820912ce15bc43287dd0cd222f432e48478dba07be099865c80b31f9c02c84cf0fc20c2c4dc89ed0e3612b40f78a5f0fc611bc19b833b067a15c42b2856f0f421fbc3ee824f0ac61e2c1568541085e10c41e28381108d07be3f380590e3607bc19b833d129d29661468562910714dc3ec40598e36220c3f38337067a01643d081f9129f060c28d40598fce220c02c87e1092a253a02cc2a1061a0c0c21f84e10ad6016c02c833b067a1fbc2b185310a5a0a7453087e2929f05fc4a748838fce0c3418188830fd6138452c8a5a91071f9c52f87e306160c3448c8a610f16297c3f184ad0eae10d423882051105298625682530f421d5c530877314c72154522ca450bc92986298856b0fdd297e249833894bb1f541d086dc94b715c43d04a59892a07e44a7499786760cf44cb4a57873a1f52430c86110ad295609683e7085d294e1018a1c94a303bc3d14a4f907222ea51fc09b147d24b6019892c949b09dc10f4a4b87b20fa43204a499076084a523c67112c1291642f8624931b123c4c64a4389022316168839d118902e62758562805f00bc05c465f8092197a520c4b710db150443645b189821902051c5a50b62028a51fc035017128f626684bf138528ee20583ad085922364468220911311cc4444a398be61932444c435040605744448464946f00d42ea86fc946b21543c04a338b920bd24f6c4d50986270a1c1c3cb06a60e0c48b42c387b2153a000c2c300010ce619c833d08d1273e10189ce82b300640ac49cb858627b21dec5470779000600b800093771fb44e545a78416169a486c471121923a61c388e8925726e449541d1899607424dcc4c91375136626289b884f7136413d460b8e72182a3e4c78b0f910b9e01182e6838f071c0e784aa80ff01fc066491d870a0d4c21a847105a224724efc089028a18621c7c09b071e277a518c1db12dd18b60ae862c945f013401b8a2d81620332515c2d5089118b623d862c94531fbc00580090c31289e18e810c93e718a432789f306f512ce25984b5144b28943b246ef8dde1ca2164c023059100e6027803909fd289612d872c909b12d44264a2384ba1bd20f8c471086a07c2510c5170a360c8403a834e943f081450ec4b5115a21322eec5dd06f5286e01580ba807700ec06647c5906a19ec10785230a951bee37d87c4943315cc50bc567102528561d583df13a9284619d83370fce10bc296852f078a0f7c3f187d90faa11d444b48c586ca1494222483b8a4e20ea20fc41f0f220e8c462879508de143a462c41f0f2215a4508441f883e1e140c283c1090214ec50a8795086a285c1c088c4942b14ec50a8849142f0e743c64a158a7628543cb8567142128563c584d109821f241ea8a170266285250bc381085a10141c8878e830b06143cc4a1587521b52509c3a70a1d2846296879a941f05e44fec6710a752336241884585a20e744224583846602a4066416f846605ba20fc0e10b060e741d1878d083e1e42462c3df0d430dbc16588cc883f0a8420f82608b071204287c3c10a75107e2b885750f321e5c269884883a3123c22b41858ae215bc3c8856d0f2e15943cd841f0a1e1e143c586a1030a1c4c2c188f1081e07422c1c7130a1e12b43c586a10b060fe4207840b0f1e27f43ce88c50a2d27f623583910a7619a4314864f0a5a14c43ca876905c60574308c5dd06ed160e38981d18ac613bc3ca847909c614bc3c7853105c60e443b4853b02ba041a0c2c5710ade1e442b687970aca1e6c20f850f095a1e143c586a103f2223c1178769030a074427786110b05074628c85630696103c02e4185895a1e2c27985190a2e158c1a38495030a101c3c981d10f9212dc0cc873093a321ec27985190842158a447c2bb111e21ec21089a08b0708d436a83a914121d32287c4ad0f0a1e2c3508291051e2354478887b06961464275856110d2143c507878c8a1f1e2c1ee83d30f91) (ReplayFast.packedGroup 6 0x1c2c48b80e301d2035c03085be80831c242b5878304da1e6c2b8882704ae1c2c3b38203042220d433585e7052e0454138826f074208342ba88250a76010426584811035010612b870b0a9e09541e283e307aa1d2448b80e914520d540208061093626ea463c8c709ae115a384c2a5154a1c2454b85770aea14c41c48aa10e1209ac3bc877f0a5a1df453f8a9907aa2a442a7877b095a11bc553c83b10b92a962978709154a14c43bb4aa590aa20d4335852d11f2200a551c2f30a752a8629885710f021c24551809b15412a8e1d08855054a27c2550c571133d2a7e3c8826d0ef11c2638485310e950fb626883ed0a9d1c26225870904da026c3a6852d0ec22a761c482570de6228c2dc85bb10a619cc4aa853b0aea0f1423789b50a9d2a663bf8a990ac61904260854f078a106c54dc89708d61bfa54cc77f09d629fc320415782ae169a384c5710ec90f9638483e51021267e2978806889714bc3ad439f85a2112c1cf45d387120dc4359899f0ba52a5e42a8389152b026c4f8420b8416064c4714a93842e1cb2524c4ad04f6120c52449a9935227da16ec2dd12812a461ea88c2951f20fc3b149ef8006194a3c5c5270f1522be4f7866882c7087c110816302c222ba546c77f140a201230dca050ef1185e4028763140a1dfa2cfc8b10d0112ee25d84b10c2d0d162cf861b068927fe26684568037026c432862913fd005600a899f003527fe4ff868095170384046465d875e1972544c50b0a9d2a1e1ef88c2950b1d1c0a180870cc516c626885b094fb0384049488d911a228a2c3c5cf0b0e02824f2c2090a8629f402d42d785ae0d9a45ec47113c90b5624088bc80230b54008447388e6282a231c47308c52a0e0ba895890f70f7c43d49ed89a627b251ec4cb1479228e08a80b490ff0e1442a887f1145239e16888e69503135c3054a7f87c624e253ec24102cf04ec0b349a78a36147426083fa802300fc0158011134d29ee1c288a29283125426584568c132474403406b8c1201aa162c3ad12810b0616082c508c10eee1a9838504f10d5e040824c81af0eec1ab80d68c230a8430840a3802e028a538c035091a05f226ec4dd0f9929662b487a68b7f16fc2d04a3f918628fc0e845ff83ae17fc1534207840e29c2490c6111241249e23789268c2315a452c438b871611ec171861080ef01dc28b4a79907e1b2a53bc35306ae028253ac0ab06fd29ce2608676916322c42f64a7186ae245a231c15d08c529be0ae805a94db21543ac487b87b221ea535c01700320892534c56f0e51299e47c8a4f85a2293a532c2d111752986042861894bf15943d74a5d842e1d8252dc2550e5929662b587a690731aa441c822c93cb10d416889e50891006e00b801b06f9295e26887d094ab107c3c94a4d8ad6204a359c017003616f43594a3f8646288a51cc8570f1928460458a1094470b740e84a11810a19ba4fec5750dad27ee1f489be93a315bc3c049bf801626fa4e5c96d104d271e097812100b90bee19f82fa80ef01dc1a749bf8012194a4cbc009001618724b3c0770a2d253e13584e307f2158a48fc3370ac523c61d5812d07c217d246cc575103923562b8881e915715c42ba8822911f13bc234488394461e0243dc3e90fc1211e2438481102d20e60b5805c8fdf15dc3d847eb87d20f6451447a187c61e823f3c009001618ea3f1c3d1122d1f86004800b0ccd1f76005814a8fb30b6c18a800900160b1a3eac009001618ca3d9c3e90f43135c2a7478b907211223b9c56f104d1dbe2b887288eaf15dc2b888108e731eb426089be8e371e942bb87fe8dbb15c441346a9803e0084116439f873e27ea332c78104b61cba32ec3df05350a6624284710e4901460288298867b0144447433b80a227420f4c05103d10026028800883c701440f1400b80a2002a19cc05111b1070e02881c2833f01440cf429580a20a5219bc05111a9079602881e4865b0144478430d80a221ea141c05105050c0e028866480bb014402e42b1806a083214dc36f118e0b7a02cc07100ee062a028c0510606014402c84750fc614b42b387ee80b30a6c3ea805905621b74185c3a10a750ac615887eb00a214042b385750fde1e840998a1085370a6c02883038ae61f7214dc2b10fd6014419b833b07be10bc2b385750fde1e84156829a856f025411642b18ada014213cc2e306ed07fe0ac822280b319d444382170ead014619e833700a21f9c28a805903fe1fac13c846b0ad601443f7852f10921f643ea854f078a225a13cc76f00b107fe2b8805980a21f9c19b833d0f42016438d81ef83f2146202cc7a108d601443f3830b061a0cdc19d8303067a01643b983390fba14640e981ff0fd6295415881ef0df61fbc1e283df0faa197429d86690cea19ac43285990baa214c15b82790dba0eb444b87d884f3271c3d986a9065a0f1c47589bd06c615fc13c89ca856f0cec19b82b7086119761c083a1108d07fe0f9873903a61dcc0ff87e1096e174432e87e283ff05d4235848f0aca1fbc29781ff0fb221941c8891e86731e8415885690fdd0ac619b8051067a1f9c28c833b0556158a02dc209149901663d080590dba0ce402d82b086730e54441405b8fce0cdc028833d0a3211ac29d86750cd6221c429805b0fd607bc1e283df0faa22ac3ab41ef866e0cec0f7405b80b615943f741ef856e)))) (q (q (ReplayFast.packedGroup 6 0x29445989c70bfa0fec184808713ed091e1028246906320542b488310e4a12542b7881f099615dc3d581f90a2e147441088c309d60c7c3ea82c313ed20c63b08a83074621743b085770f5608142b787950f87094c40f470386a620ca348c1db078d180624183a68be318144d9402f822600ba2f7c099022202d223fc88108fd172e026806f1459171e1ef8565103d166e2b28820887713cc18643fd8cea221c52e435990ae1e52064c1f90606196437b82bb00ba04cc06488df144106b623b82e3035906fe453867b11e500b6246815d05c60e2c384835908ce0ff4293843b087220c411181bf013a00b21a0c2050a860c02016c92d111616841a0857f005a0be226ec5430486238c06880d30f85122618f834e890b17bc2f885c70b960e2a224c223043e03ec0504357866e18044cd40af817a02ba131c2630e6509a623e8aa684cb0c540058009058e0dba131c4c909b90806241853a83ff082448981fe83bf018c08e41ad813618a400d89f3129e0df20d4c8550bca217c2c88485086a222437e82ed0891069e45f808c8297013420780b90401051e49186d081130f644fd40818cba02043d4814f035a1c0c52c8565111d020604085670f5a15a42b287a7150e1eba040c74f0cba1c543d88081010e022c31f8147028209a4298876b0406022424481df12de057449e40898f6210fc3d688b705861ecc2cd87cc81031ec43a782170bbe219436b8081011203cc076863f028e05040a587ad1186098c348824d0ed609ac101868112f9052e3a7865d0e2a085c2f285911145020636b87b10e9e197438a8217106a19ac2ef8865011a001c0a581a9034e06b4040854f10920db43d383a708d6115a040c0810e9e1a8c3d782650ade15b434887a70f5a0d5c3b5826b052a264c1a5898d0f551c0e4628714874f0e9c29d465d8e9e1c0c0a287a90cba085c41a866b082a248445a838d12fb14bc3d248b5916a14ea32ec703028a050c3d3897d011619741344995875e0a6a4bec74f0f521b5c49fc217126f20d4335892b87522652473c38113291c0e3a78217106a19ac31f80870dae1c0c473814d075214ec24384770f5a1eac461836d03a1239e381874f010e1b5c0a482550f521e14465c20510cd1c0e3a78217106a19ac04386d70f5e1c0c4be48c58f621d3c10b88350cd6120c29d852f07221e9245ac46f12791c0e29787a5072a24fc29d45058a0a1c0a451c08b01121b5c31f8961028e077a44fc3ab06dd223e42487ae911b0e4429d4881916a29ea433c4810f730ea442e475786fa257429d471b8a5a1876319846f0c390f6e1ed83c28e130b8c23b84648cbf0cd432f84e6820319d42cc89da815f040405746f5899a1472365c9f110a917d61d585f48c8b1f644ff461b812a1c5a30bc7d908ad18062b088688bff14bc3f845bf952a21522cdc4eb0955083629d88670d0105de4dc892b09821d1206bc81b01770e84240859a80830e8405d80410ad615c441387670aea209406b870b022a16fc39585ff0e920954269879b0a9e215c10283c5107a08344b986010a7605dc15345bf817615ac2ba88250aee204c2b88827074216fc137881a8b7f29fc1af82dc81af02ec2b58575104a15dc4098571104e0e841f380d70a9d09be240853b0cd6214c453826e8b6f085c3b3459b8a7619d4335888710a6239a1f6c575102d0e3e500838e817714c429680ba83f711bc50540bb83f602ec3ab83a10aee235c406877907da132c2db880a87db153c1e2852f0ffe026c4aa8881114502ee29880ba85c3120444f8a7a817715d4020852f0c2e07ec17083ed01761ddc4cc8a7f0742166c3208a910ef616de2378a4f0a75166e26082258a9e0f144ab40bb8a5a0e840fd8041017608243ca878f0136228c2db85bb10ca006c339822508be14ea1f6c1fb05c20fb43bb859b07aa2a442a7877b095a0b522cdc69f14fe190454c84c1052a153c1a583c515350fb629680bb04061d6c3b0809b153902ee1d081fb022a0104446809b0fae1ee405d880285c315c41d08041100e22ac3c0809b114616dc2dd8865003619cc11282e10a760544235845f111e207a05dc3a111f219a433a88650b3202ea1c4c3c10d9507ee2988575071207ec020859b07da0104150852f0aee186c38d459b94f21bd21f6c35f01660f9c2a7852f151a0fb4260859b080e0f0c075811a8b37190450287e68af3080c102876887130e242bb875c871314c40fd86f300821d2c2ba8388873f0c84086438984ae1d3410483e70a9e26d4297852d0eb61d841c4859b0d010e6e3f084c1101d0a9626c89190982205a14ec103053909be24082d1118a232c1b341fb8ae214c43b280410f0228144cf41638c72100a05dca1b017600c40b1411b876610b2020c0410ad615c438488270ece07ec08a8a970aea1e0c412826f095a132c40d82170bca217c312811a84df1c242b580410ece0e241a98571104e153c1e2893683f71c242b5804106a60e243b38571104e1c2c12b879b10ae179c41a85bb10d619ac152882d15460d9208dc535104103a629b8808808315ac38488090a6e010206bc4ad0996206c240864480c3215441a866b132901062b587090f0615c4413826d00821d9c10188130736046c138826f10aa07ec2f385e5052e21ac42f8061095a15e441284cb073e206a030c79b0fda1b1c2a78257078a) (q (ReplayFast.packedGroup 6 0xe1c162881f096e0b762408aa6858b0324050880305721fdc3b0881502361eac53d888f0c4d0ae640a82b9053220341ef899501b10ae63b0881f0aca208424085310efa0abe1c88a088143032405087f70572036414c880d075a046c3d5813307be10cc44f831d1429028606c8299101a1d84064881505ba028415782e7058a0baa157c299101a036408d87ab02661d8435f840d065a0aec11882350efa1c941ce89828297153428c40a18676207c064881505ba052c2a8850101b20a6440683ad06e2068408d87ab02661afc15783f9081a0cb4050804f069610cc4d383e712f21262050c26b0ec2046c3d580d901661afc19c828300ba1df42bc8795036621542a185df0e2e0fd434282430482156403d80f7032a13942da80a0855f1d8414c880d01b2046c3d586bf055e0ce4175c77d0902258a16ec81d096a0b52064c0c910060b7440e856702950b7617587f70532203406c811b0f560cec40f83ad0ec21afc1298795040a084441a866b05ba103419688bf08d6254216ec11b0f561fdc14c880d01b204cc21683e305ba1c941acc39d0bc10cee14c880d01b2046c3d581330ec215940778a3b10410bae17582b9903e15940a5c52f104103260d080c90fee0bac40f814b07220ae2175c0d9053220341d7811b0f5604cc1ef8849085a230c26b84c5103a1f542b384071041052e06c8299101a0ebc08d87ab02661afc2b2856d104220744c789d30faa12fc275899b0a2e0cdc0fc832d03d6052a15cc76108d60ae440f856506750ae614c880d08a22122064c35905721d8406c8299101a046c3d5843b0f2a081411a838506a604cc35f899d04220f142ef85e7106a18a4435866b114a14ec16582eb090e27d440e83f9128210b440f80c90b3510ee06c811b0f5608d414c880d02661f0a15cc38505710d661c2876106b2207424a872507fb0f042f0435988d60e143b08567067720842988a090ef90c36207842c8237046c46a42af826223b208dc11b053220341ef80d9075e15d440e88c30535046e46c87f70ad620841ce85310efa14bc3b0820310060d4c42a8835122e19ac1e2853b1186120440a40d982361fdc06c87ab055e228c40f42af81b215c43d540d981b2222440e40d981b20abc410811b0fee0a642e3880c81b30abc41080d90dce2314117877d061a19d44958565102a230c40f430d87ee1d8215cc72507fa1782159c1cf07f50abe3b086e7055e09ac143828d0f2a15e43be852f0b3e200a157c299101a036437386bf05660abc087830d057213cc2b1840b0842200c28d839508d614ec33a8599016a026c298877c85670a64406811b0fee036437387610d7e0f741e987d50a5e13ac05c88030a62106c20788dd072a08ec02884ad097e146c40a846b154d0abe14c880d02361fdc37387610bea1ab415784ad0566101c1ac87d5097e0cea1acc4ad0dce1d84266833b90762052159c8850ac50abe06c8299101a0acc08d87f70bea1ab452e88350cd61b9c14c880d0d7e14ec495846b12b2205428e879d0a2e0d1c27584f30ab61f5402e83c3028a036c319411b81b21b9c02087ab02360acc19d411b90ce207c37387610aca20842b6881d116e010407787ab06be036414c880d0d7e133425f87d5080e046c1578869066d046e29785630876046a19dc867103e1b9c3b083590aca20842b6881d074214ec235804101de1eac1af8299101a1afc28e879d0a2e0d1c19b84eb067614bc3ea840702350d66433881f0dce01043d583a106b21d82433c8f30dce010443387aa91e71b9c1d088350cd614ec4798487103923ce37383a1106a19ac29d846b00821eac1af80d912360a6440682b3117d0d6633a866b110e237c1ac870491bf0f444b840d981b223121acc76104a20d62462ca5d106a19ac37383a912b214ea444c5010ada207c46f8675110e219c46c87aa90cf22243b040d990ce1eac46a80d910ce1eac451c761078223cc46c486781b20a644068761118a1e5442b88350cd6228c40f83df11be207446188c50f2a1b9c3b0820510ce2052479c299101a0f7c47986e6923724ac40a48a38ec21b9c48d810f1145246e3b088c50f2a0814373891b103e15b42b2881d104207e4298852f05761df4401826b0b3d246e462879501b21d843738299101a0f7c42b88350cd6237c40e88f39256230c40a48df8ace208429786ad0679231646287c38f8615b42b2881d129a2082462c7610dce043c129881f1147159441085310a5e1df4401886d872a16fa06cc7f70dce0e8406c881d0ada207c451833d890e14ea06cc7f7116e051431986e700821eac3b08299101a1afc0fc8495117e207c077856510420cf425684bf099a1f5420383c301ba03643ca870507a221b219ec79d066e0cf245fc4cb1351228e37380410f56228c3b048b78ec21b9c05d8814916b246c1bc488184b6207a418c20507050a6614c857310390a663b0883111021c9414c8795040a120c1e6c3a310b90a662bb87ab04a215dc3d5870504a6093c40f8743106212dc1e6876111020a642c748818ec222043be8203106222d443386e6916b15bc40f87610aee1eac129879510ae20d433588b508d6214245ac5770f5607e411a85691042105435f83030576271c2798a209077120441d8866914719d4447c8871113215c1298794910314c42b48820906707e426584950a2e) (ReplayFast.packedGroup 6 0x2a4116452d80b613e6129879089ef1de454f899289eb026c310448b83b6122a278c6290c9e1772277c1a90e4d123e0fb84268007000c24744e98006271a028c00300a1139600188e483d3000c0f440dd800603720f1c00303c50c3e001830e860b000c18244c980061a9219cc0030671070e00181c2833f000c0cf429580060a5219bc003066d079600181e4865b000c196410580060412141c00305050bae00182ea80bb000c02e449987a2262a24bc39111ed0c461ef889e819715c433182a1000618f405982c7062218fc020866f01961e1c42b88350cd615ac2ba85770a761864006887b11861c6a065c0b31516032a249c3f90ab10b1e0018653058e0e041d0873513c619ba248c4f3051e158a22cc60f0a950ace22c82b2891f116441941c588b207120b7c459134901160b7804488d328fc022443b88b22a0a209ca23008907460e8804487f711644ac416d82da01121abc4f100890cee27b8044862b13d4022430d89d20112181c52d00890c06299804485d7116418142e789260112162c49100890ae622c8498842714d4022417188b205c20b9c45909f1046e22c817281b311a402240b988b220a2050c4ef0089015622c8412804711641fd402188b2125a00ec45905cd004e2478044800b0c94193836e8007001400180130d8a15c42b786b90042046c00e831507ba028200ec0230042004c362856d0d8615bc35c80050006159430c85710d460074275852f0d6a036402a8519083602e4135828707221e1c255853b041215040c6866907ea090206cc0d90425046e001802100261b142b786b9000a15c41e980a08047036402280130d8a15b436185710d4600740e981f90d2611e44bd869a8043008c06c80208047004c362856f0d72001400185650c3215c4351811b026628ec0114021808a11dc010426d8a5a084e23b80448237004c36280050006159430c852f0ea5036600986c5000a000c2b2852d0c310156001800500261b14256856d0d86159430c801d0a5a12fc02286bd14c61a6a00fca450425004e0018005003a007c34d820300aa1b0c2b386190a5a011400984c9098a1a5c50e86bc8027004c2a740558026007c029c4c10a9d012e18086688027000c02586b907be004a025c01f00aa001400185770ae615a435186c30c321304275825b04a60674255401f800a000c00f80530cce15dc2b986a300961b0a029c3d507c60c52025c053062a0014001801f009619bc1ea86670ad2186408d8399078a00744bf869a80a70014001801f009619bc18f832707c6199c1cc80530043008429d405388d614740fc894a80970f64162401f803a012c36485670ad615a436186a30d72096c34d80d910aa20d4335801f0a7611ac02986bd09962a4430b401f80961b242b386c30ad21ae41c0801f00470e4435a401f8046007c1bf8939080a0c5206cc0030027004c0484053800a10fc0a6404b80961b0c2ba86a30ae61ae400980530006153c12980df01b20ab413683150642157c217426d8026101c49785fa81b3012c36185750d461a6c2b986b9003a21542f2885f04b61a5c29686c300aa011427c884d0ac61af420387a10629012e34d88c30d7a007442a88350cd6120429d83910095004e00280030026199c2b785770d8a0974351401380260f9c3628571000a000c1f080a18cde03bc34d408f874206b45034013800a000c009825104ae036431f4013882a038400e800500061e1c104826d0d8a15c42b286a30c321a6c42a85df0bce20d443285bb0cd60ae44f7808f122614bc05086b50ea609cc04d80128573001450888f90a5a1afa136c01d000a000c3c3820904ba18fc34d856b0aea09b442b86190d86177c41a852f118614b4432866b0d6a1874340853b0d1e0e1c508429983f2125428e41df88f22822009c6ab002602d40ef80b682370d4c025c52f0d69008600e883f0d35007634f853105321a6c02582b9040a0bac42d869f0a621b2429b86b50236159c361853b0d3e14d40228021003a11ac23c88910d250bae34f804b003e008415c822d0a6a011429b801d000a000c3a98857106a19ac29d846b08f21a4c155818a85731a7c29a80450a6e012c0028003045e08c434d86930ea60ae2162c3e906290ae623c89228237007400f8381071a033409986b881b315c4362404b8d3e014c025805511f614c436480050006046c14080d882371a7c001811b0166023434f80530096015447d82510a620a6636480050006036208dc6a90a621b2400280030d1e08c406cc56b0c7d032e12b862e8143219434086b511e21594364404582361eac0508743110202843a1811b0f560a6440687610d7e15942b68821103a011407787f707a60f743ea84eb098623744cd891e808b046c3d5856510421afc02283370589011615c811b0f5602843a1856d103a07cc2b288210532203406c81330d7e0d2c4348987080e1f5426a804506ae01e406582ba858b0b143fb8299101a159441080d902361eac0998a3b100615b440e80a10e8607cc12c82bb0e0a08d41e88959112d0ae62b6881d0aca208405087430532203406c811b0f5604cc35f8433085a0c343db8347080e0ae2162c56d103a159441080a10e860a6440680d902361eac09986bf075e263c4e9830d0f6e0ae63ea805d09d6130c064c199095502863b080c9102a028440182b90fee))) (q (ReplayFast.packedGroup 6 0x96c3f442e985d21f941a685750f3d0d3617487e508ea074432a88870ada0c743f44325892e1f5a174c2e9064a1c6219ac5650fd10c961e082eb892a0c5c36d8325000615dc2b785690f3e1fa43f681f9046a0bac26582bb0a2e13cc274432591f2125c3e987d70a5e1fb42b28a870fd10c7612988570f110c5e1d488f685d311e40e8864f0cd20b5623c853b05aa0e443eb42d583de1e7c23c8335066214dc3b8820313b20b5429787ec85ab159413b87e904a61e220f7c4790aea1f942b885770ad61fa400187ed1186132c42483c50fa6225c0ebc52f0fad07561c8827883a30cc419a8460831b1bf417685e28007000c3ae41558cf6214c1e884588183189410940ad896e20ea001c0ad0ef2000c2b28531102502b60568855106a19ac06088f6818712dc53140c1800620ac29780c0815b02b400140c18aca204a056c56509ed02a6054803a8007000c3ae4077913214ea022c2e701b1000e4088003008a01dc3d380ad018220ac2978a1881831e9c05680c110ba13e43d340c188ea16ca056c3d9101e153c4618253095a202c3c888570bca217c240807b954e11341c089d680ef01dc39f8045000620440608155015a1c8403d81db0dc61a9c4b086710bc101ee4088003008a01dc39f80c102aa1de40568721018606341848203073601ec107418d815a1c843bc87e1031a202c3538982831b1b8c16d84d703a2115c407846b0d4e076c523853a815b1de43d3818d101e286442a88350cd61a9c056418d8ef2063442a88350cd61a9c29d418d83f20634405846f091221ec49c87e0831b11ac28084d91186145c43d8477061905563d3855b0d4e177429d40c180ee01143d38811000603040aa8535106a19ac0c68537105506362f0872082ab1de4101820f1022000c022807701821c8406182d5101e01ec268839a80f7203c2ef8865102201143d380c304a61e443dd80770e7e17942ec859107ea080c35b87bd0fb613dc02d862104ee150c0aa88e3048606340ca807b01ee07543f0831704ba1c0406a884b0afa222c32b8935004e07644d584bc83ab0c3425540c3840601dc39f80450f4e204435b87db08f205744a2855f02f207640ea820f0bbe2194477822301f61624345852d0af5030639f87a701820b2c06187e10fb20c9418e880b03de1de40eb880f03f2147412982e70f22218445d41ef89020b2c1098435117614dc321864b0ffe20ac32785c905c6118417a84e30a0e07bc40740c3818617f43d342d58606285a0ebc20308fa12d40eb40c38182030c16a877881870db418480c30b010b56307854f06da030639f87a7018221ec16a87790bf60ba4135834d0c1e11dc504882b0e2e025412984c9021614bc0e3829e869b1cfc174887b07d60fa4244880f14320cdc0fb812f069a25e2174c87b05d217f6244880f0b670c0c50c448985ce17f2174c87b05aa1de42d98a090406183c04388550cce177c2f2864f10be1bdc2448145101610d442688b9101e0ba40fc86488c1f12b42628a63101517f60fc84c1061a145a2fdc381141216ce243848108ee203c0e8880a85ab0da416a44dd8416137216ac235010e199c16a8289067208ac274803701990b5611a8169015202f402882ba81831e9c16a85810a0216cc3bc823506de0314043808b01820d34023866702d2123c19c45b386de0e042cdc487141116061cd854e85ab1e9c49c82d4860b13a406642d5846a0dbc1c080c1010e031c1828145108e0b542d98a0900a21de4145816885ab11ac010821305a901de02287a704b62042022c81100ee011227ecaa707020dbc35082cb0a4e075e456844c808b1c840eb804489ef0c0c40941d78ad6204c29881d704aa1e4445884f683af11e439f81d70ad6204c298897b0ef101de001881111ae011415089210aa201dc405846f0a5e20ac29882d594121de203bc8130996125446187b310f61bfc2758076808b0c0c52640039022000c3d3804511ae12b43f984cb05aa202a022c7a70c220114409409792e623e2022c7f30a5e14c42a787ff09fa26043bc4003808a025c001445f87820c2a04bc3c10e421fcc1d085e0808b000c3f98811008a025c3bc82530f22215c41a866b0bba0c2a04bc83f012e132c495880a812f0e8441f830b08d6117c409820303f21adc3de87db0a2e138c129825b04ba1e4442a873f0e02150c13b85df0bce281438b83f50d0a21ac04c8097041609042ac83bd032a26cc31b86350b02165416bc3cf05ad117e101885508be2522022c0030fe6203c022877910aa20d433584870615117e04d83a10bbe20d443286290cd6088c2de830b08be0c0a27cc20509f1000e40886e30b36000c39040c38a62285a056c53b08ea0c0a001c0030fe602b43bc8855106a19ac06185f591f20c0a2dac23504d61c5c10f809502a20a3c19b84e9006e03340c5838111c1030e50c880e815b000c022c80f0a622862001c2350fe607e42da87790bba000c37b86590576084c41c805d015a030c3ff84ff092a2474405400383f2096c1298791040a0ce401b8045000612544c8880a800707e419c8037008a08d446985b30006199a2eec4770425171e19c82ba8b6b07e43f98855073a20d4335853b08d611dc240880b0996104c49481d08b37166c408459f846217f22cdc7f304a6268c3c8455f83b605e22adc675110e14d642b84f88a67) (q (ReplayFast.packedGroup 6 0x15dc2b8882701561cac27e85391036230c2658495078a07bc26e87fc8a7315dc2b8882709fa14e43fe85fd890218522fdc857083d14e60f7854f095a0b7227ec53909fa206a2f1c39d0ffa07bc14d45398ae2209c2bb860489fb14e42b888270aee17f40f7854f095a13f2055c571104e15dc2f180ab0bf60e04307881b086a18443fe81ef0d411846055860f14ce206a307c5770ae2209c2fd8605918607bc2fec39d0ff917ee2bb8571104e178c28740ab815617ae10987828bc711e424185dd10350a8e0f7854e815708643c188550bbe179443285910aea2094055815d08f20a8c4c940ab8f06215441a866b0156209c2f2885f0aee177440d848313060e743fe81ef00f7153c256807a8bbb230c00988c703de104a2d9c5b3060615ac3fe45c788ee125c17188ae8b6711dc2b587fd0f1a1d6410287590a5e16963f8839110b914360d08260825704ac02e44ed87aa0cbc33b41c1838212aa207c32f0a9d0ee61048543081e090c2e783b90c0a1002232c0d301aa16020f2c1e50a3110e6092813500b9088e2688a72819303242ef8a6c836b0d2c00140c990ca0574064822304061d62064c7590c9e21940ae84790a021abc4c980fb01921cec42a85e5106a164433581790dfa14ec0da81d905de141c23284670cc210e42aa84e6819311e427687fd04b61fec127878d0ade143406444ed94de13b2217c34b07be171a064c337019201741b68563014214bc3f8842f092d03260f984f309220d1c2d285190666032433b45a589aa130c33b442f8cea221c127842e8a1b15c43d181350a1a270429d450d86960e04001833507221fc2276c24f0f1913961ca87f088a70f54197842c81d315ac3d140a9891a03a2026c04d015103a629d80ab072203a20d4c5710f6102ae3c185a50156206c0d48766815715bc2ca86ed0b4a15c43d88589070215b441288f9092e1ff440480ab09ca144c199850d08a60dbc1e98087145218640a084aa89cb0e043d88133104a1e0c1f58003064a0cc41e9837714520cb425f851909da017404384e50ece011c03c8025139d02ae09980ab07d6000c19883d306ee28a419684bf0a3902ae099834b0156101c1b783e706ee1f64196805d097e16ca055c34b06660f4c1cd8a29099212fc055832d0bb301742d9c4ed0a2d16962f083910b430c0440445958b2a178220ac135024a10522cbc33107a628a22cac0b30aca1ac22c4c4790a75038e06980e287fb1d9c1d483fc8b0b094c483441786620f4c320411d840a08442ef88651226105c3408a9710b209cc031811c89bb115c16588d106cd07460e884dc805b074401641ff83a207fa25dc1d1097516060e8884a868b07441a240a383a2028a0acc1d102b109f60e8827c823b074408e457d83a21efa2afc1d11115156e0e889c88a6b07442c2452d83a21652283c1d10b1113e60e885a489ef07442d0404983a2012225ec1d10c25123e0e8859688b3074443e444d83a2218a223c33307d510ce42a86f914dd10c62f58a6e885f28e43ac442d8ad61f32215c5670ec510a62b386e8884b159c3fc421b8a4e086c2324423824a0172210c32d05220db42b1441d859628ca20dc34b066d01d62038075080910660f784cb053507460e88754882b017419683570a35103e13b89e4835b0e4c0d64269896a09a2206c3070c89102e097848e876310541d843f3882a0fca1f7c41507dd0d3e20a834e85cb105417240038862000a204c42f0005101e2168002880b10ac00143eb8866000a098c131000504d609a8002823f047c00141238246000a092c12500050f9e202800287af0f5c00143d587aa000a1e9c3d300050f8e2128002826704cc00143ab8756000a1d6c3ad00050f86211800287bf10a4001434b8696000a1eec42100050ebe20e80028737106c0014377881a000a1b6c40f00050d362048002868f101c00143358816000a199c34700050cc61ee8002865f0f8c001432587c2000a094c129000504ae0958002863b0f9c00143118832000a175c3af000507be1ef8002825b04b400141d183de07442b3832483df074419281d105d61c643f282e7063a000c0f7838107520e441ce86db0fae1f4c188813313a60cd4244836d142907be3f281ef062315ac3cf41ef83a20bac38c831d00060d3433483350ce6172433a88870c520b9c1998331065e12241b687df09020bd416582d10fa60c440f7436d83f222fc4a08a910fb10d36173853b0ad61594240879f0fd21f7c0fc8941152212243ec88be863b15a41a642eb891a0bac29d86690c520ccc198831d06ee14a442e434d83a20c9618187ec85d707441c882ea863b0744175c3010fad07be4f587d683af0e8c23b885c83a307440f787ed0a4a0ccc0eb82e983aa257424b42d582ba28c20f7c1ef0ace1f920f7c1d1086a1f7c19a82e90e3207bc3cf82530f12240416a42e983a210d43ef852710b60baa0e8c34d0fca0ba43ef846f03a2193c334831d0f3e15c42bb856b0a761fa400187ed06da1f4c53f8a1506490db61c381d6863b0db419a82e90fbe11bc0e88655110e0c721b6c2e90fbe11bc0e88651114e1954443836d0fd20e6c22387368737215c127878886db0ba43ef846f03a2193c334853b0fda23e43e98651114e0db4001838d03ad0db642484ad0c490d3617487df08de074432888a7109a1cdc2b685750f3e) (ReplayFast.packedGroup 6 0xa6c1b788c305b60a8c11683e700ea18d2119c3a303de1d1c0d8c30f07220486297873c80cf019c24b402183620484010872d076219d44b9888710ae1cc412982510e8e0f4437841b1804206c4117870d076217820d8c5370762048439e8353046619ac1d2872d042e14ec12382b10bbe179c398826710d626741b283c50362159c1a087450882230c3a043a587620084135828d05020ce415582ad0e921cc41d2872c87630e7409043a58a86081418285670ad21d141a582110bbe20d4342866b0a7611ac28e851b0a9a138c2498408860b15943a342b1848e1cb40908021054209743a380ef0aca15b42b787490e8a04b40f88421065a14441b68408848f008412983f10e8d0486396873b004214c43a4812105120ce412385690872159c3a285650e8e07bc1a588c307d6239c3a0424780420a0412341218e760c141f8874700420ec4386812104621b3c1d485e10cea221c2cc825d0de20e9452482a282430ec4386874500420ac40e9832d02421b3c1d485e10cea175453841218e1a12340108121030601340a88381141d0ac6386848d0042094c15d8731021e081415886cf079a04ca158c3a905610ec6010800d04a61b3c109873112020c5a187c5650e910c1629885670e910ace2488439081105de0bb860b04ff0fa42a742478cea17a4398424587560dba11fc5710e8d008639680210e6508ce41a8a92845b1314540422b87b20a6a114c3d906dd00fe01f803d044f08240e84215842a108c15d4215826a0aea0fbc4950696146c28e84a5056507c615d812d04cd06f61a383d5081100862b58020835704c40fb418186320edc0b4c52d1405059606a80d10abd053611f85230489029629b80a4827300dc09880cc817f0b44488862310be22ea05ec1a102990296298800d0f4a15ac404405588320a8a010c5310155003600680bf0301003629b800d027202940108169042602f4010800d027202940a2835f012215bc12e86091031008600681650466060c028818b042604cc02a8145004214c40b5c63f043a10441df80f986720d2c1f54055801a04e4052863b017a0e1c052809506be084c31e809104a20b8c3c385bd040a0854318400d82ca08cc0c180510316084c07c800d014a22cc1168531010a0a040d58055037a00840a48451033a12ac0b58266837b02f41af83b0835703e40068233014a14c40b2822d017a0d7c1d881aa81f30594119818300a202f41af80f90a620ec410e822b035503e60a281650466060c028818b0042084a006c1650466060c028818b01f214c4331861904b6159c0a68495001903e62b280f882cb08a40b2416b8a9e0cbc1ea800882cb05ac27481f0817b08cc05e84ff09d206f40b2866f014a0334298822703e208b2113c7fd0ace1fe42b483ad035507c60bf8233057505960b281bd846604fc469805103070a2c299416582ca0bac04381698ad203e20b2c4ff09d208cc09c858300a201740c582270ded04e61198304817b060c05e81390312084c119866f0286051429b80210a621ff42b48565026608743fd833904ba0d2c30b840a827308cc0528537116608b429884e90ffa03342b481ab084902f6043830f017a03e62988618817b084c29b863708d604e40a1814500421404298874910361d9c05e80f90f3502f60c48233050202f40b440f984260a8410c8175040a21bc102843505c60fd432781f108c206f40b285cd0bf2196c2738545032a090412380f904fd18de2988808861f15440438537031208cc2b4813305d6160c0458637061e104431f8567001918fe099821d036a0ce231bc1330312084c1198143028a008410e8339069625e41f5430591660c120fbc3eb01e625e20d5c33903ee22cc2748233085e109c0d580f10c2d06061198181006e0ce41164617808e0ca430b42e5877e0b92317c5671395085644382150c7902f605e82ba89b315cc2b4882484af04c4091805c82e70e4440240b982e615ac41288ab0aee085c2f2883510be19ac40b852f0606201405c86250a7612b41c382a30ff105ce455857702e613642a783c5065e07bc12b43db90ca264a12bc7f913ee0e74235897482e722ac2b588250ae215dc15083d51182095c13083db009e05cc298884e87b70f541a3830707b61fe402086e90252043420443db868e03b41ed4257915615ac2bb83d5104a0d1c18382570e0e18bc3fc892f049614bc0b98531100a013c3bf86350dd20454436463585d60434202462f8ad6209431785310efe11dc31a41738ad620942bb8347062618bc0b985628c6b15ac4128855106a19ac29d8387128d18ce1c08a088c5f15ac313c3031049117622e83008c3b0ecc2034617860e0ccc204810b08210d6e1ad809d06f11856439874e8bdf1d34129874e8657094c3a6427d8e9a094c3b2421d82660aea0ddc5130a9d018e10e81bb10aa179c2dd85ef016e1b2c031827c824b15944b685710f6215bc09281f9058a152411a82bb0c2a05241338283069600dc03c851d0656011a30ac14514c104961628135024a01741ab816d0c27036418082c88c23120442e460f920a181605587668a7302ac3d8450387a20e844b9830a815702ac47f449d8782125a1ddc3250e15019e171843505a219a433586730c52193c45385c9077616f40f88461121a019c17a80fd037a1274281865e89fb214c45389cc8157))))) (q (q (q (ReplayFast.packedGroup 6 0xeb420342d78ec61fe43cb817f041216243838211107a19fc2a083d10a9612b42f3886b074216a41b3846b0596110c22b8816856f2a3c29d425b8ff205fc3b181d18b1a21520bfc7f90efe16243cb817f0ec6081429b83b082ff1e5c2f785890e0e003437483a10f8e1b042988825020e150c12d80210ec6081442b85df0bce0fd42dd886b077a05fc13583390482090c02f8195032203440e882d70ab505fe2f7800d0dd21e5c298876310ae179c2dd88250b5211ac117817f042a0aec27f810f004a20b20bfc5ef045e084c00686e90f2e215c2ef86290b520e8429b880506a60d0422d837b02fe0ada2d4c857106e0c2a2c4c5ef0b1225b42f486e901c21b042d487f900821eb43b182510f2e14c43bf811d128d16a62f7825d104617a437487630ade14c43bf83250bea17cc40283950b5117d62fa88230ec602e43d6856f025917d6138825d0f5917ce1d58335080d17be3b180b90f5917a63b180b90f5a022c3fc825d104602e43d6800d0efe080c10888350cd623e42e6c30312d916a6101826d10b9162612e882286a3000c1a884068287050c01040a58ed6029438a446387521b4213ec1db04f90bbe3d78739054509f60ec865e820f25b4411402d85de00b423186550be609f2016c2ef005a041c23c875f0b522194334853b0b12159c2b287630eca230c0f7839d0eb116a6177827d8b521d3c083852f0ece1594537827c8b530bbc083856b0b1314bc3b344db918607bc1e289770f450fde1fb8674820f041c177c20302ba11e40ef820f0bbe1794327859108ce0bbc0bd44c7898e136c4db410782ba11e4083875a8897132c151410785c6041c24b42c1870e2822016c3a30aee162433a888710aa15bc3b285890cd2193c432847902ba16a400b82c10ce61724314874f04a61d341198767005a112a2dec3a90a75166e51b867483c301240f0458384760aea2afc2530f2514ce41f8316885315ac36b41a787ce101a0a3c6d10a66153c0d381470dd2094c36a820508521bb42c186e51202157a2c1c3a50605157e29984290dda051c37484d7098a26fc1a384870a760e042028075021910a60a384288a67069c0f786df028e1ba412986d5040a14b61088513906a19ac288c48712a1069e0a389fd0dd1051e03386ed0ad61b5c0a3825b118609740d3414783de019c376856b0dae094c36a851100ce1bb42b586d704a61b540f786df073a11a43728481028d144636f839d08ee051a1c2c49513ed019e34685510a2614b419781ef0a221b7c260852f06061b841c289f708ee019c372452d8a9e134426089bf068e14cc15986d70a0214b42c1453389a213044df83470a020d2c28585630a620cdc369852d0dad144e2a8851309820a8c29945138abe140429889390a9e1b4c4df85130a5a0d1c15986d68a671b441e085328abf157c2c1c5310da5157e1e281ef0dbe14bc370838506a625fc36845338dbe17d4376452d8ad61bb437484cb0dca12b41818a630da114461ea85108a470e7404b4511865e26fa0fac1f50041139e26084d1085913761c083eb06662752267c4cf004112f6400875b130a1dda250c56f0ec910f61e987d0882b159440c431d87ae0c72200c56b0f5d0fde1fb875a86eb105428e8409069a0cb2093c685097a049c29a843d0ab218e41a083750801127e186861284bf097c010449380821b92248c07f145d118612d8a3100410c161828020829305240104059869e016402780710237234c08d43e5806a1c4218ec31d065e0f9218ec9c3063a1bea218c2350439108e2b8874e8843082413b88e287e315943b241f383e600821f4c4c114ad0f661f48938876f0e4c49d424f849e00821cfc39f07d5095612a802087630ec42b9870707061fe21d8c5731009096612c8020874b096c50e802086cb096c010430f90ae2952182c24f04b61e6213dc5ef0ec909c605c876284c314c42978776846711e4218420b8a86090c105846483630b441ce83670c46217c532412b823e04aa0bbc967069d0486090825d0f45048612e8080804305dc18281210e760e7439680210e5e0184010872f0e5a20fc3a081770e5a048439d853b08d608cc2b383c504f613720bbc74900421cbc39681210e76215441a866b0be9048639681b102420084397820310ba09b43a4412182421ccc2b2874704c21204246848708ee1d043868745118612241ec817684c3008439782030362217211fc4a1093d08b61388220824315dc2b8874702421cec0f7822c824315c43a38575047e1cc42b587490e8a00843978a5b10aa179c2f2886b10be0484461874104c212b452142618ae21d1c2b58749047e1cc452d80210e5e21542f3886b0a9e04861e28955024108fe11f857704c20c3c2b58748861f15d43a288c30e820c3c116873a861f0c0c23785510d2a14bc39e838700cd098611e82a1063a098216dc46f141a22ea158c83f125506b618b81ad0cd1020e1d583e70992020c1e142339186159c3a2422d84661d1424381b1045908ce39682330362008439788c300c21d02119c2330e59091e1fc82e884671d1c119873d00421cbc42a88350aca19ac3a48497060508ce119872d05621d1446182470e8d0ac6010872f0362166a14dc12f03fa01e2123c5650a5e1d22119c1b10e821204116c0210e5e282439641b187020e441d483a30e7a1b3c11981b10e8e) (ReplayFast.packedGroup 6 0x1d9c0d482530a7106a63b3853901521cac3c1800d0dda018c317844081531e0c3b380ab0f6206a411e879b06ca209c48080a8847b1d9c05587b10352093a103c3650f61072612e80ac835318143d881a90dda07244128207049a1ff4246823c849b08c40ba82eb0a6e05aa103c7670c0a1ec42b78827091a094c3cd82050799072630287b1040e072211ec95f0ecd081e3b382530f36215c29b8835042620240fbc66b092d0726280862e83531d9c031848b1049063e3b383c1015105a612f80ac825b04b4056415f883e1d3208ac2350e1d044e235846f08fa120c220834b0142146a07ec1350369035e06b837a81b7151434340d781fa05a2056c3890de5025e01685050c49020e104857c80c7018c04b877280c7025c41381a9012e209c3b38063103602cc35880ad1256093c48140638166018c3c180830f620ff439581f900720ce40fb82128107025c36e4063812e209c0d480b302261ff435880d7012e209c041810f00c61cac2ca8035091a19d433985990b9204541d5824507d60b2c17d406382261ff403189df0e15018e04b8767054202cc08987fd0d62035c36380e110aa177c41a88650cd60c5c0a480db08aa0914404809b140a24c4031823d04cd045649d880881b712540fc80dd028a224c28e8619061a0d5c1a5800900ba036c1a683c28227025c41380830f9e1b1c1d081150222044c1e8876711be140c10385b9091a11dc39582130f06080c42a84930fc6179c2f2883d05a60b34290852506aa21ac33f81490a9612c42c0855b031e057c2d141158ece085c41a866b062e01043d8870b0ece1b1c109878304a21e6c08e85a081af020c08a87b101ae1d9a08ac041022a0eec3fe40d7812e209c05982a101de1ff42cb86b1097e085c41a866b015214ec18b872b08d60c34449409781ae1ff41d087670392206c4618469078a025a0e4c0d70ffa02ec3b340d78106183c3858117022a1ec408781ef06ca112c26e881b09761d9a041c76701061dcc04187ef0c1e1c2c1fe872b01060ea42c285e7106a035c2dd886b0cd61ff44168aa31141035e41a866b1256206c46187eb062e1222041c0830ffa035c10b81c90f36020c3fe80410f620ea42f388350b7621ac335882d0a7623e4179846906ce209c1e884a283930ea404187fd10ae20d433588f90391020e1d480830f36081410888350cd60c5c0e4c301101216fc2f540dd86661bd2041c08301561ec4261893f10360ea44fc872b03f2125444982170a3a20d41a5866b05060c5c0a28457061a07243ec80dd0499020e05587b1127e206c1d480b3099a12fc2cb8a2901060a0401c89f90e5500e60fc8495045e00e410a408381661e0c04185bf1011130e49f881b0752085c2f385bb1212242a25dc8cb015a1e6c12988268947094438544998406256c2bc449387a2233c1b3447b8a0e12ea116c32f13ed027e04f822c82d704cc026832d02d5116e161827f0195110e0b982a2833711ec4f4418b8336021c306411b8236062a220c0b90e4d032e00580ca8337066c255443189ae103a210c3d50f990ef63b5877500821b4a0f8c1f10fe9032e00480cb0ca507c624987a88043131c01041a1834207c20d5c1a1035507960f28020877306843ee437193da00820f1c1e3004107260d081c88333066401041a5834a0082023c1a1008d066e0cd8020835f06bc01043418342138216bc1a109bd07b60f68020833b06840ce414f8342053a133c1a104cd09c6261802084db1354010417389a60082083c4790b360c2a05cc763020e02e42e68822820f05cc3b140b9820e02e4136417381721eb40b9882304a6041a0b9c76308ee02e43d68565104a09c4374800d0efe215441a866b0a5e05cc29d427184e2208c2b8896d0aca14bc3b188050a620e542c48707020e08f4360877f10aa281404d80630bbe21944984271820e09c4136c2530f59041e083826d0efe15a4298882484db0b5c23b8a8f04d90b5e083830309b109b6428810684b710d42e34107820e1dfc3b187970bde00343748857106a19ac0bfc3170425041e3b187970b1208240bf85ef0422177c432825b0dd20bac11a813304da209431080950272041c0f783eb144e0dba136c2110bbe219413685b5086109b609982eb03da0144133836d03de101a12dc7970412084412d882505ae20d4335853b04da209218cc2f106f90b5e1ca894684b71e5c10482110bbe21940bf854304ee016c3108a05012a20141d483ab042220d433585df0d0a14ec22e855907f213220bfc5ef05421e5c2c4870702ea1f1c3fc817f0412096c3b182110bbe179c43283f50d0a21ac16b8341074216a448983bd06e20c64313854304ee016c5028805077211742ac4319841209cc10f81b9084209042bd85210a8a1a2418c853486e3082410885a90bce21ac450811705e624ca1a0c7630ff21e5c2c48707068215a4418894710490d063b187f90f2e05fc10485890e0e084441a866b0bce21ac2ef825b0f8e0dc4402838706a622941de853b0632189c093c3f510ca150c13b805b0c4210841a081b90276027c22084a3024d0dc63b1879702fe08242c487070422177c1fa886504b605d41b8852f104a150c13b805b0c42108412181b902ce0344069858685af05fc3b187970b121c1c10487f90bde0a842a484990ade03bc4028107066a0b5c37481330763)) (q (ReplayFast.packedGroup 6 0xdb41a387e7065a24641f480cb016a051c099859f0b62033e1c88060816b0e54553407380e601b4159841b0169032e280808f89022462039c54d00cf014c15180670666153c1e283d500e5019e036806702660a8c02981bd011e0f14197807380e613b2047c06d0196019c46182b306da0cb402e85190a3a02842b086f70571019e03682a300ce023c065843901d6019c047806d019610e40de80cf0546014c19784ed135e0a641818a67132d023e151805306660c0c297854f07aa13b412f8531011e1902067c2a300a60c0c297843b0a9e0f1406784ec81db0f041ac40eb85660fac19a83b2819f225c12f40cb83d62682036c06d013f0cbc49c406d80a6027c03682a30cee032c1e280738a6214bc320825f070e01ca065c06d0a9d027e036809d87aa153a036c09d00da10641c8839d0bfd027618184ad03f61344265806d00a6265c1a383d50832101403a80b50fea0cfc2988295013901b6029850100da0cd41a383111186027c26887390fce032c175822301d60c0a04fc06d0622153a036c38100da0cfc199834b07c214c404f82eb016a0a54082809d84d6230c18180530a9e0984256817305c603b43bd86bb0f821e4c104847705c603ac1da83c3019e125c334867310ca0fd42e48221043e053417a809d02c2065416982cd0b0103b621a847105a2181a075c91d132d02d65448562813f01b41f0834b06660f7c02985490a0202d4271852f0ac6187414a8443013e0f0c06582ee816b01b41f088c3060602d43d484350b8e25f205ac52f00da0ccc02980cb07c20d2c1ef861d0546110c497850b0ac60a5404fc0ed0a1901b6029809f0a5e158c29884f3016a01b402e80eb07c6095c07f89390786032a075c38100a603aa036c3810a5e14c4029806d01d710240de83c5065e07bc12f86770c8201ce1a9811280db0e0404f852f0ac613cc2988303021e0f8c12b807300da230c2a780670a1208e408d822d01d618b425e40eb8e960f944d640b589c60c0c07e87a904b61e9204fc0530a92140404f804f02060504204810f026204ac05a87a308860bbc075850c816b019c18180fd0f5211bc1c0835f026e0a4c1de853b0cea166405a809b04c104de033830301fa1ea423787850b521d3a081c09f0606014c0818041028e0eb409881630811044e4bf87d08207027c029810305d604c427684088207027c1c080530206116c082875909da0a4c46184090eea07c40e181131411040e04f804f0606014c25684cb09a205cc06581bd0256143414980eb0eb21dd453181f081d7092c497409f80a60a5404f810503de0a8c175840909a2040c09b80eb024224bc065409f8606014c0ce8041028e0eb404f8163878a255c12f409f860606740cf829504d60e0402985511186102408781c3053a157449c85190366098428d817306a611ac48e877b0d761e4c104853b05d219a433a88650c06027c15381dd132e13e41da8162833b03f43d4852f039a1e920a0c3d5065e1f3207ec053118610c4210405389d61304029854f01fa0f840a040fd89d6014c2b1819d01fa0cda0cec053060613ac26082a30ac612ac1248105044a0982082c5b30f45014e029831109d613040ce851906da070402e806f020a07a4196852f0a6208dc03f853106da13ac260819d0a320cb415186ff00a60c0c29783c508d6019c1de81a5035a1fc20d2c89704c10676260839b0a9d050626085190382158c2558249034a05040ce42618a5e0c0c13083f711f1097e1ea832f0fcd09663a78a510f5d0946070831c848b108c3b2422d8e221c8c030870e840f0c8416b41cd870e09ba0d3c32d043903462a085f70cfe0904121854b03220354068847a817b0f4c4d740918606018a003c35f01c210fc04880070179063e0ba814e82531204422407f80fe172a092c129015902a601b849081170964056406381161bb4031882501521d9c42a88350d6219ac19e40ab87aa069a045c0ab0ffa1d9c045872b115202a2055c08b031e053c09288270ece02ac103418f824a209c045872b01521d9c1018855106a19ac24684a710a20e041c880ab03de202415187b1048a131409981a70fb10496045818f0e55022e116882712da07343b3808b026614e2045c767045a209c0e680a90406022c1c082eb0ffa018440d88fd0249022e04587b1045a1b72045c22d039a02a43b3823503f20aec135808b103616dc2ef88650cfa025409c8283029205145308266811708d40fc82bb0ece02a4101820f090209ac11a8767045a073405485df106a2194335867d0a7602541ce81390ffa0a0c045808704ce050c30c422d839a02a43b3822d1036120450483810bc508b60e6817501521d9c116844104a2097c26284d714520a04175848710aa02ac41a87b10cd604cc29d840707220f9c404428182ea08b422080a90ece1ff4289885484bf153c128c1cd01521d9c0f783d5065e28a42628855106a19ac3fe89f711f20b12116c1cd1186112c2658495045907360ba80a90ece15bc4138251103615cc22088c30b6e20d42f687ef092a132c11a81f90532145c18f81cd046a21c41a741cd82a2073433c84e91249094624087670152093610183cc847b094405641a984be19d40568255110e0c3a042c085015905fe19280ac815306a43cd80a90e561e0c3b386050f6200343768857106a19ac0bf87828353) (q (ReplayFast.packedGroup 6 0x1d4056805c833b09c40f2419989c6096c05040e181c20fba08fc0e107e5011e070804681bf038406f40ad823e02b20cac3d7015903c607880ac81e703cc05641938aa20a7a011c551004506462a884fa8307154420840638ac6018a0c0c36d00c505de18a806282e70a440314171851e018a0b6c33b00c505ae143806282cf0a34031416589e6018a0b1c4eb00c50286050806282b7157403141538ac2018a0a6c52f00c504762e281808083010408e4141872a083201cc00d007104f60db827c826f0ea441d412b817213ba047c43f011d00862678020825306e40b340cf819e1e8a093c74f016a1e92090c0010ec5044e504875e822315ac031830307820c5a082c34700c503ae070826681d30c242064019802e0064498869c8197000406540cf8542032c2bb857100021fea065c5750bdd03262a082051361030619a8062816f02dc2bb800107d902de2b88818815705dc28a40a386ae072c06c409f86720aac1a5851c8127115c1ab830d08721f641e98375069601741a6836b080d023e1528a3d104502362b487ad0002297a03dc76300f300041f840678aca1fea02ac2510159014e15184d7098a019a025c199095501162988062800f0f9c1d84001800e012c0008092804b0e84272400784ba0092000c02504ba02b400083d5000e0eb402588c300aa001c1c08025008a094c20f82050c21011600083d5004a014c00383ad0702012c46183b500c614043fa88010abe0d4c3e08205133a084425383cf0bbe179c41a872310d619ac00688a511f214ec093877a800f00041ea88c3004a0d9402581330156101c1a683eb0696097402e83f90592094c02a80070fea1e4c400839d040a0d4c25382e90e460d5c0b68044800f02b410b88350cd6001c034c7f10902223202ac75f0eb201e43ad404b80020f54461804b05d608aa025c04b00020f54461830707562752025c00107aa230c012805300c6051c12982a3095a01541c0804b0ebe1d343ad892b0cd219ac43288a709ea03043a5404b80020f54461802500a6018c129825d015a0c3c2ef883510ca19ac29d8477042612043c9880109ea1dea012c05300c615ac000804b004a0f5446187a90e9e1dac101820f0bca217c03d84830cba1c52012c05300c615ac01287a300a6018c00083d5118601a2012c0250a6e00041ea88c305460bac2568147011a1ea43a787a5090202d2046c0530ad6018a012c53700a6018c00083d5118608ac012856b0f461e9403cc38705c101de168807680e71d3c05d87a28097014c031800107aa230c039400180a6018c00084e70546014c031800100e6177402980630002012c2b5805300c6230c22981ef0e9e027c26d871480e703a4031806982520092025c00100a6018c025842d08a624e2025c05300c6130415180e900a6018c53380258ad61ea2000c001004a0fec0008025009611a4012800100d21234391406989020002025c1ef118612342408722804f11bc23c8722804b000423b802505420d7c09081f9000211ac24480cb0a3a0ccc0048067011900960008501004a12240478025091207e4000846b0a3a11a41998481132d009623b800180e61304151825d015a094c0128147004e000404f83a9009621d4187404b85461d643af88c9036100060298063028e009c1b2825304ba130415183a90a7619d43358887042e214c2cc83a9015a1c3c3ac874d0466162c01a8909137a02dc088854f078a0d8c4b588eb0a52149400080a30326054c09e402784a6097405684c105460c242448413075214ec33a866b110e214c453830f0e1e1d6448a875e804b01cc0128026807f1d2c3ba87110af21a0a013c48906ca130418482a30826053a012c07304ba0d9412984c10546014c0318025015a14dc02580270e9615e41ce84a7019e1c42013c2a1073a074401382330e99009e0e886990ea2126c2a4870f04f6027c3af8a650c861934325864707ea176c1048277007e01e416885430346009c113820b00d20f3c18d402785a2164c0d88027079e03aa03cc2d10a8612e410580eb004e164a025c49b0eb21abc3da878d040a1dd406482770e3a027c3fa843514c6215c25c85df0bca0fd442f8a2b04150096039836504a61304151805300960034118810502d600941c0875910821e32012c07309820a8c12e83650096094c0068231020a044c3ad869900a605ac099830900c61404095832d034e10442178339081214641e284e300be011c03c802505c60e1c4aa862b0c3e188c1ff864f0b56119c17b82f902b60b341a2412b8462003402b8183113a05c2089c231001a014c10b88350cd614ec1c0816a820b097405684c105461c3c38e87130e3e001c39188c3078a236c4aa404b86ca094c12e80ad09820a8c0298063020a012c3888775019f027c003877a8097014c03184c10546094c08282a10a92033c089870f04f61d6c2a18209070e0d4c04f875f086a012c29d41138af223f2067c4c105461d6438e87f1013e033c3fa410581fe04143ac84330f19041601681030e9a1d6c1c382328207085c2ef855507b503fe3a587750eee15e41c3885c813f1304184838480e7027c03940fd861e20d433585bc81d70904121819102c901ce005800904a61f243e8820510ba0b1c033839d0ced01b608a821c80cf07bc175826480a71404029806d00ce12b42688073066a) (ReplayFast.packedGroup 6 0xaea0fec027001a07f43bd416182c2169a053c3a91411009e013877b014e15a402240a7804e1dec00080a7102d009e39180270ebe094c3c9820510ba082c2b4838d038d082e391875f04a61e4c01382050002205c230856703d7057404841d787aa04cc00340278a56009c0de409d8ebe02741298793040a0a8c070c573102e075c0de409d813a0c4c184875f04a6153c3c981c901c2081400088170fea14b43af409d813a265c0f5827f0fe907f6000875f10aa20d4335884712a107de022877a83d71d7c04e89970a9e0f14197831f073225cc2b9853b102e11ac0de851d03f2009a04ec09d0ad202740e482c30fea1d7c0f5877b04060e0c0e341eb808a15a404e418383060faa0f4c1530811055620481550a31073e271802d0141071e0a688008383095c0da805c837315ac0d9c56503661eba0d5c06301821d6c1c88181065a0fe4022809105c6061c099806d05d617841f5836f0ce60cfc20e41878e961b4404d8756823f09ac0e1816b02ce07f41a5874d0e9610241f582090182054c175875b0a361b442358140823315a403c842a81eb159c05c406b826600dc0e18187057500ce2b483130612047c0d581bd02c601143a5815d005a094c3a6820908f20d94280849b074600cc135821f10ca19a42f0403382ba1a64031814d07f20b943ad848501ea0b8c3dd813d0cbe00cc1a1892d023200f403541ab8aee1d3a0d3c3ad030229d20a1c58108ca151c121410984e6113201ac035125619c44d540a78ace011202ac20304261e02002c3ab000900ee001803b0381000e099800b000207e411a82bb00060a641a5828301e603ac0a44003800620d402a400380022064099823503f20aec135800d0f0217b432880a702121d9433e809509920e6c1bb80028213000440c866b0902223440340a78002002c0fc83e1075a14640dc880709c60b8c4934055800220641e2885300aa0e0417583ad0ff61c0c4034055800200343c08133046a07e415d805503820a143cc820904221d9202ac133046a07e415d805502160424264405580020034099823503f20aec005800307360d2c02e8283039e145c173801d06fe029c33181c700aa03ac0a1403b834e14dc001834b00020a0c3cc81c302661e0401d80950c4217b441a800113b9000e0d3832d0266000400580030a3a146406084e3039e01740c9824f0356072c0e6801310310706099832d057600040c1833303d207043c041838016000c28c83bf0306054a0f4c32d001604cc15d834b00ba073c28b846b0002201c1c88a090ec9073621f814e837f040c3944195872205fe180880682071e0408181cc8017000400581550a02023c40c8371001212b41e281bf090205fc0ca81e903f21d94553813707021bac11a821d01d60a0c1a581aa83d300042004195801605541b88501011e053a0aac565001103b60768714801700242b283d300021fec0048565001606541e98009095a0f1400081bf0ad61ebc2678001073a0c9c1e2876512e6178439481f9046a034610e80eb008e0a0c1a5840a801706541e98a7c80130c9c00484bf001605343f38091001212fc193800b000205544e1400b81a2002c25683c500020ed41df809100c601140a681e911f20e74334866b06c218a432788530cf60afc16982cd0ae21acc475854b08b2150429e81850b0205ac3d2876b02c21c220f4c957100d034600480010a02034404783d30ff503461938009097e03440a687e7012205560058009097e0c9c25683c5092e19ac2b8867b0f9a152c0f4854102d62712068c0090016133c1e283bf07a606540488063008a05343ac87b50d5e033c135816b03861fc43c6857900be125c33680d08017002425f83270002140428581650142055400581eb03e310f43ac41eb88ee12fc19384ad078a07ac0a687e70f8a07da0f5c3bf07a6033c02284390eea18cc0014155811e07ac3b2400b8142002425f8327095a002c0f887d0801723e4335839d02aa0652004c00b00121fd410583c5029a225c400420b88ee0242005c481001507c62b880ee801700041e284ad001206fc005838107520e441ce86df0fe2033c09980c10006142c1a581c300c506fe40c87fb09020e7416884fd1085035e2398090801714ec33584ad078a06fa004c3d3064e12b41e281f104e20dc44cb800b0012053415e863b09020e4429d86690cd618a4453867b0a96147c290853d0a7e111406b809083e3000419384ad078a0d0425281f1103202440a68801092e19ac2b8867b0f52152c290854105d206141fc816b00c507c625683c503e2082c0488477029a163c3ad420b83e202441e28477092e12b40df866a81af0e4417182cf01ae0ba20f8c4ad000202440a68807072207ea0f5c3c507a6148c3fd41e9800212fc15083270fa200244e180ef0cee15940bf806307f20ebc06081810fce0cb454582e907220aec11a8529094e26ba0eec209028107362b281cb8e5200b43c041af800205ac0e180eb069606bc20541c382e605c402e41c18266000419c834b00060efc079898905d604cc0b3833905160d2c00185370305008e19c828905560d2c011851a837b06cc04841b985ce23d20d9c569000106c63d680010f5d06b61d580c1099106961e8889681db020407680ce83470e041c3840701821e92002c00513a9067e23380ad87f2138c0314075880e)))) (q (q (ReplayFast.packedGroup 6 0x5cc02880750696056c0aa4075814a002a024c3ad01e601d201ac00502d600d40758048812b04d404a4049806a00140e1800b02a60414060817302ce09ac024856d01720d2c04b81f5033a1f9c50287d08093001402480a4812b0bac017404982e601440e1834b0a3207d40ce81af137d00d60028027011600d41d48043896e07ec0484035800a070c005808b02e601440a980c1026a059c013856d017202441a585190306002401a82eb023e030c369403580a20ecc0788426806304d4370875b005e0e0416e402b84e621542ef88651226179442f85e7052e16ec31483b7006a00c401584f709f2167431c840305fa0f2406a8a410086039a01ac09b07260edc1bc837d05e20bb44f0402f846a02a2005c027039a002a014c1db0069002e022800a801f215c182400b801e002c3948027090600143c08029005e018c27181cb012100be24187cb04d605ac0e1879900be0ea4104853b028219a4335880710ca214c453857d04420b6404a81ad0ff500a63c087290f9602cc1fc81810182078c4038395013614ec334867510ca18a42cc882f06b609ac0458583049e00bc0878799005207fa005c00f004e002c25b8049026e1c3a034c46f01210126007800b004e12dc1d480d68017003c0058005004e022c127815f11961c3a005c00f0ada011401380b3000a002c0348063013a10e42c181f30efe1d8c241845f13061fe41c08048813b138c0b2816d005a1dfa034c0b3030204140f1858308720f74034877f02ca07940ce826d0c8101a62418069011603043ad809d034a1d62034c483014d002e013800502e6070c0f1813500d21dfc1a5809702aa1024050800b0572147204bc34b020a054c0fa819d0c8101a60e1813500be05cc0f1816b04d6120c1508069075214ec334867510ca175453580970f2e082448987bb03c20f1c3e3857c812f073c1a5815480d309ac24183a90a7619a433a88650c52175453580690412150448987bb03c20f1c3b6857c80d30fe4060878f072a026c417400f804e0734007807700d2082a03bc0450e2101a60078069008a1b4a034c005004e01dc034856d012e1d2c05e8762812f15b40998483012e0bac0578063080e0114064c77f02c6105a057c133030203040f182bb049e08c42bc885d07221dda04bc1330542025c05787750ff202f60f980b6815f03bc10b8877080d025e09981810182078c15d82310eea0f444b44069890605ac0b387690e9608142b6885d0efe0e0400c400f829e003a00cc173065a0192007c005004e003c394876509060a8418288550bbe1794432859110be1eec048815d012e0062007c00500d2003c366856d02660bac22081f300ca01cc0578063080e058c05e40af80e604144d781c713a901ce198844680cb04cc0b980730385003e0138077000a01a4241856d001e019404ec35f0ec6073c0d580630662071c0f84065849e120c15085fb083e177c2f288650b221eec0f580198432006433c817902f609d4032404980c6101c271833107a600b40bb89b6801f120c150826b02d605cc0e181e300be04d405782030bf6107c2ef85e50a82032443283f50b22217c121824114d619e433e87bb01a603dc09d804902b207842eb817d032e003c112406980ee009c034871d013a1c3a034c077004e037c2b6816914da1fe441a81cf0cd6018c060806882d3120c1e880e10ec6073c03180c10263225c3ad40df804e120c00281730386078c09a856d015e080c111885d0dbe1fe41c08073869601cc0608182815f1d8c0e7834b03ea06740aa81050fa102761e881fc80ff0eac03f406580ca078203fc0c1035a02bc203406f80de01fa03bc08b000901062e98040800b037c002809d00ee04c41054077800a08640138571041a01da098c5710009049e5298090813b00042ba80b880ef1e04030824480e704c40da400580ee037c039809d03de0a8c0028027000202e423e812680e701dc36b8073004d049e25681270dad044e314809b1169027603b809d004e1d3c3d784b7022501de0408077019d03b628881a30cd502962b680b8813b03b43d7874f004e037c00080b908fa02940b482a304aa098c082892f013a03f436b409d83de0bac043809c814b03b43d7874f004e037c00080b908fa033c03b86d7074206a429d407781da1ebc01380df000202e423e8175044e02941a9838700ed089e113814d0f49089e07687af0e9e009c06f8001017211f416040ed810203b2112c4af086d03b63a780cf01da088e1e8802703fb12041ce897481db03b401341a390a6229c52140ed819e15243a7825901da02ec36b40ed824a068c2fe40df81be1c540fe80ec83ef048c08881f681bf037c0fe85750bde0004105802700021d942418a09000208360a68391100d082e022878083fb15c406f41f78eca15d409041c782c606041cd819c8247051c3754113826e1b5a076c729000215d422040e189060b441ce83590f16217206fc0ed0e9d009e06f80270829037e022877b01221d7c42a88350cd6125c0e340b78462087204ec4070246037a013c027016e1ea2013c09d0ebe009c372825303920c3c2b98835102e19ac0de8477074d009e04e80270ebe0034129857901c1027600088170ace027437281f70002211c1d48112813b02742a68027001a08d409981fd0fea0bac04384070182060451780510386) (q (ReplayFast.packedGroup 6 0x44002856b0c2a1d92008c011005315940024011831e004422080050ad6009c012800102461ebc11e88cb0f31004622080050ad6009c012812500021ebc39480110006220c0308381073a111c4ea87fa804b15a40024011801a1bba002c025007a1d94014802700220014127879910ae20d4335802f08de214201ec01106ca00a2017c05509020f3200ac481004d00460488015000a009c00884a108de15bc50986ea8023009c00a80050022010c23186d10c020b6c33486750c9e17540c680450e95004600280110ae61102008c045000a00540138029039200bc368874b008e0cac25c84ad08de0e9c33588530cd2045c21a89110eb20f6400881610079011e0138005002a00bc368846f12a60e9a01ec2090cea170c33483f50ea21a64161854f0fa20f1424d80e308ca050c072803d0211007e28b82c3003d00be2378a1308de011412686d2803f058c3e84015805200140138015003e15bc1d1820105b619a433a864f0baa0634105401f94d212841d1800d00c2274200ac0050ae60014013801502ea0ae40218763074601143a58a6708e6073c3ac84ad07b202aa00ac029004e0a840028441039200543878895017e1d640a6802907b207e4002804705be007c32c86f705760d3c02e80c506de05940a5401f83f200340e18171055a00dc017829b02360da40dd4015800a009c23783a3141201dc01380050052110423781c9002a0e8c504800d03f21dd41ec801f095a0b0c2a7864102c614641a78369029a00ca00fc029001a094c2bc801f004d00561e5890f0a520052021c02708de00141d1850e80670034097802e8053001401483a3004e12043a78a09095100c62e0811a805315dc00240258ade001200ac3971179002e01987d0800b009c002800b0002005405c81c900520d94129815f004a043c022814d0122009c23680b3143e1d2c231875b020214ea012c015004a002c000800500620a8c02182bb00a2079c0c0806302de0242021c005001600c401481ef002a011403f802704a607240af8365000202e4135884707520292018c005001600540148027000202e41b284b5075209a40768758805300540058001000a051c006813300520bac15181ef07d60c8420380c1005e0432014c005002a002c0a38025004e000442382530392057c05c813306ca00a40a682bb00a2079c0c08063012205bc2a783c5143e04c43ac4029829a0014013800b002a000442380290386051c00680b906ca12d4018802708fe1d62015c00d026600bc1f08311013900a60e1814706ca000405c814d096a04cc006802f00620e04504847f0ee9005602280050016009c12981c902be0d940008847002a00ac15180430016001400a8365000200a40134043895a05340008069016a2012015c015000a002c0008027029a094c0e4815f00ae0d9200ac005001600540a680250002051c09982bb00560bac15181ef00de0e7a015c005004a0054005814702660aec0e98001108e009c0a6825301fe0244015870f0ec612cc2e8402b84a607240af8209074a04aa00ac0270016001412981c902be0d94012800104d6059c0b981c3055a017c4238015075214ec334867510ca221c2ea88570e1e1d443a587630d22020a00ac14d028e005417581ef010e0fac0588071019900561b28001002a1104387871d0e3e0e1c134401584a607240af80ff0412000400a80e10ec612cc0764025801600040028027005602e411a822f028e010c0e4825305520ad40af814d004a0a8c0f7884700d21d2c231875b0a7619a433588a701420fe40318409094a081a050c4b5022501a650f8090804b0014005814d04a6009c01581c902be010c11a8147045e000405c8069108e009429d82690cd219ac3a5875b0eb218a4429820904ea026c1a988e901b60472034c001017212d403480250a7619d444380a701421d32053c857016a1e3a052c26901431d2c0ee875a805701140154057804e211c012853b0cea221c42b80298e1e00a43b1402b8476002c0028043004e000404881c904a6057c015877f143e1d2a021c00b06ca0012015c0010056010c095812080870d2450f811480571e5c1a48712802b16943ac400b808a009c002800b002a1e0402b802b0142010c09982bb03f202e43c081270ec902860158057004e0014005801503da022c12782bb0eca04cc01a86ea813b04d420584090652011a015c027000a002c00a80570056070c034816b04d61e043b28049012a03f43754095875a186c09c40498f02201c5028123012a21fc3fd402b838601a409a817102d61e043b28a0900560e0401780c10091015e00a8781004e0014005823500871d9415886ea806b24dc187402b8f32232c3754015808a00d40058005004e15b405c81f90086027410a821d0576015c0b2810f025a018c1ee81a103f2146403180c10d5a04141fc804300d20674136815f0fce1f444df8641002a00ac0ee409d804e0014005856d017200d405084b7012202740fd40a1800a009c021809d029a001401380690a7619d4443808b014a028403140a5800a024401380690a7619d4443823501160fe4187875b05c6061a050c027061e06643ad409d846a01d60a686ac808707e40488043049e08740a686ad00e9010e0488235049e010c23180c30db1010e021824e80eb12dc0fd4035806a00140e181350016) (ReplayFast.packedGroup 6 0xfe40608777092e0e440078668804b1dfc0b280250eee06943ba82eb0192101a012c3ad034e0702011c02f00c61464082818106960ccc320804b00b90086002815d005a138c031810501820604010802300362012011c1e506960ccc02e801b00961f9a00fc005001204cc2208077005e074438e82eb011e01cc4d78163031500260998029046a02e40048942802b15b400a401980361d6a00ac0050e961d8c00a870f02ba073c00d875b01820eb400c80628037001423b849705c60e4433484f110ca193c10d821f0e1209ac292824700c500560998175005207e4004806c800f000c0038075000a11dc287400983f2070c1a5806f0a3600240f44007800a000c23186d108ee01143a583170cd205343ad82e30136006c0c389f304d602b2001c00b0006001c2b28567006a005441182530f2e08142538391073a201400f87f8802b001400080150a6e201c24b83910cd2129c314864f0a4e14a40cd855303a9005600281750205003642d8496800f000c2b28567000a002c09183a908f2143c01a40038016000c00a8567000a008c220800102321594394847707220034003849910b9008e1b28024802b159c00a401f83ae014a001c56700161104000801500060162003c00100520132001c4410002007c2b28005026607e411a82bb00520034018803700d20eb40008003000e101c03889c306ee176200ac00b0882000400a801f000a002c00080290046159437585330f01008e01c80050046015404f4025804a007e2b28728802b002c2b380790881002e2b98569008a0014005876308821dfc1d181de8017016c00a804f00160014129857907f60f32005c00500b6015c1e2856904a6005402783fb016607241b287510d321d2c3a6870f0746082400587590a7619a4335815710a6162c4758060802b15a4022800500b615a401e8253074600542bc801f07f6217200fc005004e094c02b802903f2145c0b1801f0da61da452584770b521dd200fc005003e02240e886de803f14cc002401580b600f4368801f002a1c3c0058758803f016c02b83c50ad2009c0e4802903f201bc18f801f008205343ad40618afe16b4002886512ca00140ae88650c52193c224838b05c6067a02dc569008a00141d184a108ee14ec33a88870ade28d201dc05f064600ea027c235009d003e00286290c9e09e4292819a8017003c3b181c900ae0f64161800a80b31594403404f800a02e4014802700ae07e428e831f00b1010e00284750eea080c16a871c80831d641c7874a807b001422086e90ec611e45094015800a1d2c36881070e1d001610980050121004601e840e800b010c00880050002020c00084250ace1d8c42a88350cd60d642204011812200440028041000a00442b58015008601842b287fb0f021ebc1ce802510aa177c2f388350ace18a42dd866b017214ec026807f0245013611a81f900d2034200ac091002a00141f8804180ce15943c088a90e5100560488015008608f4020856501ea08d4096806103f2000c15d83010592028c0c9810b080e021406388d30cc5010611e8175000a010c1f885790aca1fec09187810f320e7413b854310aa010438b85df0bce20d4403809910ca0fd4342886b0cd6016c120830b025211742e785f10ab1010e2b48090800b084c04880050085004e0478052800b024400281bd0026024c2b481ef05d60a8c099805307d6001c0268229144e0b24227804f032203640a8842b0af208442ef856710ca1dfc02d87968127094c002c0050121023e08283d3080d01ee2b385ee800b084c0024013842602440098569028e000403d80838ace1dfa03dc001011e0ea42b382b6805300a405c4005800a00562b2840080270044002842902220202002c011010615943c082030ad204cc00a80870cc6011c09f87290ace208c0098005093e0ee425383d30722001c40340158ad2005403d408f891a121c2204083802215943c082030dd6083c2ef85e707521ee431485bb00ff05fc04d8a05076e155c18c407b8ace208a002c0e90009014e029800480e3023c002406f85320012034c0dd000900e601c8004804300840024061858a0012009c0130009017e4fb800480af230c002400f801e26d202ac4bf000901362628004809311440024047828a001201ec4d7000900ee22b8004805f133c0024029892a0012013c4cb000900460088764804b05240024015800a004c26781f30126145a008c5650121003e21f8005800a15a40028011001e019c012802e802300a40088123004e00f405d803480230054008403582421d9200ac8cd004d004601780050022159451280350cca00544b14035801a226a017c0050ad615942b381b0801f00a400780050ad600f40d8400f800a1594008803d005e07cc007813305d600d40ba80470462013405b803b01f1011e01e8011005e000401a8a25004e120c00281750f0228240df8194805f0d94411400f805200bc0028565006a048c1d48027090614ec33a88870022003a021c56b010100f62b38004806b00142b380050aca11040008011000a15ac0d88729150a0004375800100221d94013824f006a022a017c765004b0d94008c0050ace0014012807b005200440138025127e048a008c029004a00142b581b10022009c0a780b9001a07e411a80010f0203ac10e826b0506025402440118052))) (q (ReplayFast.packedGroup 4 0xc022800b000e000c0078009001a0044009814d0029004e0058003000e04cc007800d0f02094c009803e802b0014099801506ca004c0e88042802b00140e58729100e138c0ae801a802300143a5870f02ba00b4271814d003100360058003000e003c0088005002a070c0b5857904d6002423a801d029a00343bb401d846a025443c8032802b001411a80090a0204cc37b82bb00a2079c0c0806306a207140b782eb0612062402f40118016000c003800f00121d9451280150021004e1758012802b00140e4823500d6070c155814d006200ac024854e8023001400882350a0204cc37b82bb021a01440f3818100c60d44204816f05d6062401d40098012005400b878100021dfa00bc00502ba00b4271801b029a201c0008804802b11040008728801f002c00380030ada0054007814d0eee1274002400f802a0024007800501660fec00b814d0039005e002820310aa25ec0ae802d03be177c0db81d913ce219400b899301f604f427b848f05fe08fc2d7837300fa29dc1ae401d855e1c7a007c00500120fec099801d0116003c0b981c303c6007c3bf8097069600940aa401f800a003c0b981e302d609ac2a4801f132622c40c2401f800a0024220806503a20bac38e400f800a022c00483fb0266007400f80210efe07cc01184e3004a) (q (ReplayFast.packedGroup 3 0xc0044001800a001c001800d0bde00042bb800e801b00340098003001a091400280070ae207443c0400d800617bc008800d0089004e2b580448023000c0038005001f1d3c0e8876a801b000c0d94007800e000c0674007800e15d40018005000e003c2f78001002200342b882170f0220d429b8012801b003c00680070ae215ac00b4011800e003c2b88034801b000c003800f0196001c3b7800d010e00440238662802719ac24b8806802315c4003400f8aee001a006c00b0ae200340fb800a801b15dc005c007000a000c00580cf0e9e23e433a888710aa12a2005c00300f6000c0dc40098ad60232003c0810007) (ReplayFast.packedGroup 0 0x10aea002a000c001008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479496 : (runProg 6 (evenMask 217) (s2479496,get4 s2479496 0) p2479496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h28 h36 h58 h60 h64 h74 h82 h94 h100 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479496 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4141,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1231,Z2404,Z3616⟩,⟨(R u74 (R u65 Z418 65) 74),Z1580,(R u60 (R u36 Z2661 36) 60),Z3877⟩,⟨(R u71 Z736 71),(R u37 (R Z1888 u5 5) 37),Z2859,Z3973⟩,⟨(R u82 Z999 82),Z2223,Z3321,Z4048⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4161,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1364 u28 28) u59 59),Z2470,Z3708⟩,⟨Z515,Z1606,(R u37 Z2714 37),Z3908⟩,⟨Z790,(R u101 Z1934 101),(R u57 Z2924 57),Z3992⟩,⟨Z1076,(R u60 Z2239 60),Z3384,Z4069⟩⟩,⟨⟨Z267,(R Z1469 u30 30),Z2544,Z3769⟩,⟨(R u74 Z576 74),(R u37 (R u1 Z1672 1) 37),Z2781,Z3931⟩,⟨(R u82 (R u65 Z843 65) 82),(R u36 Z2022 36),(R u57 Z3112 57),Z4011⟩,⟨(R u71 Z1158 71),(R u101 Z2311 101),Z3456,Z4091⟩⟩,⟨⟨(R u7 Z335 7),(R u94 (R Z1547 u90 90) 94),(R Z2615 u59 59),Z3825⟩,⟨Z652,Z1765,Z2804,Z3952⟩,⟨Z932,(R Z2138 u58 58),Z3257,(R Z4029 u90 90)⟩,⟨Z1206,Z2368,Z3564,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1248 57),Z2412,Z3654⟩,⟨(R u74 Z473 74),Z1584,(R u60 Z2665 60),Z3890⟩,⟨(R u71 Z748 71),(R u101 Z1892 101),Z2886,Z3978⟩,⟨(R u82 Z1009 82),Z2227,Z3328,Z4054⟩⟩,⟨⟨Z155,(R u123 Z1385 123),Z2479,Z3716⟩,⟨Z525,(R u94 Z1633 94),(R u101 Z2742 101),Z3918⟩,⟨Z797,(R u101 Z1940 101),(R u57 Z2928 57),Z3997⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u60 (R u36 Z2243 36) 60),Z3390,Z4073⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1475 94),(R (R Z2565 u18 18) u58 58),Z3780⟩,⟨Z590,(R u101 (R u65 Z1698 65) 101),Z2788,Z3938⟩,⟨(R u82 Z903 82),Z2053,Z3158,Z4016⟩,⟨(R u71 Z1171 71),Z2339,Z3483,Z4096⟩⟩,⟨⟨(R u7 Z344 7),(R u94 (R Z1552 u90 90) 94),(R Z2643 u113 113),Z3858⟩,⟨(R (R Z678 u10 10) u30 30),(R u36 Z1820 36),Z2833,Z3956⟩,⟨Z945,(R u74 Z2156 74),(R u64 (R u60 Z3270 60) 64),Z4034⟩,⟨Z1215,Z2372,Z3570,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z4151,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2430,Z3663⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1589,Z2677,Z3898⟩,⟨Z759,(R u101 Z1899 101),Z2895,Z3982⟩,⟨Z1025,(R u60 (R u36 Z2231 36) 60),Z3335,Z4058⟩⟩,⟨⟨(R u36 Z159 36),Z1426,(R Z2486 u128 128),Z3724⟩,⟨Z545,Z1640,Z2762,Z3922⟩,⟨Z802,(R u37 (R u7 Z1971 7) 37),(R u123 (R u121 Z3038 121) 123),Z4001⟩,⟨(R u94 Z1122 94),(R (R Z2270 u100 100) u124 124),Z3427,Z4078⟩⟩,⟨⟨(R u71 Z322 71),(R u94 Z1529 94),(R u82 Z2580 82),Z3786⟩,⟨Z602,(R u36 Z1726 36),Z2793,(R Z3942 u90 90)⟩,⟨Z917,(R Z2060 u100 100),Z3211,(R Z4020 u90 90)⟩,⟨Z1177,Z2348,Z3509,Z4102⟩⟩,⟨⟨(R u71 Z367 71),Z1559,(R u36 Z2650 36),Z3862⟩,⟨(R u94 (R u74 Z695 74) 94),(R u36 Z1828 36),Z2839,Z3961⟩,⟨Z966,Z2170,(R u64 (R u60 Z3277 60) 64),Z4039⟩,⟨Z1222,Z2378,Z3578,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4156,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1341,Z2462,Z3674⟩,⟨Z499,Z1597,(R (R Z2697 u100 100) u124 124),(R Z3903 u90 90)⟩,⟨Z773,(R u37 Z1910 37),(R Z2909 u128 128),Z3988⟩,⟨Z1053,(R u60 Z2235 60),Z3339,Z4063⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z1443 u90 90) u124 124),(R u57 Z2499 57),Z3754⟩,⟨(R Z571 u28 28),Z1649,Z2772,Z3926⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),(R u64 (R u60 Z3069 60) 64),Z4007⟩,⟨(R u7 Z1141 7),(R u37 Z2291 37),Z3433,Z4087⟩⟩,⟨⟨(R u71 Z331 71),(R u94 Z1540 94),Z2594,Z3820⟩,⟨Z632,Z1732,Z2797,Z3947⟩,⟨Z922,(R u57 Z2076 57),(R Z3237 u59 59),(R Z4025 u90 90)⟩,⟨Z1194,Z2361,Z3531,Z4117⟩⟩,⟨⟨Z386,Z1571,(R u60 Z2656 60),Z3868⟩,⟨(R u7 Z719 7),(R u36 Z1843 36),Z2855,Z3967⟩,⟨(R (R Z992 u18 18) u28 28),(R Z2193 u59 59),(R u64 Z3284 64),Z4043⟩,⟨Z1226,Z2382,Z3609,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1239 57),Z2406,Z3619⟩,⟨(R u65 Z424 65),Z1581,(R u60 Z2662 60),Z3879⟩,⟨(R u71 Z739 71),(R u101 Z1889 101),Z2862,Z3974⟩,⟨(R u82 Z1000 82),Z2224,Z3322,Z4049⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4163,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1365 u28 28) u59 59),Z2472,Z3712⟩,⟨Z519,(R u64 Z1615 64),(R u37 Z2719 37),Z3910⟩,⟨Z791,(R u101 Z1936 101),(R u57 Z2925 57),Z3993⟩,⟨(R (R Z1102 u18 18) u30 30),(R u60 (R u36 Z2240 36) 60),Z3385,Z4070⟩⟩,⟨⟨(R Z270 u5 5),(R Z1470 u30 30),Z2553,Z3775⟩,⟨Z577,(R u37 (R u1 Z1677 1) 37),Z2783,Z3932⟩,⟨(R u82 Z891 82),(R u36 Z2029 36),(R u57 Z3118 57),Z4012⟩,⟨(R u71 Z1163 71),(R (R Z2325 u105 105) u125 125),Z3458,Z4092⟩⟩,⟨⟨(R u7 Z339 7),(R u94 (R Z1548 u90 90) 94),(R Z2616 u59 59),Z3830⟩,⟨(R (R Z675 u10 10) u30 30),(R u36 Z1773 36),Z2806,Z3953⟩,⟨Z935,(R (R Z2140 u10 10) u58 58),(R (R Z3261 u125 125) u128 128),(R Z4030 u90 90)⟩,⟨Z1210,Z2369,Z3566,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4147,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1253 57),Z2414,Z3656⟩,⟨(R u74 Z479 74),Z1585,(R u36 Z2666 36),Z3892⟩,⟨(R u71 Z751 71),(R u101 Z1895 101),Z2888,Z3979⟩,⟨Z1021,(R u36 Z2228 36),Z3330,Z4055⟩⟩,⟨⟨(R u36 Z156 36),(R u123 Z1386 123),(R Z2482 u128 128),Z3718⟩,⟨Z526,(R u94 Z1634 94),(R (R Z2748 u113 113) u125 125),Z3919⟩,⟨Z799,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3998⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2250,Z3394,Z4074⟩⟩,⟨⟨(R u71 Z319 71),(R u94 Z1476 94),(R (R Z2566 u18 18) u58 58),Z3782⟩,⟨Z592,Z1712,Z2790,Z3939⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2057,(R (R Z3183 u30 30) u58 58),(R Z4017 u90 90)⟩,⟨(R u71 Z1172 71),Z2342,Z3486,Z4099⟩⟩,⟨⟨Z360,Z1553,Z2647,Z3859⟩,⟨(R u94 Z681 94),(R u36 Z1821 36),Z2834,Z3958⟩,⟨Z948,(R u74 Z2158 74),(R u64 (R u60 Z3271 60) 64),Z4035⟩,⟨Z1217,Z2374,Z3572,Z4129⟩⟩⟩,⟨⟨⟨⟨Z88,Z4152,Z88,Z88⟩,(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),Z2434,Z3665⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z1592,Z2680,Z3900⟩,⟨Z769,(R u101 Z1901 101),Z2897,Z3983⟩,⟨Z1028,(R u36 Z2232 36),Z3336,Z4059⟩⟩,⟨⟨(R u36 Z160 36),Z1428,(R Z2487 u128 128),Z3733⟩,⟨Z546,(R u94 Z1643 94),Z2764,Z3923⟩,⟨Z803,(R u37 (R u7 Z1973 7) 37),(R u123 (R u121 Z3039 121) 123),Z4002⟩,⟨Z1129,(R (R Z2273 u100 100) u124 124),Z3428,Z4082⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1530 94),(R u82 Z2583 82),Z3789⟩,⟨Z605,(R u36 Z1727 36),Z2794,Z3943⟩,⟨Z918,(R u57 Z2067 57),(R u64 Z3219 64),(R Z4021 u90 90)⟩,⟨Z1182,Z2356,Z3512,Z4114⟩⟩,⟨⟨(R u71 Z368 71),Z1564,Z2651,Z3863⟩,⟨(R u94 (R u74 Z697 74) 94),(R u36 Z1834 36),Z2841,(R Z3962 u90 90)⟩,⟨Z969,Z2174,(R u64 (R u60 Z3281 60) 64),Z4040⟩,⟨Z1223,Z2379,Z3579,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4157,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1355,Z2463,Z3689⟩,⟨Z503,Z1598,Z2700,(R Z3904 u90 90)⟩,⟨Z777,Z1931,(R Z2910 u128 128),Z3989⟩,⟨Z1056,Z2236,Z3341,Z4064⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R (R Z1444 u90 90) u124 124),(R u57 Z2503 57),Z3755⟩,⟨(R (R Z572 u10 10) u28 28),(R Z1657 u128 128),Z2773,Z3927⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1999 71) 101),(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),Z4008⟩,⟨(R u7 Z1146 7),(R u37 Z2294 37),Z3437,Z4088⟩⟩,⟨⟨(R u71 Z332 71),(R u94 Z1541 94),Z2597,Z3821⟩,⟨Z638,Z1755,Z2798,Z3949⟩,⟨Z924,(R u57 Z2080 57),(R u123 Z3254 123),(R Z4026 u90 90)⟩,⟨Z1195,Z2362,Z3534,Z4118⟩⟩,⟨⟨(R u1 Z398 1),Z1572,(R u36 Z2657 36),Z3874⟩,⟨(R u7 Z722 7),(R u36 Z1844 36),Z2856,Z3970⟩,⟨(R (R Z994 u18 18) u28 28),(R Z2194 u59 59),(R u64 Z3288 64),Z4044⟩,⟨Z1227,Z2383,Z3610,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1242 57),Z2409,Z3620⟩,⟨(R u74 Z467 74),Z1582,(R u36 Z2663 36),Z3880⟩,⟨(R u71 Z740 71),(R u101 Z1890 101),Z2863,Z3975⟩,⟨Z1005,(R u36 Z2225 36),Z3324,Z4050⟩⟩,⟨⟨⟨Z141,Z4164,Z141,Z141⟩,(R (R Z1366 u28 28) u59 59),Z2474,Z3713⟩,⟨Z522,(R u64 Z1616 64),(R u101 Z2729 101),Z3913⟩,⟨Z794,(R u101 Z1937 101),(R u57 Z2926 57),Z3994⟩,⟨(R u94 Z1104 94),(R u36 Z2241 36),Z3386,Z4071⟩⟩,⟨⟨Z289,(R Z1471 u30 30),(R Z2562 u58 58),Z3776⟩,⟨(R u74 Z585 74),(R u37 (R u1 Z1678 1) 37),Z2784,Z3936⟩,⟨(R u82 Z894 82),Z2035,(R u57 Z3123 57),Z4013⟩,⟨(R u71 Z1165 71),Z2329,Z3469,Z4094⟩⟩,⟨⟨(R u7 Z340 7),(R u94 (R Z1549 u90 90) 94),(R Z2618 u59 59),Z3833⟩,⟨(R Z676 u30 30),(R Z1813 u100 100),Z2829,Z3954⟩,⟨Z938,(R (R Z2141 u10 10) u58 58),(R u64 (R u60 Z3265 60) 64),(R Z4032 u90 90)⟩,⟨Z1212,Z2370,Z3568,Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4148,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),Z2415,Z3658⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1586,(R u60 (R u36 Z2667 36) 60),Z3895⟩,⟨Z754,(R u101 Z1896 101),Z2891,Z3980⟩,⟨Z1023,(R u60 Z2229 60),Z3331,Z4056⟩⟩,⟨⟨(R u36 Z157 36),(R Z1388 u89 89),(R Z2484 u128 128),Z3721⟩,⟨Z529,(R u94 Z1635 94),Z2753,Z3920⟩,⟨Z800,Z1958,(R u123 (R u121 Z3036 121) 123),(R Z3999 u90 90)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2256,Z3424,Z4075⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1499 u89 89) u125 125),(R (R Z2567 u18 18) u58 58),Z3783⟩,⟨Z597,(R u36 Z1723 36),Z2791,Z3940⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R Z2058 u100 100),(R u94 Z3204 94),(R Z4018 u90 90)⟩,⟨(R u71 Z1174 71),Z2345,Z3501,Z4100⟩⟩,⟨⟨(R u71 Z365 71),Z1554,Z2648,Z3860⟩,⟨(R u94 (R u74 Z684 74) 94),(R u36 Z1822 36),Z2836,Z3959⟩,⟨Z950,(R u74 Z2161 74),(R u64 (R u60 Z3275 60) 64),Z4036⟩,⟨Z1219,Z2375,Z3574,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4153,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),Z2435,Z3666⟩,⟨Z493,Z1594,Z2686,Z3901⟩,⟨Z770,(R u101 (R Z1904 u69 69) 101),(R Z2906 u128 128),Z3984⟩,⟨Z1032,(R u60 Z2233 60),Z3337,Z4060⟩⟩,⟨⟨(R u36 Z161 36),Z1437,(R u57 Z2490 57),Z3752⟩,⟨(R (R Z569 u10 10) u28 28),(R u94 Z1644 94),Z2766,Z3924⟩,⟨Z804,(R u37 (R u7 Z1974 7) 37),(R u123 (R u121 Z3040 121) 123),Z4004⟩,⟨(R u7 Z1137 7),Z2276,Z3430,Z4085⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1535 94),(R u82 Z2586 82),Z3792⟩,⟨Z609,(R u36 Z1728 36),Z2795,Z3944⟩,⟨Z919,(R u57 Z2070 57),(R u64 Z3220 64),(R Z4023 u90 90)⟩,⟨Z1183,Z2358,Z3515,Z4115⟩⟩,⟨⟨(R u71 Z369 71),Z1565,(R u60 Z2652 60),Z3864⟩,⟨Z705,(R u36 Z1839 36),Z2843,Z3963⟩,⟨Z970,Z2183,(R u64 (R u60 Z3282 60) 64),Z4041⟩,⟨Z1224,Z2380,Z3589,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1358,Z2465,Z3699⟩,⟨Z509,Z1600,(R u37 Z2703 37),Z3905⟩,⟨Z782,(R u101 Z1932 101),(R Z2911 u128 128),Z3990⟩,⟨(R Z1070 u69 69),(R u60 (R u36 Z2237 36) 60),Z3373,Z4066⟩⟩,⟨⟨Z261,Z1447,Z2511,Z3756⟩,⟨(R u74 Z573 74),Z1659,Z2774,Z3928⟩,⟨(R Z833 u18 18),(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57),Z4009⟩,⟨(R u7 Z1148 7),Z2299,Z3439,Z4089⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 Z1542 94),Z2601,Z3823⟩,⟨Z644,(R (R Z1760 u66 66) u100 100),Z2799,Z3950⟩,⟨Z926,Z2086,(R u123 Z3255 123),(R Z4027 u90 90)⟩,⟨Z1196,Z2366,Z3550,Z4119⟩⟩,⟨⟨(R u1 Z402 1),Z1577,(R u60 Z2658 60),Z3875⟩,⟨(R u7 Z723 7),(R u37 Z1875 37),Z2857,Z3971⟩,⟨(R (R Z996 u18 18) u28 28),(R Z2195 u59 59),Z3318,Z4045⟩,⟨Z1228,Z2389,Z3613,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1245 57),Z2411,Z3653⟩,⟨(R u74 Z470 74),Z1583,(R u60 (R u36 Z2664 36) 60),Z3881⟩,⟨(R u71 Z742 71),(R u101 Z1891 101),(R u64 Z2867 64),Z3976⟩,⟨(R u82 Z1008 82),(R u60 Z2226 60),Z3326,Z4052⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4167,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1384,Z2476,Z3715⟩,⟨Z523,(R (R Z1627 u28 28) u30 30),(R u101 Z2736 101),Z3914⟩,⟨Z796,(R u101 Z1939 101),(R u57 Z2927 57),Z3995⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u60 Z2242 60),Z3388,Z4072⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1472 u30 30),(R (R Z2563 u18 18) u58 58),Z3778⟩,⟨(R u74 Z587 74),(R u101 (R u65 Z1692 65) 101),Z2786,Z3937⟩,⟨(R u82 Z897 82),Z2051,(R u57 Z3124 57),Z4015⟩,⟨(R u71 Z1169 71),Z2336,Z3477,Z4095⟩⟩,⟨⟨(R u7 Z341 7),(R u94 (R Z1551 u90 90) 94),(R Z2619 u59 59),Z3854⟩,⟨(R (R Z677 u10 10) u30 30),(R Z1814 u100 100),Z2830,Z3955⟩,⟨Z940,(R (R Z2143 u10 10) u58 58),(R u64 (R u60 Z3269 60) 64),(R Z4033 u90 90)⟩,⟨Z1213,Z2371,Z3569,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4149,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2418,Z3661⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1588,Z2674,Z3896⟩,⟨Z758,(R u101 Z1898 101),Z2892,(R Z3981 u90 90)⟩,⟨Z1024,Z2230,Z3333,Z4057⟩⟩,⟨⟨Z158,Z1425,(R Z2485 u128 128),Z3722⟩,⟨Z540,Z1638,Z2758,Z3921⟩,⟨Z801,(R u37 (R u7 Z1962 7) 37),(R u123 (R u121 Z3037 121) 123),Z4000⟩,⟨(R u82 Z1121 82),Z2262,Z3425,Z4077⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1528 94),Z2579,Z3784⟩,⟨Z599,(R u36 Z1724 36),Z2792,Z3941⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R Z2059 u100 100),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4019 u90 90)⟩,⟨(R u71 Z1175 71),Z2347,Z3505,Z4101⟩⟩,⟨⟨(R u71 Z366 71),Z1558,(R u60 Z2649 60),Z3861⟩,⟨(R u94 Z688 94),(R u36 Z1827 36),Z2837,Z3960⟩,⟨Z952,(R (R Z2164 u105 105) u122 122),(R u64 (R u60 Z3276 60) 64),Z4037⟩,⟨Z1221,Z2377,Z3577,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4154,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),Z2439,Z3670⟩,⟨Z496,Z1595,(R (R Z2694 u100 100) u124 124),Z3902⟩,⟨Z771,Z1905,(R Z2907 u128 128),Z3986⟩,⟨(R Z1046 u5 5),(R u36 Z2234 36),Z3338,Z4061⟩⟩,⟨⟨Z184,(R (R Z1442 u90 90) u124 124),(R u57 Z2493 57),Z3753⟩,⟨(R (R Z570 u10 10) u28 28),(R u94 Z1646 94),Z2771,Z3925⟩,⟨Z805,(R u101 (R u71 Z1988 71) 101),(R u123 (R u121 Z3041 121) 123),Z4006⟩,⟨(R u7 Z1139 7),(R u37 Z2278 37),Z3432,Z4086⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1536 94),(R (R Z2588 u113 113) u122 122),Z3810⟩,⟨(R Z625 u5 5),Z1730,Z2796,Z3945⟩,⟨Z921,(R u57 Z2074 57),(R u64 Z3221 64),(R Z4024 u90 90)⟩,⟨Z1193,Z2359,Z3524,Z4116⟩⟩,⟨⟨(R u71 Z370 71),Z1566,(R u60 (R u36 Z2655 36) 60),Z3866⟩,⟨(R u7 Z716 7),(R u36 Z1842 36),Z2850,Z3965⟩,⟨Z989,(R Z2191 u59 59),(R u64 (R u60 Z3283 60) 64),Z4042⟩,⟨Z1225,Z2381,Z3593,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4160,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1363 u28 28) u59 59),Z2466,Z3707⟩,⟨Z512,Z1605,(R u37 Z2712 37),Z3906⟩,⟨Z788,(R u101 Z1933 101),(R u57 Z2923 57),Z3991⟩,⟨(R Z1072 u69 69),(R u36 Z2238 36),Z3382,Z4068⟩⟩,⟨⟨Z264,(R Z1468 u30 30),Z2541,Z3763⟩,⟨(R u74 Z574 74),(R u37 (R u1 Z1666 1) 37),Z2780,Z3930⟩,⟨(R u82 (R u65 Z840 65) 82),Z2011,(R u57 Z3111 57),Z4010⟩,⟨(R u7 Z1149 7),(R u101 Z2304 101),Z3443,Z4090⟩⟩,⟨⟨Z334,(R u94 Z1546 94),Z2604,Z3824⟩,⟨(R Z646 u69 69),(R (R Z1761 u66 66) u100 100),Z2802,Z3951⟩,⟨Z928,Z2117,(R u123 Z3256 123),(R Z4028 u90 90)⟩,⟨Z1200,Z2367,Z3563,Z4120⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1578,(R u36 Z2659 36),Z3876⟩,⟨(R u71 Z733 71),(R u37 Z1885 37),Z2858,Z3972⟩,⟨(R u82 Z997 82),(R Z2218 u105 105),Z3319,Z4046⟩,⟨Z1229,Z2401,Z3615,Z4140⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479496 ok2479496)
