import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2402541 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 100066027552796) (lf 286725) (lf 286725)) (lf 11611185315) (lf 9445602264933327044768) (lf 8523817079)) (node (node (lf 9961593105864873607174) (lf 12885549120) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130303739076749) (lf 6510223437) (lf 3416479)) (node (lf 100066162565254) (lf 34638307581975) (lf 69825498701855) (lf 3391803)) (node (lf 10805829783) (lf 35738356244511) (lf 991305) (lf 3187075))) (node (node (node (lf 10000343173) (lf 11543273516) (lf 10000343173) (lf 10000343173)) (lf 8412526040113556504708) (lf 1630279) (lf 8523833403)) (node (node (lf 5436219409) (lf 17046683715) (lf 5436219409) (lf 5436219409)) (lf 7449600047) (lf 12618104422856315822150) (lf 3457297)) (node (lf 119307280507017) (lf 106115288719541) (lf 12986944728738332016672) (lf 3244363)) (node (lf 53328528777241) (lf 96114251522628260181950494) (lf 68726792478765) (lf 10201653272))) (node (node (node (lf 40133852274697) (lf 12080300084) (lf 40133852274697) (lf 40133852274697)) (lf 101166882275492) (lf 745549) (lf 2089087)) (node (node (lf 1220629) (lf 17047347326) (lf 1220629) (lf 1220629)) (lf 3288702993) (lf 15101272265) (lf 3277083)) (node (lf 12483543195) (lf 105015911211163) (lf 6913024035) (lf 3342687)) (node (lf 88521223381137) (lf 140200551833759) (lf 1135037413930598604) (lf 13422878792))) (node (node (node (lf 42334217707533) (lf 138550679928886) (lf 42334217707533) (lf 42334217707533)) (lf 102816082649251) (lf 14832738501) (lf 141304359002305)) (node (node (lf 10537312389) (lf 138553901154406) (lf 10537312389) (lf 10537312389)) (lf 3959840803) (lf 15101305037) (lf 3391789)) (node (lf 8117414157133615939732) (lf 106115557138605) (lf 6912794663) (lf 3441009)) (node (lf 6644080675) (lf 141300197744829) (lf 909421) (lf 85772107743256)))) (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 811075) (lf 8523800679)) (node (node (lf 1433735) (lf 125357211287616) (lf 1433735) (lf 1433735)) (lf 8707709976289488486540) (lf 6510223377) (lf 3383707)) (node (lf 48930482233365) (lf 11437512780695877238806) (lf 140202833862815) (lf 3350935)) (node (lf 12819095707) (lf 69823350956087) (lf 7449960491) (lf 3416479))) (node (node (node (lf 13221798021) (lf 123156845821996) (lf 13221798021) (lf 13221798021)) (lf 12282290339) (lf 126457663250566) (lf 1711436586065690716)) (node (node (lf 11879456909) (lf 125357748158536) (lf 11879456909) (lf 11879456909)) (lf 12819226795) (lf 12618104422856248573974) (lf 3211543)) (node (lf 7969822190145161576596) (lf 12416639129) (lf 141302345490593) (lf 3244369)) (node (lf 35736342700049) (lf 140200686117051) (lf 8389501005) (lf 11543830572))) (node (node (node (lf 110510650499205) (lf 138550545711156) (lf 110510650499205) (lf 110510650499205)) (lf 101166882259080) (lf 12175328519692063703106) (lf 14093884496544902398014)) (node (node (lf 15944596496389) (lf 983126) (lf 15944596496389) (lf 15944596496389)) (lf 12953460911) (lf 6376104027) (lf 3522845)) (node (lf 15944730714125) (lf 103366643761306) (lf 6778806309) (lf 3473761)) (node (lf 123705863938193) (lf 9371806279240076607646) (lf 8523735147) (lf 15033171975))) (node (node (node (lf 86321394720901) (lf 109963645616186) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430763) (lf 14832738445) (lf 141304291885248)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 123709890863261) (lf 3375413)) (node (lf 1302559) (lf 139101174472877) (lf 130857387475110) (lf 3391859)) (node (lf 11476967587) (lf 141300197744817) (lf 7449747505) (lf 102264782405656)))) (node (node (node (node (lf 10872733828) (lf 126454307012636) (lf 10872733828) (lf 10872733828)) (lf 15369347237) (lf 125907840344261) (lf 7986667575)) (node (node (lf 1140957193) (lf 139650862661696) (lf 1140957193) (lf 1140957193)) (lf 3288719399) (lf 941365585509941392) (lf 3178765)) (node (lf 10330573011789929414664) (lf 105015777091735) (lf 53332690051161) (lf 3473729)) (node (lf 14966841503) (lf 34638576148511) (lf 16040943787) (lf 3539325))) (node (node (node (lf 319495) (lf 139649520484396) (lf 319495) (lf 319495)) (lf 15503646887) (lf 110514274869385) (lf 208915598770268)) (node (node (lf 11879587985) (lf 139651399532616) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 53332287348761) (lf 3326231)) (node (lf 1269787) (lf 12953526425) (lf 8302034753247350751392) (lf 3539287)) (node (lf 87045020344130017658339344) (lf 140200686117039) (lf 68726792233005) (lf 12214919222))) (node (node (node (lf 10268844169) (lf 12214362166) (lf 10268844169) (lf 10268844169)) (lf 58827831877675) (lf 6241787981) (lf 141304358887615)) (node (node (lf 10182728842672787832836) (lf 126458870415456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12953460881) (lf 68725987057755) (lf 3227941)) (node (lf 10478164982626875818004) (lf 106115557187741) (lf 15839568068) (lf 3309923)) (node (lf 123708011454617) (lf 175926223028272) (lf 69826438324327) (lf 15435874311))) (node (node (node (lf 95118293049477) (lf 123157785346106) (lf 95118293049477) (lf 95118293049477)) (lf 59926403964965) (lf 647239) (lf 3195139)) (node (lf 47832447000599) (lf 103916265447573) (lf 16980353181) (lf 3506485)) (node (lf 6375612447) (lf 139100905971869) (lf 8121016421) (lf 3252619)) (node (lf 29140078338083) (lf 141300197728433) (lf 1657385143260282928) (lf 10201251864)))) (node (node (node (node (lf 2483101701) (lf 98967589650476) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 15369609413) (lf 8389615707)) (node (node (lf 3288473609) (lf 15301640259) (lf 3288473609) (lf 3288473609)) (lf 4228243499) (lf 1810581) (lf 3244303)) (node (lf 84122774184073) (lf 104465954168982) (lf 53332555800609) (lf 3227973)) (node (lf 35736342749209) (lf 69823216672815) (lf 8389501035) (lf 3441023))) (node (node (node (lf 1368199) (lf 12080144436) (lf 1368199) (lf 1368199)) (lf 12416508069) (lf 972888033719779464) (lf 140754468831452)) (node (node (lf 1543675923) (lf 15436734566) (lf 1543675923) (lf 1543675923)) (lf 3288719405) (lf 66526963769417) (lf 3490073)) (node (lf 10404368998033204142098) (lf 11585104751532957909034) (lf 9445746396616225063072) (lf 3342685)) (node (lf 123705863954589) (lf 140200551866551) (lf 139104127590605) (lf 12886007872))) (node (node (node (lf 7379382255801213173892) (lf 123157516910646) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082665643) (lf 7315628109) (lf 140754603065534)) (node (node (lf 99516071190661) (lf 15301804132) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 53332555702301) (lf 3195179)) (node (lf 121506572230797) (lf 139100906021045) (lf 129757741613220) (lf 3457381)) (node (lf 8265006124671624741008) (lf 175926222913568) (lf 140203773485231) (lf 16912449543))) (node (node (node (lf 918828891648401540) (lf 138550948364346) (lf 918828891648401540) (lf 918828891648401540)) (lf 11068532859376786292748) (lf 1695943) (lf 3293443)) (node (lf 84023517438318590189256710) (lf 103366442524820) (lf 53332690034775) (lf 3424567)) (node (lf 4228112407) (lf 9298010295745849426076) (lf 8121016393) (lf 3449251)) (node (lf 55528894341157) (lf 7121298999747529801888) (lf 1007715) (lf 10201530392))))) (node (node (node (node (node (lf 548869) (lf 102265050841116) (lf 548869) (lf 548869)) (lf 12148056227) (lf 9445602263833815416992) (lf 8121147495)) (node (node (lf 1302673) (lf 13893107776) (lf 1302673) (lf 1302673)) (lf 6936768500368374268044) (lf 6510223433) (lf 3449251)) (node (lf 1253401) (lf 11437260579116744491030) (lf 105784551419033653416149022) (lf 3440955)) (node (lf 12819112095) (lf 69823350956091) (lf 1925227) (lf 3219847))) (node (node (node (lf 11074117765) (lf 109962706092076) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 56630687899719) (lf 8255266875)) (node (node (lf 82209907429036952849055752) (lf 13422420040) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819243183) (lf 12618104422856315822102) (lf 3490065)) (node (lf 88520954912905) (lf 12416639157) (lf 12986944727638820388896) (lf 3260747)) (node (lf 35736342732817) (lf 106115691405495) (lf 8389501029) (lf 10469212167))) (node (node (node (lf 9740205138888510980100) (lf 125356405981236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 96768164659336) (lf 745551) (lf 69827243663423)) (node (node (lf 15944596496403) (lf 15033172054) (lf 15944596496403) (lf 15944596496403)) (lf 4362477585) (lf 15101272217) (lf 3326235)) (node (lf 1286173) (lf 104466222637226) (lf 7181459491) (lf 3375457)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 1067481769849749676) (lf 1105999))) (node (node (node (lf 24740957888517) (lf 139650191573046) (lf 24740957888517) (lf 24740957888517)) (lf 129205167055019) (lf 15906480325) (lf 141304358772929)) (node (node (lf 12147990677) (lf 139653412798566) (lf 12147990677) (lf 12147990677)) (lf 1482805) (lf 16980386013) (lf 3440941)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 61029808136231) (lf 3457393)) (node (lf 2886000675) (lf 106115691389105) (lf 7449976881) (lf 94568200896536)))) (node (node (node (node (lf 1106053) (lf 10469629980) (lf 1106053) (lf 1106053)) (lf 125906229436579) (lf 1613893) (lf 8523800663)) (node (node (lf 1695903) (lf 126456722931776) (lf 1695903) (lf 1695903)) (lf 8707709976289488437388) (lf 101553310987325458780586000) (lf 3178761)) (node (lf 48929945329673) (lf 11437512784544503480342) (lf 123160269275294) (lf 3375425)) (node (lf 14966579355) (lf 69823350956079) (lf 109412288176133265261609002) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 125355869110316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503515811) (lf 1646665) (lf 208915598884972)) (node (node (lf 10805715081) (lf 126457259802696) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 1777753) (lf 3227927)) (node (lf 7969822186296669536392) (lf 12953526453) (lf 123709622460577) (lf 3359063)) (node (lf 53328528744465) (lf 106115691372719) (lf 8389500973) (lf 12080021511))) (node (node (node (lf 10268778629) (lf 139650057355316) (lf 10268778629) (lf 10268778629)) (lf 1400875) (lf 1925325) (lf 14093884496544365527102)) (node (node (lf 29139004497941) (lf 16912449622) (lf 29139004497941) (lf 29139004497941)) (lf 12953460909) (lf 6241869851) (lf 3178785)) (node (lf 51129237069845) (lf 104466155389082) (lf 59930162520101) (lf 3490145)) (node (lf 123708011454621) (lf 1581121) (lf 8523735143) (lf 15033491552))) (node (node (node (lf 95117487743109) (lf 12482895930) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422562) (lf 15906480269) (lf 141304291655872)) (node (lf 47830433718291) (lf 1387137825643986964) (lf 139103322218653) (lf 3391797)) (node (lf 2214846491) (lf 139101174472861) (lf 15503769766) (lf 3424627)) (node (lf 11476983971) (lf 141300197744801) (lf 892977) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 10469965852) (lf 1089541) (lf 1089541)) (lf 12148056197) (lf 15369576645) (lf 206716307161176)) (node (node (lf 2214731789) (lf 13422362691) (lf 2214731789) (lf 2214731789)) (lf 4228259887) (lf 1008921229322190992) (lf 3195149)) (node (lf 10330573015638421454856) (lf 105015642742935) (lf 53332690051105) (lf 3506497)) (node (lf 1318945) (lf 69823216705591) (lf 130857723322538) (lf 3359103))) (node (node (node (lf 581639) (lf 100067638165556) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 114912455598217) (lf 141304224653501)) (node (node (lf 14027071633) (lf 704591) (lf 14027071633) (lf 14027071633)) (lf 8781505959783715651750) (lf 66526426882121) (lf 3375385)) (node (lf 32437673631771) (lf 864792845495992472) (lf 9445746397716005191840) (lf 3195229)) (node (lf 87046200935750735069642768) (lf 140200686117023) (lf 139104127639781) (lf 12482723847))) (node (node (node (lf 110511187435657) (lf 109963377180726) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861283) (lf 7315529805) (lf 141304358756543)) (node (node (lf 86321931657349) (lf 15033368672) (lf 86321931657349) (lf 86321931657349)) (lf 3691421747) (lf 53332555816989) (lf 3211559)) (node (lf 10478164982626875817996) (lf 139101174472891) (lf 15839568036) (lf 3342691)) (node (lf 123708011454609) (lf 175926223028256) (lf 69826438291503) (lf 15436144742))) (node (node (node (lf 112710479093893) (lf 125356808634426) (lf 112710479093893) (lf 112710479093893)) (lf 26941055082509) (lf 778319) (lf 3227907)) (node (lf 47832446984211) (lf 103915996881045) (lf 139103053652125) (lf 3522869)) (node (lf 2080595991) (lf 139100905906333) (lf 6913040457) (lf 3375481)) (node (lf 55528357404707) (lf 141300197728417) (lf 1007735) (lf 123155503644696)))) (node (node (node (node (lf 2483134469) (lf 100067101294636) (lf 2483134469) (lf 2483134469)) (lf 125906229502117) (lf 13758931077) (lf 8389615675)) (node (node (lf 5435957257) (lf 15435874371) (lf 5435957257) (lf 5435957257)) (lf 7449468971) (lf 1613973) (lf 3260687)) (node (lf 101715094462613) (lf 101167352037526) (lf 53332287299617) (lf 3211591)) (node (lf 53330676293663) (lf 69823216672799) (lf 7315742765) (lf 3506559))) (node (node (node (lf 1630343) (lf 109963242962996) (lf 1630343) (lf 1630343)) (lf 12416589991) (lf 972891882211819656) (lf 140754468831420)) (node (node (lf 1812111379) (lf 983119) (lf 1812111379) (lf 1812111379)) (lf 4362477615) (lf 53332287234073) (lf 3522841)) (node (lf 10404369013426501148690) (lf 11585104751532957909018) (lf 6913040483) (lf 3277151)) (node (lf 106113677910169) (lf 140200551866543) (lf 139104127590573) (lf 548871))) (node (node (node (lf 1155085) (lf 125356540198966) (lf 1155085) (lf 1155085)) (lf 102815948431523) (lf 6241755149) (lf 140754602934462)) (node (node (lf 10268876933) (lf 138553766936676) (lf 10268876933) (lf 10268876933)) (lf 3959873587) (lf 68725987057693) (lf 3244331)) (node (lf 103914654638229) (lf 103916399599773) (lf 129757741613220) (lf 3359083)) (node (lf 1335331) (lf 106115691421881) (lf 140203773452463) (lf 16912539772))) (node (node (node (lf 647185) (lf 139650460008506) (lf 647185) (lf 647185)) (lf 11068532857727317475340) (lf 1827023) (lf 3318163)) (node (lf 84023517546408279781031942) (lf 101167217803412) (lf 69825498701915) (lf 3506487)) (node (lf 6375596055) (lf 1564735) (lf 991333) (lf 3473785)) (node (lf 55528357404677) (lf 9445602264933595545776) (lf 1007667) (lf 138548666662936))))) (node (node (node (node (node (lf 286739) (lf 105563585773596) (lf 286739) (lf 286739)) (lf 15369281699) (lf 565315) (lf 8121147479)) (node (node (lf 1433745) (lf 12885606464) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 53331750363153) (lf 3514795)) (node (lf 18143619768341) (lf 11437512784544503578662) (lf 105785658228184424664121374) (lf 3522875)) (node (lf 14966595743) (lf 35738356211759) (lf 7449976939) (lf 3375485))) (node (node (node (lf 13221601413) (lf 11543371820) (lf 13221601413) (lf 13221601413)) (lf 10847144907794593103878) (lf 98531217785703672605851654) (lf 8255135803)) (node (node (lf 9731940489) (lf 13422477384) (lf 9731940489) (lf 9731940489)) (lf 16040468655) (lf 12618104419557713690646) (lf 3178773)) (node (lf 6789122479188201341064) (lf 12953526455) (lf 123710025179297) (lf 3293515)) (node (lf 53328528777233) (lf 106115691405487) (lf 7315693645) (lf 10470088732))) (node (node (node (lf 84122371432581) (lf 126455917625396) (lf 84122371432581) (lf 84122371432581)) (lf 101166211170440) (lf 876623) (lf 14093884496544902529118)) (node (node (lf 29138736029715) (lf 15301640278) (lf 29138736029715) (lf 29138736029715)) (lf 11879702701) (lf 14564270233) (lf 3391773)) (node (lf 18143888236565) (lf 104466222637210) (lf 106993846205060452603936802) (lf 3408225)) (node (lf 123705863938201) (lf 9371810785588751483038) (lf 1135037413930401964) (lf 704519))) (node (node (node (lf 9887797112474236461060) (lf 105565599039546) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167022243) (lf 13758931085) (lf 141304224555201)) (node (node (lf 12147925125) (lf 16912449656) (lf 12147925125) (lf 12147925125)) (lf 169328347856932) (lf 15101304989) (lf 3457325)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 15973802182) (lf 3482023)) (node (lf 6644129827) (lf 106115691389089) (lf 909393) (lf 98966247473176)))) (node (node (node (node (lf 1335429) (lf 10469687324) (lf 1335429) (lf 1335429)) (lf 12148121765) (lf 11953832472922519257092) (lf 8523800631)) (node (node (lf 927837191354318982) (lf 12885884992) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 123709085556937) (lf 3227913)) (node (lf 10330320810210796666888) (lf 93696104730988573316399126) (lf 139652943691934) (lf 3408193)) (node (lf 12819095703) (lf 69823350956063) (lf 16040960235) (lf 3473789))) (node (node (node (lf 73735) (lf 126455380754476) (lf 73735) (lf 73735)) (lf 12282355879) (lf 5436416071) (lf 208915598884956)) (node (node (lf 11879456905) (lf 13422755912) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 53332287348809) (lf 3277079)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 141302345441441) (lf 3424599)) (node (lf 53330676293657) (lf 106115691372703) (lf 68726792429645) (lf 12080701492))) (node (node (node (lf 110511187370117) (lf 102266795671606) (lf 110511187370117) (lf 110511187370117)) (lf 32438747504683) (lf 15705161932) (lf 14093884494345342271550)) (node (node (lf 29138736029701) (lf 17046683734) (lf 29138736029701) (lf 29138736029701)) (lf 11879686289) (lf 6376087579) (lf 3178789)) (node (lf 51129237020685) (lf 106115557187765) (lf 7315693605) (lf 3514795)) (node (lf 106113677861009) (lf 35738356162593) (lf 7449927727) (lf 15301640199))) (node (node (node (lf 95118293082253) (lf 13893058618) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 8707854109071898083468) (lf 141304157438144)) (node (lf 30238650343447) (lf 169328347742228) (lf 16980353229) (lf 3424565)) (node (lf 2214846487) (lf 103915996946589) (lf 130857387475110) (lf 3506547)) (node (lf 93469629776035) (lf 106115557171361) (lf 7315529777) (lf 10201096216)))) (node (node (node (node (lf 872488965) (lf 138548935098396) (lf 872488965) (lf 872488965)) (lf 15369412773) (lf 13490495621) (lf 8523849851)) (node (node (lf 3288473613) (lf 704579) (lf 3288473613) (lf 3288473613)) (lf 7449485359) (lf 1777861) (lf 3162383)) (node (lf 10330573015638421438472) (lf 855785096552431766) (lf 53332690018337) (lf 3522881)) (node (lf 18144022470681) (lf 69823216705583) (lf 1941613) (lf 3383707))) (node (node (node (lf 1122439) (lf 102266661453876) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 7969930299079227113608) (lf 141304224522429)) (node (node (lf 14027202705) (lf 15301640271) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 48934106505241) (lf 3408153)) (node (lf 32437539397651) (lf 1531963) (lf 9445746397716005126304) (lf 3244381)) (node (lf 88521357631641) (lf 105015911309487) (lf 130307900350637) (lf 12483354682))) (node (node (node (lf 13490069641) (lf 12214460470) (lf 13490069641) (lf 13490069641)) (lf 10994736874783114616866) (lf 5436448781) (lf 140203773386943)) (node (node (lf 99516339658901) (lf 139653010145376) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 68725718605853) (lf 3227943)) (node (lf 10478164982626875768844) (lf 103916399665325) (lf 129757741613220) (lf 3391845)) (node (lf 7084274890716363292816) (lf 1441187619047604256) (lf 140203773485287) (lf 983047))) (node (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (lf 59926672416805) (lf 909391) (lf 3252619)) (node (lf 47832447049751) (lf 846777897163456660) (lf 1135030266232406172) (lf 3359031)) (node (lf 4228112411) (lf 7084401006900703232156) (lf 991335) (lf 3408249)) (node (lf 55528894275619) (lf 141300197695649) (lf 974947) (lf 125354526933016)))) (node (node (node (node (lf 4630618117) (lf 102266124582956) (lf 4630618117) (lf 4630618117)) (lf 125905692565637) (lf 15369543813) (lf 8523833451)) (node (node (lf 3288604689) (lf 983107) (lf 3288604689) (lf 3288604689)) (lf 4228243495) (lf 120960776175764) (lf 3293455)) (node (lf 88520954929289) (lf 855785096552431766) (lf 12986944728738600517712) (lf 3227975)) (node (lf 18143888220177) (lf 96111964126363120197550110) (lf 68726792478821) (lf 3539327))) (node (node (node (lf 1122313) (lf 12080242740) (lf 1122313) (lf 1122313)) (lf 12416508041) (lf 972891882211803272) (lf 140754468700348)) (node (node (lf 1812127763) (lf 1695864) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 66526963769369) (lf 3195163)) (node (lf 102815008792731) (lf 11585104751532957843482) (lf 7181475939) (lf 3293535)) (node (lf 123705863954585) (lf 140200551866527) (lf 130307497500845) (lf 1105987))) (node (node (node (lf 24740957921293) (lf 126456051843126) (lf 24740957921293) (lf 24740957921293)) (lf 129204227498147) (lf 14027432133) (lf 140203706269886)) (node (node (lf 12147957909) (lf 139653278580836) (lf 12147957909) (lf 12147957909)) (lf 3691405347) (lf 68725718491165) (lf 3309867)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 1892455) (lf 3285391)) (node (lf 2617548835) (lf 106115691421873) (lf 1076488969238724782) (lf 17046683655))) (node (node (node (lf 647199) (lf 12885450816) (lf 647199) (lf 647199)) (lf 11068532859376786243596) (lf 1958095) (lf 3326211)) (node (lf 100615985504407) (lf 103366241058964) (lf 69825498701911) (lf 3522871)) (node (lf 6375858207) (lf 35738356244535) (lf 827465) (lf 3506553)) (node (lf 55528894275589) (lf 9445602264933595545760) (lf 811059) (lf 139648178307096))))) (node (node (node (node (node (lf 548899) (lf 10469531676) (lf 548899) (lf 548899)) (lf 99517413499043) (lf 581699) (lf 8121147447)) (node (node (lf 1302663) (lf 123158187999296) (lf 1302663) (lf 1302663)) (lf 8707655931444491223180) (lf 5436416017) (lf 3547567)) (node (lf 48930482233367) (lf 11437512784544503578646) (lf 105785658223678075989245982) (lf 3277119)) (node (lf 10671579287) (lf 35738356211743) (lf 7315742763) (lf 3391869))) (node (node (node (lf 11074183301) (lf 11543429164) (lf 11074183301) (lf 11074183301)) (lf 11745419427) (lf 113263121064070) (lf 2072701)) (node (node (lf 10805715085) (lf 123158724870216) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 103367511432038939215052822) (lf 3227925)) (node (lf 7969714099905612644488) (lf 106115288719513) (lf 123710025113761) (lf 3342667)) (node (lf 53330676293661) (lf 106115691405471) (lf 7315693613) (lf 11543085063))) (node (node (node (lf 9731907717) (lf 12080578612) (lf 9731907717) (lf 9731907717)) (lf 101166882275464) (lf 876611) (lf 14093884496544902529086)) (node (node (lf 29139004465171) (lf 15435874390) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 123709622395033) (lf 3490077)) (node (lf 51129505521691) (lf 855787295844155546) (lf 1876069) (lf 3440993)) (node (lf 106113677893777) (lf 9371810785588483047582) (lf 1957999) (lf 1106006))) (node (node (node (lf 9887797121270329483268) (lf 12482797626) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053937981860438178) (lf 15906611405) (lf 141304291885280)) (node (node (lf 810733705035423876) (lf 17046683768) (lf 810733705035423876) (lf 810733705035423876)) (lf 169328347856916) (lf 139103322218701) (lf 3522861)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 15973802150) (lf 3359091)) (node (lf 11208532131) (lf 141300197744825) (lf 909361) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 11611185285) (lf 13758963909) (lf 7986798679)) (node (node (lf 1187857) (lf 138551351017536) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 123709085524113) (lf 3326217)) (node (lf 10330573015638421454868) (lf 105015777091751) (lf 1843297) (lf 3440961)) (node (lf 14966579351) (lf 34638576148527) (lf 15906726059) (lf 3506557))) (node (node (node (lf 188423) (lf 11543707692) (lf 188423) (lf 188423)) (lf 15503581351) (lf 114912455614661) (lf 1711436586065690716)) (node (node (lf 14026940553) (lf 138551887888456) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 66526963769431) (lf 3293463)) (node (lf 7969822190145161560200) (lf 12416622745) (lf 9445746397716005191888) (lf 3490135)) (node (lf 53330676293649) (lf 140200686117047) (lf 68726792429613) (lf 12214255623))) (node (node (node (lf 13490004101) (lf 105565330604086) (lf 13490004101) (lf 13490004101)) (lf 32438613270563) (lf 1679437) (lf 141304358887647)) (node (node (lf 29139004465157) (lf 125359358771296) (lf 29139004465157) (lf 29139004465157)) (lf 106114751766673) (lf 1810525) (lf 3195173)) (node (lf 10477894764999764770828) (lf 106115557187757) (lf 13134568224772871192612) (lf 3539297)) (node (lf 123705863905425) (lf 1441187619047604256) (lf 8523735087) (lf 15301927012))) (node (node (node (lf 112711552868493) (lf 12482953274) (lf 112711552868493) (lf 112711552868493)) (lf 59926672416811) (lf 663631) (lf 3162371)) (node (lf 47830836387863) (lf 103916265447589) (lf 14832738461) (lf 3473717)) (node (lf 4228128799) (lf 139100905971885) (lf 843877) (lf 3539315)) (node (lf 1351717) (lf 106115557105825) (lf 663601) (lf 109961363914776)))) (node (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (lf 15369281669) (lf 125907571875973) (lf 8389615723)) (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 3154468903) (lf 1810629) (lf 3211535)) (node (lf 88520954929301) (lf 104465954168998) (lf 53332689952801) (lf 3547567)) (node (lf 35736342749213) (lf 69823216705567) (lf 7315742821) (lf 3408255))) (node (node (node (lf 1237127) (lf 105565196386356) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 936859236700815496) (lf 139104127525053)) (node (node (lf 7674638256168252833928) (lf 15435874383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 66526426882073) (lf 3424537)) (node (lf 50031738724379) (lf 11584834533905444192282) (lf 9445746397715736690848) (lf 3277149)) (node (lf 106113677910173) (lf 105015911309471) (lf 139104127639725) (lf 12885426183))) (node (node (node (lf 13490135177) (lf 12214517814) (lf 13490135177) (lf 13490135177)) (lf 10994736881380318601250) (lf 6241755205) (lf 140754603065566)) (node (node (lf 10537345173) (lf 126459138850916) (lf 10537345173) (lf 10537345173)) (lf 3557187619) (lf 68725987057741) (lf 3309863)) (node (lf 88521223397517) (lf 103916399665309) (lf 15369535652) (lf 3424613)) (node (lf 8265006124671624773776) (lf 1441187619047604256) (lf 131407411994799) (lf 1106040))) (node (node (node (lf 918820095555379332) (lf 12483231802) (lf 918820095555379332) (lf 918820095555379332)) (lf 11068532859376786292772) (lf 1712335) (lf 3285391)) (node (lf 84022336846697872777953286) (lf 103366442524836) (lf 1826911) (lf 3408183)) (node (lf 6375596059) (lf 9298023808194401697964) (lf 843849) (lf 3424633)) (node (lf 29140078338053) (lf 141300197630113) (lf 974899) (lf 126454038577176)))) (node (node (node (node (lf 2483200005) (lf 105564659515436) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 1026932878649892996) (lf 8523833435)) (node (node (lf 5436088337) (lf 16912449603) (lf 5436088337) (lf 5436088337)) (lf 7449468967) (lf 52232775720983) (lf 3326223)) (node (lf 119307817394327) (lf 104465886920854) (lf 12986944728738600517664) (lf 3195211)) (node (lf 35736342732825) (lf 96114251527134608856825886) (lf 59930565189677) (lf 10200743943))) (node (node (node (lf 40133852209157) (lf 13893009460) (lf 40133852209157) (lf 40133852209157)) (lf 828759099600830600) (lf 647245) (lf 139104060407996)) (node (node (lf 3422740499) (lf 17046683727) (lf 3422740499) (lf 3422740499)) (lf 4362477613) (lf 66526426767385) (lf 3244315)) (node (lf 10604478619) (lf 11585104749883086422042) (lf 6778806307) (lf 3318163)) (node (lf 123708011454623) (lf 140200551833775) (lf 139104127393965) (lf 13422362631))) (node (node (node (lf 42333143965709) (lf 12214796342) (lf 42333143965709) (lf 42333143965709)) (lf 129205167038635) (lf 15906513101) (lf 141304359002337)) (node (node (lf 99516339626117) (lf 15436021862) (lf 99516339626117) (lf 99516339626117)) (lf 3691405331) (lf 12839366271999406604316) (lf 3326251)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 7449927719) (lf 3408241)) (node (lf 2885984291) (lf 106115691421857) (lf 1144045712696787118) (lf 17046757502))) (node (node (node (lf 647215) (lf 109964048269376) (lf 647215) (lf 647215)) (lf 130304812884139) (lf 1712209) (lf 3350935)) (node (lf 86871620378758) (lf 1499191) (lf 53332690001951) (lf 3359035)) (node (lf 10805829787) (lf 35738356244527) (lf 8121000009) (lf 3539321)) (node (lf 10773348923200854310916) (lf 9445602264933595480224) (lf 1666398940256026674) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdf4475c2bf07a1 0x23be43b882f11db 0x235a478c57b10b5 0x2162479c57b0aea) (w 0x1fc247ac857095e 0x229a47bc4af097a 0x229247cc8c30966 0x23e647c84af0972)) (q (w 0x13e626984f90a3d 0x23ee24084d90a45 0x23f607a84ff0945 0x184407884b10949) (w 0x2406109801091ff 0x24020f4c1e90021 0x6e404649018406 0x1e2437549038392))) (q (q (w 0x1dd2483c775120b 0x242e3c389098f12 0x2436004867f0cf9 0x1bb2487c61b0c55) (w 0x138c31c49118d06 0x19cc3b887209227 0xdd248ac0090892 0x1c5248bc3af0772)) (q (w 0xb4c17347158d0e 0x246e16a82e49233 0x19ca3acc7650eb1 0x19d600486738cea) (w 0x20433887830d2d 0x1de4387491d8012 0xf4c490c777123f 0x24963ca86f49247)))) (q (q (q (w 0x24a618289278e16 0x1dca495c32b07f5 0x1e243c3492d924a 0xf4c498c70d125f) (w 0x24d616a82e69267 0xb9c49bc9110f15 0xf4a49cc2d50c5e 0x1da42ff493b835a)) (q (w 0x9bc1e847698d02 0x1c3c137c3390c56 0x1a0434186ff0f0e 0x74c046493d8d12) (w 0x7ac11b493f837e 0x250e0fc82e49283 0x1a7a4a2c4db0a3d 0xa2a34fc0810cfe))) (q (q (w 0xd5c17e494780da 0x252e07182fc9293 0x10c34a87810d15 0xf4089468b8102) (w 0x1a243b385fe929b 0x253e0e7808c8ecf 0xbea4a8c1ef0491 0x814008495381ba)) (q (w 0x255e3ca878492ab 0x256637587890d69 0x1bca4adc4b71149 0x64c1e9495d8d0e) (w 0x1dd449e877692bf 0x4249ec6130ee6 0x1c2a4b0c20b043e 0x16e422649638f2a))))) (q (q (q (q (w 0x1e643bc872c92cb 0x259e118856a8e5b 0x1e6437cc7790df1 0x25ae278863e92d3) (w 0x16cc4b2496d8b76 0x25be27e851e92cb 0x1a26344872b0945 0x125c2ac497189fa)) (q (w 0x25d63bc877692e7 0x1e4a4bbc0270021 0x10742ac49798f2a 0x1bf634386fc92f7) (w 0x191c4b1c9630f25 0x25fe10d82f692fb 0x1d124c0c70d07b1 0x147c4c1c7870f12))) (q (q (w 0x1d2e3a6874a930b 0x24a41e849878e26 0x24c41ec49298712 0x262e278863c9313) (w 0x3fa4c6c4950aad 0x263e18b831b031a 0x112434b87830e3d 0x1e5435949918102)) (q (w 0x192237ac10f0dea 0x62c09f49938726 0x25864b082fc932b 0xf423a1c9790e85) (w 0x1314095497d92fa 0x744096499781ba 0xd9431e4999898e 0x22240e888ce9337)))) (q (q (q (w 0x267e2098550933b 0x1d5a4d0c7b50021 0x1ee400847578ef2 0x20ec10a88a89347) (w 0x269e1978846934b 0x155a4d4c4130aad 0x26b620989ab8422 0x4236cc7830db1)) (q (w 0x241438647a98f52 0x26c61088242935f 0x8fa4d9c7ad0021 0x26d6165820d0656) (w 0x1b8a4dbc4c50259 0x1f5c00846e38ef2 0x1b8e37186ec9373 0x1c34370c7890dc1))) (q (q (w 0x1af63c186bc9377 0x156a4dec4af0c25 0x136c0aa49bf8826 0x148c34187469383) (w 0x26fe2ca89be8d07 0xbda33dc67b0d5d 0x79c11046af8406 0x155a110c249048e)) (q (w 0x1d524e1c41312aa 0xb2404647558f12 0x1b963b286e4938b 0x1a1c36449c78f1a) (w 0x11dc23c843a8d93 0x272e10285569393 0x2736164822d048d 0xc6a4e7c3ab0629)))))) (q (q (q (q (q (w 0x274e00889d18452 0xa8c4eac1830119 0x2766114831493af 0x2324e7c22d139d) (w 0xebc32c43a7874e 0xba616982e893b7 0x90a4eec229047d 0x277e10082c5044e)) (q (w 0x271e13e89c70c55 0x18aa4f0c61b0c59 0x26024f1c6150b5e 0x24841ec46818d02) (w 0x279648082fa9303 0x124a4f3c32f01ba 0x272421c843b0822 0x1a0634086ea8877))) (q (q (w 0xdbc17b46eb85da 0x27a611882449393 0x118623184610c71 0x14bc29c818503a9) (w 0x1b163c486c488c7 0xbf24f5c5bb0aa5 0x9124f6c36f040e 0xaa404649ef840a)) (q (w 0x27ce116808c93e3 0x27d612381e70491 0x27de1d883b30119 0x18f24fcc9790f09) (w 0x14e24fdc4f106d6 0x38c4f249fd891a 0x28061b8863c93ff 0x49a501c4130939)))) (q (q (q (w 0xc52502c4c501ae 0xd0a503c22d076a 0xee418c4a098776 0x28361af863c9417) (w 0x60c4f84a0f89e2 0x27c60bf83450692 0xe9a508c4fd0c91 0x19fc39343a5874a)) (q (w 0x49a1d3c6b10892 0x80411f467f838a 0x284e2bd88888d63 0x28561dd83bd0119) (w 0x181c4c0c9810c25 0x16dc2df844c942f 0x1a1634286c69433 0xbf2363c3b50685))) (q (q (w 0xdf419d4a1b842a 0x1c7c2244a1d85b6 0x287e1bd83188e3f 0x1542113c22703d9) (w 0x27aa510c4130b2a 0x96436349eb8422 0x4f41db83448d8f 0x2896363808d1447)) (q (w 0x1912513c5fb0c59 0x131c33f4a298ba2 0x18341c983068cff 0x28b616586b09457) (w 0x184c2bf860111b9 0x17dc2fd8648945f 0x28ce31083389463 0x192e32685f30c95))))) (q (q (q (q (w 0x177c15882ab0685 0x1de43c5464d8b1a 0x28de49b862a946b 0x18aa51cc2d505d6) (w 0x1e0c3384a3b8c2a 0x2c4152808c947b 0x28fe1d88658854b 0x13602684150871)) (q (w 0x1e4e3c987950dd1 0xf424abc9570dfd 0x3f40464a418712 0x270c10b85569487) (w 0x15ec40789c38826 0x18043094a458f4a 0x29142c08808948f 0x85c20e8556948b))) (q (q (w 0x19bc3c086a49493 0x18aa352c00901a2 0x1d743834a4b9216 0x2041d08a4d8d36) (w 0xb441988400949f 0xe8c1a24a51839a 0x1cae3ca872a94a7 0x18aa52ac90705c9)) (q (w 0x24a252bc1ad1312 0x17dc4be492985a6 0x17e4315497d8bf6 0xbc018830894b3) (w 0x297649883d094b7 0x297e30d837d0c56 0x297a530c90705cd 0x253a531c2bf0b56)))) (q (q (q (w 0x247c35b494f837a 0x299608783cf123f 0x1ae2533c4170aad 0x61c0a046b98e9a) (w 0xa9c0f5826a94d3 0x112433b872284d7 0xc5a391c7370cef 0x47411f47378452)) (q (w 0x29ae2358166823b 0xc5a530ca610c25 0xafc1ec4a6d86f6 0x29c60cf83d294df) (w 0x218a390c7210891 0x120c2914a738c0e 0x29de118831694eb 0xbe253cc18b0281))) (q (q (w 0x37417c4a7b81c6 0x1a5e34b808094fb 0x1ada343c6870d75 0x168c31546b78ef2) (w 0xb3c163808c8d77 0x3c4308830694ff 0x263e114898e9503 0xb92541c19f102d)) (q (w 0x249c5404a8585a6 0x2a1e1be82db079e 0x21ea341c6830eed 0xc5a3bbc3d306fa) (w 0x248c3094a89845a 0x1e1c48486129247 0x242615f89808f0f 0xc6c18c82ad13a9))))))) (q (q (q (q (q (q (w 0x1394260849c93ab 0x2a3630288cc9517 0xb6c1be8a811199 0x235425788cc951f) (w 0x2a4e25b88cc9523 0xdf45404a958ffa 0x2a661698308952f 0x2a6e08a895905cd)) (q (w 0x2a76089891f07b1 0xf4a54fc35505f9 0x2a8e5408aa1924e 0x2a9617389590219) (w 0xbd2393c7270891 0x136c3164aa78656 0xf4a555c61b1553 0x18444664aad8e2a))) (q (q (w 0x32c5524aaf90c6 0xc944e74ab185a6 0x1a363b8868c939f 0xc5a559c057048d) (w 0x2ad611885670ca2 0x2238cc7710e31 0x192255bc7810cde 0x289c5304ab98c2a)) (q (w 0x2af602a82469577 0xa0a55fc25b03d9 0x99a560c20104b6 0x28d43164ac38b22) (w 0xb9c2f986ed8dda 0x1ed63da808c946b 0x1804562c7870c59 0x242c55d4ac78c2a)))) (q (q (q (w 0x1bb41734abb8c26 0x2aec2fb8a349593 0x2aee3958772946b 0x232565c0c105cd) (w 0x2712566c3bf0782 0xeac04649c585a2 0x3a425143ab875a 0x2b462c088aa959f)) (q (w 0x18543764ad38aea 0xc5c07e89f28ddb 0x8442aa49f38632 0x24b649686128aab) (w 0x1e8256ac19307fd 0xdc01a87a50cfe 0xb4c37982e68cff 0xb4c56446f38e2e))) (q (q (w 0x13f44374ac98c2a 0x215a438c87110f6 0x29ca56bc6050c0e 0x1d7434d4a738c02) (w 0x1d7652680808d37 0x1e0c367439f873e 0x293630a862c8d9f 0x266601b80351331)) (q (w 0x2b6623d84770a6d 0xf2256dc5d50cb1 0x1b2a1e4c0850106 0x6c4365c6950f02) (w 0x171c2b641b18102 0x2b7e060812695bb 0x49a365c6cb0101 0x163432c4a6994d2))))) (q (q (q (q (w 0x2b8e12f834295c3 0x15c0974ae586b6 0x1ed643687b495cf 0x2ba601b80390629) (w 0x2bae01b8039063d 0x1dca1a0c3410505 0x19cc35f4aed92f2 0x7b2339c1390012)) (q (w 0x96c1a14aef84ba 0x19f4384875295e3 0x1b3233ec0090a8a 0x240ff866f0f02) (w 0x18043c386288cdf 0x2c44eb47538c2a 0x1bfe3ca86fe93af 0x1c5c3824af38dd2))) (q (q (w 0x1c043c487968e0b 0x2bde023823e95eb 0xc22338c6710011 0x1d741ce4af981e2) (w 0x2451e86a8873b 0x1a6e34d80808ebb 0x23251ec0f10945 0xaac5614afb891e)) (q (w 0x142e23d850a9587 0x177a286c47b0a19 0xe411b45df88fa 0x177623e85dc846f) (w 0x4024a0c2a71281 0xdc07f4101806e 0x124e23b849281ff 0x16223bc4770921)))) (q (q (q (w 0x11f41524059806a 0x12461dc865c854b 0x3ea07cc02f01f1 0x11bc24540fb805e) (w 0x109601984248917 0x1032021c02d0085 0x11cc282440d880a 0x140e23985028a0b)) (q (w 0x1512283c4730a0d 0xc411245458812 0x3de01780f6844b 0x28aa4e6c3251399) (w 0x13140264a2b85b6 0x1a2e016868a809b 0x1932045c08b13e1 0x184447e464d88fa))) (q (q (w 0x24a6306892891fb 0x224f8c32913e5 0x1a6404040098cf2 0x1a5634a80808cf3) (w 0x28a040c69d0101 0x1a8405146998d46 0x112639284488147 0x162a2a2c7510a89)) (q (w 0x1dac2ff458b8eb6 0x1a863b785fe8d3b 0x162a2ffc76d0bfd 0x1d943b1458b8f2a) (w 0x28e3b280a28d47 0x1a62392c74d0e5d 0x1e2438046998e9a 0x1a763bc869c8e03)))))) (q (q (q (q (q (w 0x1a52373c7170dcd 0x1e0c34946958f02 0x1c5e3c187328d27 0x1c7a338c7830ce1) (w 0x1dc438e471f8f06 0x1a9e3b886a68e3b 0x1b42355c7710d55 0x1dc436a46d18ee2)) (q (w 0x1cbe39f873c8dab 0x202004c73f0011 0x1cfc22440818e7e 0x1a3e384868e8893) (w 0x1b7a361c7090d85 0x101c21246df8e12 0x11e4213442588e2 0x10a623c8428884f))) (q (q (w 0x42384c0391281 0xec00847338f7a 0x1cfe3e180108e7b 0x423a6c7c10021) (w 0x1f3c00847518fbe 0x1d8e3d280108eb7 0x423b2c7d30021 0x1ec4008476b8f8e)) (q (w 0x1dbe3d080108edb 0x423b8c7db0021 0x21c04547798f96 0x22e30d8a38810f) (w 0x7fa3c0c35b1449 0x19d436687210b5a 0xb4c1824783956e 0x1e5616983068f13)))) (q (q (q (w 0x135426e86170e41 0xd1a3d2c6310c56 0xb3c1d2808d027a 0x2da163c34f058e) (w 0xee41a140b7808e 0xb5c16c86748f7b 0x1234270846c8f83 0xee41a547c3881e)) (q (w 0x12cc25f87f08f8f 0x1f7c4ad87ee8fbf 0x1ff425f88b08fbf 0x256e48286f69283) (w 0x27ce169879505ce 0x23dc46184b70fe5 0x216425e87e68fe7 0x1dbc25b876a944b))) (q (q (w 0xa42e0828a9473 0xcc41fc4afd883a 0x8a40f64aff8596 0x2b7a580c25b0402) (w 0x17542c94adf81d2 0x49c11e81289607 0x88c18480e9047b 0xaec2cc8990960b)) (q (w 0x2c260c38100960f 0xc12585c5d50ac9 0x247c08a4b0d8c1a 0x1bec39284a4961f) (w 0x2c4e126891c9623 0x952438c8711461 0x1624004c0090dba 0x2c5e2408990962b))))) (q (q (q (q (w 0x1c7633c871d0849 0x2c6630485cb0c8d 0x2c62508c60b1421 0x18841c183d112c6) (w 0x2c7639684a09637 0x215a58fc36b02cd 0x188458c4b219422 0x2c963108a109647)) (q (w 0x3fa593c72b0d65 0x2ca618b831b031a 0x284241fc83f0899 0x20fa595c6210706) (w 0x19e241fc5b90b66 0x1592596c38b071a 0xf4a597c4210b8e 0x1a0449a4b31935e))) (q (q (w 0x2cce4d783d08d03 0x2cc649a83831661 0xc7a441c8830899 0x5040af4b3581d2) (w 0x2ce61c18a70966f 0x9e259dc9af05c9 0x16cc31f4b3d8496 0x2d0630588c8967f)) (q (w 0x1922208c4110aa1 0x18243224b43872e 0xe0c5914b458b96 0x2d261c18648968f) (w 0x2b722d2c5a50e41 0x16ec31f4add8446 0x2d362e385669697 0x18841ca85cf0c8d)))) (q (q (q (w 0x18842808b42969f 0x2d4e204876696a3 0x2d5623a84730c89 0x2d5e0b781710c91) (w 0x2d0e310817b1685 0xf4a3aec75d01f5 0x1b4a5acc1990702 0x11cc2904b5b8ce2)) (q (w 0xc8417c4b5d88de 0xbc01681128643 0x2d4c16d8850805b 0x2d860d383d296bf) (w 0x148a5b1c2d50675 0x1f043904b65834a 0x2da6303883296cf 0xc1a5b5c3af062d))) (q (q (w 0x6641e94b6d8722 0x24864908a4696df 0x19e25b8c0710055 0x251c1d54b738352) (w 0x2dd639584a4928f 0x22d444c87cd1321 0x1e9c410899096ef 0x82c3d44b79904a)) (q (w 0x18a25bdc21f0436 0x5cc19d46298b52 0x1c8e39184de96fb 0x1d9a5bfc5c90c8d) (w 0x6a41ec4b8183c2 0x1f7445089909707 0xce40ba8138970b 0xe4c3234b87867e)))))))) (q (q (q (q (q (q (q (w 0x2e2e2c289909713 0x159a4a3c94707f1 0x1b6434b4b8d8466 0x1e8c4038990971f) (w 0x1c8429f8674900f 0xb6c0768b6c8a7f 0xf4c0b5833a9723 0x5ec28f4b938702)) (q (w 0x2bb43244b9582da 0x2e660368166972f 0x19e2525ca4b0c25 0x2a021c8c391071e) (w 0xe4c16d8b2512d2 0x200406f876c92d3 0x2c46588830881bf 0x161c09c86c30e4d))) (q (q (w 0xcec05e83390676 0x2e7649b89e09737 0x25e42508b2f0c89 0xb92597c60b0e56) (w 0x19125cfc62b126e 0x200a5d0c60b09fa 0xd9c201480386c6 0x26264c486309747)) (q (w 0x128a5d2c0dd153d 0x19c237dc6fb0e4a 0x247216fc2dd05be 0x7b25d3c0ef01d6) (w 0x8d45214ba984ca 0xc9c1d583170632 0x2eae2fd86469487 0x2bea5d6c0cb05cd)))) (q (q (q (w 0x2bee29985390a12 0x2ebe106835505ed 0x2ec61698389060d 0x99a5d9c38913e5) (w 0x2bc43b84bb583d6 0x2ed61538bb4976f 0x1bac1ec8019161d 0xabc32c4b0f819a)) (q (w 0x1a8c38842af855a 0x2eee0cd83d29773 0x1a743c54bbd870e 0xd0c1a8813e977f) (w 0x186c4304bc18696 0x6840874bc3909a 0x2f1e59384a4978b 0x43a5e4c323131d))) (q (q (w 0x2682593c4a3164e 0x1d9c37449a181ca 0x21d42bb88689797 0x145e28b84a6979b) (w 0x71c5e7c2d10805 0x2f4e0d683d897a3 0x1c2a5eac72b0941 0x1a26258893b0d12)) (q (w 0x128a5ebc299149d 0x2c5a5ecc0f10962 0x108c58e4b178912 0x2f7606a82f897b7) (w 0xf625efc61f1321 0xdcc31f4be1835e 0x165e2cb85a497c7 0x16961c582bb07ad))))) (q (q (q (q (w 0x2f7a5f2c2110aa5 0x2ee42f84bdf8c3a 0x1a440324bb987ae 0x8344e440658d2a) (w 0x261e4c3852097cf 0x148237ac6f50f29 0x29fc1fd4be98906 0x2fb6119831e97d7)) (q (w 0x2fbe51d83891265 0x3da5f8c6150d75 0xac41e24bf38172 0x2fde0d0894497eb) (w 0x2ae25fcc95d05c9 0x26143164bfb92f2 0x2ff60f789a8930b 0xb0c15d80ef149d))) (q (q (w 0x300630b862a97ff 0x300e15d8b071322 0x2642600c5991801 0xbb2602c38b071a) (w 0x26a424e81ef0182 0x2cc21a4c078826 0x302e3e087669813 0x71c0db83ab17d5)) (q (w 0x30360c0831897d7 0x19c43e080c505cd 0x1f02607c6970cf2 0x304617682e5019a) (w 0x2ef41c281af1321 0xfe2609c3d107b2 0x154a60ac37b0326 0x13443904c178b2a)))) (q (q (q (w 0x3066316862b08b2 0x306e26b85a90c61 0x2c6260ec6190c59 0x24bc3154c1f92f2) (w 0x308e26886309843 0x18aa612c0d70939 0xdb44a54c278bf6 0x1cc638a87309853)) (q (w 0x30ae26884d70e3d 0x2c1a616c423094d 0x30be1618b078b52 0x132422c85850e45) (w 0x28ec3168ab90c8e 0x1be4065892f0f32 0x3c454089f30dee 0x1e66169860d0c2a))) (q (q (w 0x18b43188619160d 0x185c2d0862a960f 0x134426b8c029863 0xf4c583c387160e) (w 0x1bdc492892f0e16 0x30d621184a09867 0x26e04d80970a41 0xff41fd8c0d0549)) (q (w 0x6dc0464c0d875e 0x7d433a4c37838e 0x30ee251886e9873 0x1f0433880c705cd) (w 0x21da61ec1f503fa 0xca418b4c3f8af6 0x1b5433c4c418462 0x2840be86789887)))))) (q (q (q (q (q (w 0x311614985230a3e 0x311e09781810255 0x312619480fd0259 0xf62625c099149d) (w 0x313e0d18c4d8586 0x25d417385f70c25 0x3146386870f120a 0x28fa4f4c32913d1)) (q (w 0x242c51d4a3f8bb6 0x1dfc4ae82ec98a7 0x315e25b886e98ab 0x7e42d78c2705c9) (w 0x316e26a8c1c98b3 0x28d262ec4bd0c25 0x317e26d80cb097a 0x23418ec0fd0639))) (q (q (w 0xcc416882c90756 0x14fe29e853e98c3 0x147a631c4830a39 0x18aa269c4d309f6) (w 0x7b227dc6170b3a 0x25922cec2a9055a 0xe245cb4965917a 0x15aa632c601148e)) (q (w 0x319e10b82050e7a 0x2612634c6151551 0x2b41224c6b89b6 0x143429840ad8482) (w 0x33401f811498db 0x31c6262849c98df 0x61c07f4c7381ae 0x21dc1c1888c830f)))) (q (q (q (w 0x247263ac35906ca 0xf3419c81df051e 0x17a42c54c77835e 0x15412445e9962e) (w 0xb6c1c9830c98f3 0x31f649789e298f7 0x27dc20081850cb5 0x11ec32b4185811a)) (q (w 0x1404324447b88fa 0x222c15f882c8a03 0x32061b1832098ff 0x320e44282bf104d) (w 0x1d5e3c587570a9d 0xbdc17c820301bd 0xbe206fc80106e2 0xe4c5924c8586ae))) (q (q (w 0x80c1098750990f 0x322e10a89a89913 0x922249c45f0925 0x191a646c04f042e) (w 0x1826304838b0ba6 0x58a647c5ab1475 0x105c21b4c9180da 0x83c1244437809e)) (q (w 0x32560c387c69927 0x136c29189830c61 0x12ee24184bb0342 0xc6a4c1c0e50021) (w 0xaa64bc0370072 0x3943b74c998836 0x80c10987709937 0x196c0c780fe8ee3))))) (q (q (q (q (w 0x2efe5df862a993b 0x19122ffc7250bfd 0x63418b4c9f8c2a 0x13f42504ca18636) (w 0x329624285209947 0x1e5a653c2510b15 0x8ac2b34c7d98fa 0x27e64fc8b229953)) (q (w 0x30da655c21305ed 0x32b61fd83fd0592 0x2fa2657c4fd17d1 0xd7c31f4cb18e96) (w 0x8b41da83169967 0x32de1d18316996b 0x16605680590489 0x18ea213c03b084d))) (q (q (w 0x2f441d54cb98b66 0x83c57b4cbb995a 0x32f659288c895ef 0x31e265fc0e11371) (w 0x259c46f4c7985a2 0x10dc249855a9983 0x85c4dc4437882e 0xd4c3334493840a)) (q (w 0x251a661c3f90802 0x2742f8494786ce 0x117423b4cc5813e 0x17a62f685e8998f) (w 0x1132664c5771075 0x2f1c08748c19182 0x4b25e3c423096a 0x332e04180510202)))) (q (q (q (w 0x1e22666c9370c61 0x12c45e24aa19542 0x16dc31d4ccf81e2 0x334e623810099a3) (w 0x335606c821305f5 0xf641bf81af0cf1 0xec2144cd787a2 0x336645e844c8853)) (q (w 0x21a436c86d0899 0x183463d40878106 0x2bde1668af698f7 0x26f266dc2d51759) (w 0x3c4c74cdd8c0a 0x275664b89d4931f 0x2e12403c80b100d 0xd6c5db4b85917e))) (q (q (w 0x32ee1928cba976f 0x2eca21bc217086d 0x2b6457d4bb38c1a 0x2bee0178ba695b3) (w 0x2c5a5d3c61117b1 0xd9c5f54b1788de 0x2fae3058ca297b3 0x1a2257ec02515f9)) (q (w 0x2d74622468989fa 0x61623d8184988b 0x17a223dc60f178d 0xb0c601446f88de) (w 0x2f1e0078bc88bd3 0x1a2257ec41b15f9 0x144092460b8c16 0x88c5a646898662))))))) (q (q (q (q (q (q (w 0x2ec63068bb09793 0x6ca55fc201157d 0x35464241b38d96 0x7b415483c48d97) (w 0x26421e2cca1062e 0x28ec31685ad09a2 0x18c2601c61509f6 0x337e2d68c8589ae)) (q (w 0x2fee49d8bfb0e15 0x338646e838910b5 0x3ee34d86ad01f5 0xd0a671c4bd148d) (w 0x9641414ce58b1e 0x1924150864499cf 0x33ae038828a99d3 0x33b6488878b13c5))) (q (q (w 0xcfc17282710c55 0x1dd437f895d125e 0x9c616a87730efe 0x33be10182130ed9) (w 0x1f02678c95905d9 0x112c27a4cf3819e 0x24bc51382e699eb 0x3c3a64a27920a)) (q (w 0xe4c5864cf78016 0x33ee2f9862a99f3 0x33f631d84670c79 0x33fe1698b3b1481) (w 0x3406065819f0dd5 0x1132590cb2110b1 0x81c6144d038b7a 0x2fee27e8bfa9a0b)))) (q (q (q (w 0x167415882810b25 0xd240c48781078e 0x1b422683a5142a 0x96c007835b00ea) (w 0xf1e1698a808503 0xd22681c5b51a05 0x2842683c25b06b6 0x16740464d098c2a)) (q (w 0x16761008ac1059a 0x14c2685c5670851 0x168c4724d0d89ca 0x13bc2364d0f91b2) (w 0x341c0c4859c88db 0x2bc4140835b001e 0xb4c52a428186b6 0x2afe1158abe8b3b))) (q (q (w 0x59a683c35b15e1 0x25640874d1189de 0x2fb408d831692b3 0x2ccc176411b8466) (w 0xc2c2fb830297db 0xc2e48f810c8607 0x43a48fc9af1231 0x32d40464d1382f2)) (q (w 0xe946564d159942 0x1aba5e8c35117a2 0x30448c4cad8656 0x346638086f69a2f) (w 0x11e623e84790ac9 0x11f652089311475 0x24c60d384db1311 0x248a68dc19f150d))))) (q (q (q (q (w 0xdec1e84d1d835a 0xe245864d1f862e 0x12dc4c04b0d85a6 0xaf44c84d21833e) (w 0x34961918bae9a47 0x349e31082d50ecd 0xff2398c7310941 0x305428f4d298746)) (q (w 0x320260ac4fd1422 0xd4c31d4c8181c6 0x33e616d8cf89a57 0x33aa696c4db158d) (w 0x6bc34f4ceb841e 0x252607189489a5f 0x2f8210dc21b153d 0xbe25f0cb2d057a))) (q (q (w 0xdf45b04d3186b2 0x11e623c88b89a67 0x2f7245cc4c90c59 0x79c5944bdd86e2) (w 0x34de06c82f49a6b 0xbb269cc3711315 0x50c09f4cf399e6 0x29f61968a7c9a77)) (q (w 0x18c269ec5ab0c55 0x35062d48d3f89ba 0xc226a1c61b1a79 0x77448e4d4583ba) (w 0x2ab6556879c923b 0xf446a3c4cb185d 0x15d445e4d498676 0x7fc00280d0917b)))) (q (q (q (w 0x46608c823e81a3 0x11e26a4cd490c59 0x80c0084479917a 0x33448648bd85f6) (w 0xc9418b4d4b818a 0x2bfe0e18afe9a9b 0x31325b2c48916c9 0xdf41e84c4d835e)) (q (w 0x35461ae863e9a9f 0x204a6a9c4fd0df5 0xe0c1e94d559316 0x147c22885209aaf) (w 0x204c27888e49ab3 0x2cee59d83d89ab7 0x2d2c4174d5d8bee 0x358620b80109abf))) (q (q (w 0x15aa60bc1ef182d 0x3144864d638072 0x1bb637682e49acb 0x91a6b3c00b01cd) (w 0x336205ac0af016a 0x18045a04d6989da 0x35b623c844c9ad7 0x113623c8ae10899)) (q (w 0x35be070841b0939 0x23026b8c14102b9 0x11e44814d738b6e 0x23623c808c9207) (w 0x1e021d2c4790749 0x11e449f478188f2 0x253e23c894e927f 0x27c24eac47913a9)))))) (q (q (q (q (q (w 0x11e44fb49f188f2 0x285623c8a1493ef 0x275a566c4791599 0x11e41d549d788f2) (w 0xb1e23c82c68757 0x290a53fc47914fd 0x11e461b4a4388f2 0x2f6623c8bd8986f)) (q (w 0x318265dc4791975 0x11e41404c6188f2 0x251e23c89468503 0x2862681c4791a05) (w 0x11e44e24a1988f2 0x345623c8d14938b 0x2aa223cc47917a1 0x10646b64aa98be6))) (q (q (w 0x35d647f850697a3 0x2c5a6bbcd030aa5 0xdcc4c54d798b06 0x35f62768d6c9af7) (w 0x12d44634d7f8c72 0x16e44414d819156 0x361615f8bd29b07 0x44a6c3c293181d)) (q (w 0x30344ed411382f2 0x30364818ad893b7 0x239a6c4c5f30d75 0x267a546cd6b151a) (w 0x16dc66c4d6b92ca 0x20bc6c6c5bf1b17 0x36461b98b4a9b1f 0x267c0f78595173d)))) (q (q (q (w 0x364e2f985f71352 0x365646f860f1191 0x365e20a80e10939 0x244a6ccc4150939) (w 0x33626cdc65f12ca 0x23222dec5bd0b6a 0x33f466c4d9d896a 0x35be2778d6e9b3f)) (q (w 0xa045728cd91372 0x368e20a80109b43 0x18e26d2c66113f5 0x36a62768da78b72) (w 0x244c6d5c5b31ad9 0x139c6d34dad9b52 0x138426089fc9b4f 0x217c30888c89b5f))) (q (q (w 0x230627688c09b63 0x36ce1188c671351 0x1bc435c8b35021d 0x2cd60d685f705ce) (w 0x35760fc82bf1ab9 0x36d61b98d8d0c7d 0x36de06588131ab6 0x217c46984b1166a)) (q (w 0x223447288c90c22 0x24140f7891a966b 0x154166870d0486 0xee456683d310ee) (w 0x35744178b3506f6 0x6b43eb8db311b2 0x184442f823111a6 0x2cd6546888d1192))))) (q (q (q (q (w 0x2cd46dcc4270ad5 0x2324308885f0462 0x2bec4a64b359b2a 0x3340f781f50486) (w 0x257434382e705ca 0x1e4415a82bb0586 0x23646878d8914ae 0x22ec2f985f71b26)) (q (w 0x12c431381ad113a 0x237c308885f0462 0x15f446c494d8c1e 0x8c44a68db89b77) (w 0x183c46f861110be 0x2f442ab460f9192 0x234c3078b34929b 0xad44d8460f911a))) (q (q (w 0x2f4c01e88c5104e 0x314454d857b1b0a 0x231c56b82310bee 0x26c60d686050c06) (w 0x16cc59ac5b91ad9 0x35b26dfc99f1b7b 0x286431f4dc18b6e 0x357441383731b87)) (q (w 0x20342788dbf118a 0x6b430289b10196 0x35762c088a49363 0x1fcc46188cb1362) (w 0x26c630786050206 0x16046e2c57b1151 0x37261dc831e9b8f 0x183c30289b11109)))) (q (q (q (w 0x364e6c98db89363 0x364c6e5c57b1189 0x181456b82311b27 0x233a4d8c9b10c1e) (w 0x26c44634dcd8af6 0x183e30786050c06 0x26c611883af1a99 0x373e464861110be)) (q (w 0x2a346e789b115ad 0x20ba307c60f1363 0x16542d585530422 0x180c30288c69b9f) (w 0x183e30786039b2a 0x33626cac5b30ab1 0x2c3b24dd189e6 0x276e33089da9ba7))) (q (q (w 0x22b426080550879 0x117c23088d90afa 0x176c66c8965011a 0x196c32c85090baa) (w 0x375632f89130fae 0x7242308d8b122d 0x1542478ad9087a 0x197c31e89130982)) (q (w 0x1f5c56683bf09c6 0x15b62ea856c80ab 0xb8c6ea80551b71 0x156546860f0462) (w 0x17546b68da71b95 0x1814307865f0cb2 0x7541b98c829bab 0x64c23f848f1772))))))))) (q (q (q (q (q (q (q (q (w 0x171c32a85330a5e 0x22141bd84c10ace 0x244c2ca84e30c7a 0x183c0818d5d0cbe) (w 0x37541e08dd50c0a 0x1561188a8d00aa 0x159c20785d519b1 0x30406588131516)) (q (w 0x362446c4bb98462 0xb9c488878b1b66 0x36e430785f71772 0x2a3402a823111ca) (w 0x18146c988ca8bef 0x1562fb80550462 0x180c02a8ad71b62 0x18fa02ac6031362))) (q (q (w 0x239a2fbc5bf09e6 0x704097460f9682 0x2a36029808c9363 0x26c25a0c19b18ed) (w 0x114097405380a6 0x85c034802a808b 0x27be11489ee80d3 0x2ee664b8acd13e1)) (q (w 0x309263bc5bd0ab1 0x1ac44dc4c2589e2 0x2ee2358caf7059a 0xca455a4af78652) (w 0x2ee66dc8602956b 0x1543fc8ab50c05 0x3626194831a956b 0x2c421e849b025d)))) (q (q (q (w 0xca402b8247016a 0x1fe4301823115ee 0x11846124d9380aa 0x367c18b8cd9122e) (w 0x14435884270ada 0xca41718af71b26 0x180c11880550ff2 0x15426287f89b27)) (q (w 0x8c455a8d931772 0x2b457b4ab58c06 0x364e0f782310652 0x236420587570c55) (w 0x2d4633843d0b56 0x20bc2fa85f313d2 0xca411880510d62 0x239457b8bb9098a))) (q (q (w 0x180c6c98231156a 0x4ba2f9c0550ff2 0x34c4dc45f58986 0x17ce2f9860e8eaf) (w 0x2c0a55ac35d0c75 0x10744d14b0384be 0xe1415d83d09773 0x36ce1be88769b27)) (q (w 0x2dc26eac2051371 0xdec1e94dd781a6 0x17ce2f98db09bb3 0x36c60e681bb0119) (w 0x376e20e821d0ab1 0x8ce4dc8233062d 0x3776262857d1159 0x31861188c61048d))))) (q (q (q (q (w 0x23326efc0271371 0x37862f986050c02 0x26425f1c4f117c5 0x2ec5a04de3989a) (w 0xad4599891a9683 0x15c4f4824703de 0x1fc2599c2310652 0x1542f986051882)) (q (w 0x21bc5998db89883 0x2214620837b0772 0x8c402a87f11bc2 0x8c45b585f30c0a) (w 0x181402a87f10652 0x17cc56b8de10be6 0x377c17b40558c06 0xf122f9c6af05f2))) (q (q (w 0x180e19182310406 0x26e2599cb7d1735 0xc7a5b5c2030426 0x23211ac235076a) (w 0x262a11ac2351446 0x1854635498b8cd6 0x258e4b18b2a96fb 0x31061c18b9b96c2)) (q (w 0x246a6efc78b191d 0x69c5be4de1935e 0x1cac567831a9bcb 0x8c42628db89bcf) (w 0x82c10f89b89bd3 0x87e06c89b88417 0x378a6f5cb6b05f5 0x134426b8de38b0a)))) (q (q (q (w 0x232c59588789bdb 0x37c6335863c9bdf 0x2252679ccf305c9 0x37ce395840717d6) (w 0x298238ec4710e39 0x2fe5f980f7017e 0x2d2a07bc38d1775 0x31c5304bf386ba)) (q (w 0x68c33c4df585b2 0x6946524df7832e 0x91c15a8d1e834b 0x36e4194823100ae) (w 0x8c45368a109a3f 0x37ee05c86a49bf3 0x14f41bf8b8f04a9 0x1bfc3b3833b067e))) (q (q (w 0x1dfc38a8d1e971f 0x379e6f387729a3f 0xf4a6fecc3f10e5 0x15ec4214a6d94da) (w 0x13f40d38c6a9bff 0x376418c4c6b8c2a 0x380615885669bb3 0x7ae18f81eb0685)) (q (w 0x1a6a546c0351519 0x192c1e985d3035e 0x1ab43558be101ee 0x1dcc4bc80f7017e) (w 0x174e523877f0e2a 0x37c255dcabb0945 0x37c25f0c4f106be 0x129a701c4f106e6)))))) (q (q (q (q (q (w 0x2022702c02f0066 0x572703c8110846 0x30d443f4e09836a 0x222c44284fd098a) (w 0x184c3b9872b1bd2 0x221e44388910956 0x328e2038ca31129 0x6c2705c42317d5)) (q (w 0x147c28e8b57013e 0x1cc41ec4e0d99d2 0x383e2bb88de8e63 0x384e2628e11915a) (w 0xf4a70acbcb1235 0x2c745954e178a26 0x38665ea8772963b 0x184a5a4c6211691))) (q (q (w 0x21d43108383172e 0x7040924b9791be 0x12c4e94e1b80a2 0x21ba4e9c329006a) (w 0x64c6ab88691c16 0x1cac38a89d3024a 0x35c30987730efe 0x108c58e49d38652)) (q (w 0x2c7641d88351082 0x274e2558be113a5 0x27643a68e0b0ed5 0x12c028808d076e) (w 0x1cac1948a07006a 0x382c4af81249c17 0x2fc251495f8652 0x1c5450f895e9c17)))) (q (q (q (w 0xca430987730efe 0x38763958bea92bf 0x1c9a70fc5791075 0x1a7c26986450ba2) (w 0x2d743e2880d17be 0x28c453044d39ab2 0x1d3461a876a9c43 0x36c710837b13b2)) (q (w 0x1cac194895f0182 0x387c309877312f2 0xe0c5e64e218956 0x1c547108a4516c2) (w 0x12ac4e986130efe 0x69c6ec49d39bd2 0x1dfc38a8be11022 0x12ac4e98b970c26))) (q (q (w 0xf424e9c3291bd2 0x1c5419d8d571682 0x18843b9877f0dfe 0x2d0600f82d50706) (w 0x2f3646385791149 0x274e4e984fd1bd2 0x26426ecc4fd1799 0xe2c0508bdf1452)) (q (w 0x274e26289d29453 0x21ba61dc6211875 0x19241c18869185a 0x1dcc39589791876) (w 0x3764616cb970c26 0xf4c1c584d29877 0x20340d381a501ee 0x328c25184d3914a))))) (q (q (q (q (w 0x1cac4bc87150e96 0x184c3b9877f0efa 0x231c55d86129c43 0x2f846ec8e219c42) (w 0x3a426284ab1876 0xc624e9cde913a6 0x2f6c6e94e238652 0x1f6c67b876b1572)) (q (w 0xedc046800b001e 0x386c5038e2306f6 0xe9a3edc32901ae 0x11642688b550ba2) (w 0x293430a8c9f017e 0x328c6f780f71476 0x1cac4bc8715125e 0x184c3b9877f0eea))) (q (q (w 0xe9e6168b97163a 0x17442118c19115d 0x17ec5d08b550942 0x1aac4af80c114c2) (w 0x328c07b84d3017e 0x25e438a892f0e96 0x1dfc3ba877d0e56 0x40c70f86130ee6)) (q (w 0x379440840bf85fe 0x1f6c71080bf11c2 0x2fe17f8103074e 0x1c541e9837b1c45) (w 0x184c563877f0a26 0x12ac05f84fd1196 0x329205fc9d31bd2 0x13442e88991035e)))) (q (q (q (w 0x327c30480f709ae 0x1f144528615158e 0x25e425188b31196 0x1df43a5877f0e2a) (w 0x184c3b9872b1946 0x3dc6748dec874f 0x18545638c9f1476 0xe9c3e888b711c2)) (q (w 0x25e438a892f1946 0x1dcc3bf87750e56 0x2fc0748dd90c26 0x37a425589d3098a) (w 0xe9e0fb8674817f 0x384a269c5771159 0x223205fc0bf1bd2 0x269205fc0bf110e))) (q (q (w 0x235a304c5790ae2 0x85430488ab0afe 0xca46f480dd05f6 0x182626280bf05c6) (w 0xca4355c0dd1bd5 0x1daa05fc0bf0c12 0x229a304c2030426 0x234426288d30af2)) (q (w 0x105c03484368fb7 0x2fc6f487da882f 0x10de116823e817f 0x2323edc20f16e1) (w 0x80411f82c5059a 0x13142bc88b0910f 0x2fc4738de911c6 0x257e6f08d56817f))))))) (q (q (q (q (q (q (w 0x192428ac51507a5 0x1dcc3bf89790e2a 0xf4c0d38814934b 0x1c543b989791572) (w 0x105401549d38efe 0x2d560508520963b 0x14846ac84f91451 0x1c543a580f707a6)) (q (w 0x1dcc3bf877d12f2 0x13f42578cdd1302 0x25e45a24a29834e 0x12a25b8cc690f0a) (w 0x12a620988ad0846 0x204a5edc35905ed 0x16ac3184b7196e2 0x356427c8990985b))) (q (q (w 0x33de09e8e08994b 0x257449a8b411235 0x1ab47054b418efe 0x337446346ad8d36) (w 0x37664d782ec9ba7 0x37961ad8ae319b1 0x37a64478c8f103d 0x37b63ba892f191d)) (q (w 0xb92404c5771011 0x1c344bc89051462 0x38526f7c3d30e16 0x174c61d4e0985aa) (w 0x174e43b87b3103a 0x309431c85b317a1 0x382e05f866b09e2 0x12bc51784231c31)))) (q (q (q (w 0x236446b88a909fa 0x105a517ce0b118a 0x27bc00880d30852 0x14a20bc32900ae) (w 0xd7c511808d01ae 0x33745a08873196a 0x22d43e68899118a 0x28bc20b88d91086)) (q (w 0x28be1948c97017e 0x381a5e6cbcd1191 0x1c541bd8beb16c2 0x1dcc3bf83190e56) (w 0x23e47108cdd01d2 0x2f341948e1109fa 0x27bc6b08438979b 0x358602b832917d7))) (q (q (w 0x22644078a291189 0x236446b88b50f9a 0x28bc5e684291ac2 0x203e1948c97017e) (w 0x2e5a517c571118d 0x2cac2388be10ba6 0x25e451784fd0942 0x23e452387730e56)) (q (w 0x174e70182ff0206 0x174c46f85731159 0x211c2b888448ba7 0x174e5e6880f0ba6) (w 0x10544f889d70441 0x30947018053025e 0xca464b80bf01ae 0x174c02b880f0a8e))))) (q (q (q (q (w 0x1cdc6d18434945f 0xf4c290837b08fe 0x1dfc3be87150e96 0x374c27e84af034e) (w 0xca42b888c71022 0x26e25cbc42900ae 0x16dc6cf4bcd81b6 0x381e417835d156a)) (q (w 0x2e5c705c56f11bd 0x203c2e98a2f192e 0x23622e9c0bf0652 0x8fa407c7d717d6) (w 0x104c21c4a2f840a 0x26c25cbc0570873 0xc5c158808d00a2 0xca406b85671942))) (q (q (w 0x174c1948c970462 0x379c52342b1817e 0x26c627e83290462 0x29b63bf871514d9) (w 0x30468a80b1025d 0xad44af86eb10de 0x15c4f4824703de 0x69c5368a4711f2)) (q (w 0x8c4194880d1082 0x26c625789b097d7 0x379e0288e010119 0x325c4d8c9b117d5) (w 0x27a25f5c0bf0652 0x91a708c23118ce 0xf5415a8de70462 0x362407e832906f6)))) (q (q (q (w 0x25c438583170462 0x8c46c480e90652 0x28c41754de79192 0x1c340608979120a) (w 0x275c1ea812f0e16 0x91c1bd81ef056a 0x22b402b831713d2 0x13f40d38de7095a)) (q (w 0x2fac42388c91026 0x174c1948c970462 0x2222158c2b1017e 0x21fc3dc8d610ae2) (w 0x2fc44584290af2 0x15c7088a128ba7 0x22342e982311b72 0x2752158c2b10ba7))) (q (q (w 0x35c19481291c36 0x30ec20b88f293ab 0x4bc0e0808d196a 0x3f407480d70652) (w 0x32d461d441793aa 0x105c0288057011a 0x325c4ea80e901fa 0x231220bc329017e)) (q (w 0x231c02b84390ae2 0x105c5f5c4af11f2 0x203220bc429017e 0x274a61dc8cb1a5a) (w 0x2b3c1948a47143e 0x13f452387730e56 0x10a420b8beb1876 0x327a20bc2b1017e)))))) (q (q (q (q (q (w 0x29b42898979169a 0x232c5238ac70ee6 0x1dcc52349d38462 0x21ba4b8c9d312e2) (w 0x7bc0c98cb512be 0x14c4f4812f011a 0x12bc47c884100ae 0x275407480fd12e2)) (q (w 0x325c4d8832901ae 0xac419480bf082e 0x28ec2548d0e882f 0x1e5c3cd892f0e4a) (w 0x32d424e88771656 0x7044c2808d099e 0x18543eb83290326 0x3f407480d709fa))) (q (q (w 0x3422254c8e513aa 0x108c1bd84a70e5a 0x14402b88ad13e2 0x1f5c19484a9025e) (w 0x275407480d709fa 0x15bc40744a991ca 0x12a425688ad00ae 0x232427e8b710652)) (q (w 0x239430a88df0852 0x91c152812e8953 0x159c2b584270862 0x133c40980d7093a) (w 0x1e5c4978a4d18d2 0x362446480fd1bf2 0x239430a84a90462 0xca405f84170fae)))) (q (q (q (w 0x233a158c5d30562 0x229c02b84390ade 0x234c05f84290af2 0x1cda20bc2b111a2) (w 0x3f43bc808d1c02 0xca402580510636 0x373218dc2310f96 0x234c20b831b1c22)) (q (w 0xdc48042b18562 0x374095803785f6 0xd406e88bc8637 0xca401ac31b0096) (w 0xac605f82b10637 0x382210ec21d1bad 0x30ac34b44178c36 0x12a6618862d0863))) (q (q (w 0x174e00f81dd0d49 0x15c21c857111b9 0x238c21485791162 0x233468f8cdc8f97) (w 0x239c46a87cb0462 0x2fe1588891017e 0xac61c483831099 0x296a3e5c09d16a9)) (q (w 0x107a407c02f1aa6 0xc41814025804a 0x24cc526441f805e 0x66e0cd8d2e917b) (w 0x25c627e84cf18c5 0x26c63c48add0c95 0xf4a4e9c2191371 0x203c3e24a1f923e))))) (q (q (q (q (w 0x6260c4813e901f 0x3192536cd530f29 0x269438a8ac71c2e 0x269630a83890efe) (w 0x21da5a6c1a71245 0x136c45e4b5586b2 0x19ac50048bd834e 0x2fae14f8b1696e3)) (q (w 0xc1447e864b0a42 0x249439589790e96 0x1df42fd861d0c3e 0xe2466e8c650ee6) (w 0x3192615c4af09fa 0x210430a84fd095e 0x34144e948499092 0x30ee41789d39852))) (q (q (w 0xd22682ca1917c5 0x1e20c4c3430312 0x97c6b64d1f88ca 0xd6c00883431ade) (w 0x24bc69e4d2f8502 0x35862d98d829a7b 0x318e27e84ad18c5 0x2012564c0c11591)) (q (w 0x223c06b8ac909b6 0x360e2d5847c9593 0x36263e081f105c9 0xd643578cd50ed9) (w 0xb146734cd5865e 0x375e115856a99cf 0x11d623a84730c95 0x1e4e48d87931655)))) (q (q (q (w 0xbe25eec32f17b9 0x148a6f3c6af043e 0x5a40eb4df98142 0x90c35480b101f2) (w 0x77406081270ce2 0x3a405c81ef003e 0x24145d88a851232 0x1c2c3868223124a)) (q (w 0x50c0d38b611542 0x2432058c3890206 0x32920b4c7270032 0x192c0d2861d053e) (w 0x1c4c4bc874b1422 0x69c5b08aa10e16 0x1c5428a8ab883af 0x14563c2879112f2))) (q (q (w 0xf4414a87cb0d59 0x13f442a87af0c96 0x1dcc4bc872b10ae 0x1c5407b877d0e96) (w 0x19a14ac6130efe 0x54c067845504e6 0x1b04348813b02a2 0x284679869b0d2a)) (q (w 0x33ca139c523188a 0x115634b8679187a 0x1282354c98b1001 0x260465787cb0e3a) (w 0x1d2c35481a71452 0xe2c3b9877d0e56 0xa5427e8cdd071a 0x1ebc081885711ea)))))))) (q (q (q (q (q (q (q (w 0x2fc42f885510a2 0x1ab638a8a6e8d53 0xd74400881b034e 0x3374158877f06be) (w 0x1aa442b88f5052a 0x1aa605f810310be 0x2a142e9c0b90ba5 0x25745868bb116c2)) (q (w 0x1dfc4928df30e2a 0x203c3098a610ee6 0x37c2514c38905a6 0x40c51486271ab6) (w 0x75a61ec6a90956 0xe2453680f509fa 0x1e7435286f283af 0x2cac3c981f703e2))) (q (q (w 0xd7c1b98877105e 0x204c53680f3187a 0x232426288ad03ae 0xb4c40788bb113a) (w 0x1aa42558a290712 0x14468f46f38206 0x4c4093815f0096 0x1c141e9833b0326)) (q (w 0x1884595879d0e2a 0x380c6f8835f10ee 0x204c6ad80d7184a 0x18745f54c3d8c4e) (w 0x284432584f90a42 0x1c2c38989790e96 0x30f40d38b611542 0x13f453680f501d2)))) (q (q (q (w 0x28a4407889d1192 0x1aa416983890206 0x174c48c480f8de6 0x372a2e9cb0d1762) (w 0x2c45228c250826 0x23e43e2889500ae 0x203c37986a9095e 0x21dc0fc87928163)) (q (w 0x104c417835f11b2 0x356c6128e031be2 0x54a3c9c6271026 0x1c8409d84d900be) (w 0x19c433a86970d7e 0x37bc48c81dd019e 0x3d430e861f053e 0x2ec4508864b01e6))) (q (q (w 0x24944bc86c5120a 0x2d84550870b0e1a 0x22b43c981a71736 0x1f5446484fd095a) (w 0x203c05888bb113a 0x17e35483890de6 0x69c5958cb10f35 0x335427e80df109a)) (q (w 0x20cc42b8853065e 0x37e6ae88c88163 0x211c0a9c5811075 0x1aa65ee805f098a) (w 0x1aa4379ca451025 0x1eac41c8c2a8d53 0x2d546f34793908e 0x24946f9841f1856))))) (q (q (q (q (w 0xe245cd83d30e16 0x69c3c9832f034e 0x131405880df0d52 0x37e02f80bf0956) (w 0x20d4354c62118c9 0x21041af84fd095e 0x2fc41988471316 0x1e4c420480f80be)) (q (w 0x20cc40787ff034e 0x2b3a3c9c0bf00be 0x1e6c02b89970e4a 0x23d459084fd0162) (w 0xac4426862110ae 0x2c6197885f19aa 0x291a01ac32f0069 0xf4c387897511f2))) (q (q (w 0x21da392c389034e 0x1bcc39288c91736 0x17c058838917ba 0x3741978d31017e) (w 0x28ac43847258f26 0x1c2c4928979060e 0x4bc074819307a6 0xe243928057132e)) (q (w 0x37c05f805f0162 0x1e4c06e832f1a62 0x2e846f18a3a80bf 0xe2c4bc8715125e) (w 0x1dcc3bf8775071a 0x184c14a84d709a2 0x217c42b8615158e 0x1ebc428885510c2)))) (q (q (q (w 0x20cc42488468163 0x14642888dee81bf 0x145451d8a4d0a9a 0x217c47a80b0852b) (w 0x28ec51088c48163 0x23e44658515052a 0xe240818a29095e 0x1bf42e98a84852b)) (q (w 0x22f4684879d12ba 0x22743ea88e51192 0x40c0588389052a 0x2c602f80bf01be) (w 0xcbc06e87b113c9 0x1b2c354887881bf 0x13f461581a7102a 0x227c3ec88e51196))) (q (q (w 0x26943094295865e 0x232c25782948a23 0xdc4cb429591ca 0x37428888f900ae) (w 0xcbc06e8deb065e 0x17c05880df052a 0x69422a4037817e 0x155c44481f50d4a)) (q (w 0x7c0f789b10732 0x3d44458a6105ca 0x1284251842301e6 0x21f44408103092a) (w 0x249427e82d30f6e 0x25743b989790e56 0x184c3be874b0efe 0x2fc4278885095e)))))) (q (q (q (q (q (w 0x109c01b887f111a 0x69434b405f898a 0x3d414f86a50ce2 0x1e5432581dd01e6) (w 0x2c600f84fd0f12 0x7c46f8835d103d 0x37d434b89710ce2 0x21945f08805034a)) (q (w 0x2c41c9839b0732 0x40c53082e5003e 0xb4c3db887d1102 0x1dcc4bc892509fa) (w 0x1df43a5877f12ba 0x213c44284af0c26 0x2c601b888d017e 0x223416980c114c1))) (q (q (w 0x222a06fc0bf109e 0x128421085630ad2 0x1e2432582230b8e 0x25e4395892509fa) (w 0x2fc42786130ee6 0xdc442888d095e 0x133c1ae8df0852b 0x7e428f881f0a23)) (q (w 0x10e409388890326 0x1284251842101d2 0x1df43a587730e56 0x257406f82e500ae) (w 0x223425786130efe 0x21fc05f884f05a6 0xa541c988650162 0x13f405f884f00be)))) (q (q (q (w 0x1f6a02fc037110a 0x2c624a80110096 0x37e5dc857f1111 0x21946f482810161) (w 0x25e44978d090726 0x22143b98775100a 0x1ee425586131a5a 0x250a058cac9111e)) (q (w 0x223c40f829599da 0x37a455f80de8873 0x1cac43f8c351116 0x219427e8775125e) (w 0x1dcc4bc8d090726 0x37e44784af0c26 0x222421c8d070021 0x127406f8413082a))) (q (q (w 0xdec1c984cf10ca 0x25e43a58d091c1a 0x34b43b9877d100a 0x221427e84af0c26) (w 0x22040818ac90162 0x185416987b90f6e 0x213c02f888d111e 0x279c01b8837017e)) (q (w 0x234a01bc0370f72 0x17e01b88a70b02 0x1de2058c55d0851 0x37344d48217040a) (w 0xde02f803711a6 0x17e100822b0485 0x27406fc19708a9 0x10e61e883d31b26))))) (q (q (q (q (w 0x247224ac5eb1475 0xf4c3c4809d0522 0xaf450b451587a2 0x19c434b81af0ba7) (w 0x7c28a46a983e2 0x1e5447e8a8501e6 0x2494395871512ba 0x337453087730efe)) (q (w 0x22843ee88cd1522 0x1b2e46a82d3117e 0x1b2c1be8be110f5 0x239c05f88631122) (w 0x2a4449146cb806e 0x20c2392c8d5034e 0x13e435482730a22 0x2574364874b150a))) (q (q (w 0x285c3bf877d019e 0x2a4466e8a611bea 0xe141be887b119a 0x205c0d38725070e) (w 0x22843ee88e70d96 0x224416988d5117e 0x144605f803710c6 0x1abc6448d370ea1)) (q (w 0x337446646a9865e 0xdf45b0870f12ea 0xdc41ac881710f6 0x224446a88e70d52) (w 0x144442580bf10c6 0x37e434b4511806e 0x1c7c6098385079a 0x9d42d88c128d97)))) (q (q (q (w 0x1e5405c851484eb 0x107410e4515803e 0x87614087510096 0x69c6fa8273142d) (w 0x14541c2821d102e 0x185c30c82751062 0x2784316863110f6 0x24bc3a58bbd150a)) (q (w 0x249438a895d0d92 0x1dcc3bf87750efa 0x22843ee8613146a 0x348c6094273917e) (w 0x20c213acbbd1862 0xdf443d8275043a 0x2ef45428515070a 0x1c544ae892f102e))) (q (q (w 0x136c26b84d1124a 0x9cc3b9877f0eea 0x1f74548861314c2 0xb4c46a88bf1142) (w 0x18642d686ca843b 0x18b431884fb0a2a 0x24bc3a58bbd150a 0x1df4492871512ba)) (q (w 0x29843b9877f0eea 0x3332139c2d30c26 0x9ca2d6c9430b5e 0x22fc45087dd1522) (w 0x9ce10e88dd11aa 0x2ef427d85e91825 0x1dfc3ba8715125e 0x22fc45087dd0c26))))))) (q (q (q (q (q (q (w 0x9cc26b84d11522 0x23a446a821d11ba 0x224405f88630a22 0xadc13a421d806e) (w 0x20c42d88c1304e7 0x185c30c887b0436 0x24bc31686310c36 0x1f743bf87750e2a)) (q (w 0x184a10dc8bf1142 0x86e46a821b1522 0x21ec41883550d51 0x18b4318861b0b5e) (w 0x2a443098775125e 0x2fc431821b11ba 0x23a410e884b01ba 0x86e01b88910a22))) (q (q (w 0x21ec41882731a9d 0x24bc354835706da 0x1f743bf87750e2a 0x2a4430988bf1142) (w 0x136c26b84d1102e 0x218c10e884b0436 0x224428888e9017e 0xdc473803711aa)) (q (w 0x26400c8c0e806f 0x86e1188566817f 0xa1210ec5bf0c7d 0x31ba139c5b704be) (w 0x30c469145118956 0x1b2e2dc863e8d53 0x22622ddc5bb0aa9 0x1c9620484050a9e)))) (q (q (q (w 0x17ca3bcc32317cd 0x13cc36545f38646 0x1cb63968a308d97 0x25fa07dc02f01f5) (w 0xb6c43b479386aa 0x1ede0d486968f63 0x83410182130f51 0x1440e7812e8f53)) (q (w 0x2a323edcae913e2 0x253c094812f01fa 0x81c4dc47ff898e 0xddc0b3480f8432) (w 0x207e028812e902b 0x2a72424c4e902cd 0xbda438c1a90082 0x5b428a48818f52))) (q (q (w 0x5c416181b28a2b 0x2ae41e883d30b9e 0x1e444bc87150c8e 0x8922e7c6150f0a) (w 0x235619c88bf83c6 0x6ca47ac19916e5 0x86454f417182e2 0x24762758a0c91f3)) (q (w 0xf4c16182bb01bd 0x37e38a895d07a2 0x26e23dbc1990f6d 0x323a4b8c16700e2) (w 0xf424bfc2bf14ba 0x25e438a86470bce 0x26022f3c7850f22 0x1c4424498b8352))))) (q (q (q (q (w 0x97c4dc890319b2 0xa043eb834304b2 0x64c23f85369093 0xf642f884c709ee) (w 0x1c5435188ad168a 0x1e443c6857712f2 0xafc64785ab0f0a 0x86a23fc5cb0c2a)) (q (w 0x191c2e5c8df0b8e 0x18543c289791632 0x265e162808c8f1b 0xf4c48c85151509) (w 0x249438a895d1762 0x248a28ac7730efe 0x68c1ec4923833e 0x26c616c82e6934b))) (q (q (w 0x17ec4be8b190b95 0x1c344bc890505ce 0x172e47582bf0e16 0x32b2012c4650049) (w 0x197c6d3446586ca 0x1e2602a878892fb 0x1a223cac0550f29 0xd8c53d4689839a)) (q (w 0xce019871c93cf 0x17da139c35d04e5 0x11c03445f786e6 0x1a60078886808f) (w 0x298238ec32f1bcd 0x1544f9488780aa 0x1bd602a86f493e7 0x14fa506cc971a29)))) (q (q (q (w 0x1546fa453f8812 0x28a61ac85f29443 0x3482522c0551541 0xc946304a4d8c0a) (w 0x1f6e19487da94bb 0x2122530c0551245 0x2d74652484986b6 0x9c630d827094db)) (q (w 0x1aa220bc055082d 0x2740b846a9856e 0x2e4a0b8c3d307a2 0xb543248a8d95ea) (w 0x2a460d981710c42 0x2a8631081710c91 0x21dc3ea88bb1521 0x1e9c5504a9187a6))) (q (q (w 0x211a550c475103a 0x2cf238ec7f90e3a 0x235467c4ac98b2a 0x2d1c46ac2db0c42) (w 0x107c23a8df70daa 0x11d649286ff12f2 0x19ec19d80bd01f1 0x2d3c46a8b430dae)) (q (w 0x3e616d86211456 0xc1a33dc75712e1 0x5b45ab87578bf6 0x6cc5468aa0959f) (w 0xb0c15d82db0c42 0x209440e87a71036 0x20761b983d107a6 0xf446c9809d1521)))))) (q (q (q (q (q (w 0x217c43b871d1aae 0x1c7637988eb103a 0x6ca40ec7a905e9 0x28a443b4a8d959e) (w 0x2eac5404aa18706 0x2b3e306892512f2 0x25da57ac20d153d 0xbdc17c86af15d2)) (q (w 0x29da4bbc3590646 0x18845af4ae98646 0x2f407d4b0d90ce 0x8c418f40fb82e6) (w 0x15e42b888a882e7 0x2cf63e789e49643 0x159a355c6ab0ff1 0xcbc3fc4b4383ce))) (q (q (w 0x60407f46ab8d56 0x2d56070876e8303 0x1272572cae51ad9 0x1b2c6b64b579b46) (w 0x2dce1af8b5f967e 0x28ea0ebc05503ad 0x1ba43c28a85182e 0x2eae1ae87e89737)) (q (w 0x2a12022c0db0089 0x11f24d7c8eb135e 0x1c2c4bc86470bc2 0x11f630a83891482) (w 0x2a325dcc1f11229 0xf4c3c4809d0522 0x1c3437b87971482 0x130c3ed4a8d80aa)))) (q (q (q (w 0x1e2c647882e977b 0xbb44dc89111602 0xdc5de80c101b6 0x239402a86410796) (w 0xe2442f86ab108e 0xdec1c188770ff2 0x2f9e06d849c97bb 0x154687878d1475)) (q (w 0x2fae47286ab108e 0x68c4c84c1797ba 0x13ec14f817b184b 0x2ec455c864707a6) (w 0x25e4387878b0f12 0x244426a84dd124a 0xb4c54286ed0dd2 0x227446c8c1710be))) (q (q (w 0x211c02a88bb0faa 0x2f7447286150d56 0x307e30a8c1e982f 0x8a4102811913b1) (w 0x36c5f689b9056a 0xdc5de83290182 0x28ba08cc0550796 0x36c5f689b9056a)) (q (w 0x4b409783130182 0xed44a7808d00a2 0xdc26187d7076e 0xed619480550796) (w 0x21dc48d8c1f0dd1 0x259c46f8119076a 0x211c3fc8641084e 0x305c5ee88e50d56))))) (q (q (q (q (w 0x5ec2c28c248233 0x191c1e98a3b053e 0x1e2c3c48bb11572 0x137449289790e1e) (w 0x1bb4374891109aa 0x46442f82d3150a 0x15445d87d5113a 0x239430a86ab108e)) (q (w 0x9440a411997ba 0x28341e282050402 0xc4c02580511372 0xca44ea87db025e) (w 0x130c06b849d038a 0x211c02a803709ca 0x2a144828a8c82f7 0x464409817b10be))) (q (q (w 0x143c45d87d517ba 0x19041e587f9006e 0x466355884700aa 0xca41bd8a771c15) (w 0x5ee46c8beb0ff2 0xca41bd8a770851 0xf2c01b84c3172e 0x1aac42380550c82)) (q (w 0x16542aa43b58ff2 0x1e344bf8a3b105e 0x1540bd8413076a 0x46447286ab108e) (w 0x137414f8b8a8233 0x28ec0d1819718b6 0x2a343c4864707a6 0x24944bc870f0f16)))) (q (q (q (w 0x1bb43748911120a 0x217c1c482d3150a 0x227447286150232 0xdc28788bb0faa) (w 0x15432083cb0ff2 0x2f9a08cc6ab108e 0x36c6cc417b883a 0xed66dd88ac8347)) (q (w 0x22b421389671c1d 0x253c2478c6c876f 0x1f5c65a8ca1141a 0x68c4dc82290652) (w 0xf2c01b84e30986 0x1aac42380550c82 0x6f462445558ff2 0x86c5fa82328f1b))) (q (q (w 0x1e342aa856f11be 0x138c26181a30652 0x15432083cb006e 0x1fe402b86ab108e) (w 0x86c4f788d88437 0xedc0d180571372 0x46427184c30652 0x15432083cb006e)) (q (w 0x8ce3fc86ab108e 0x1c3c5a784750e39 0x257c374891112f2 0x33fa2aac8771236) (w 0x211c119885f057e 0x27ac417471d8d56 0x382a38ec1190e3a 0xed40d189b9157e)))))))))) (q (q (q (q (w 0xdc08c84e30986 0x1fe402a86410796 0x1c7446c89af105e 0x211c119885f0712) (w 0xdc28785550d56 0x15432083cb0ff2 0x8cc42f83890232 0x173a08cc6ab108e)) (q (w 0x1c5402a83890872 0x2d6a119c79112ba 0x26e2079c8d501e6 0x16f44b9417b82f6) (w 0x11fc4178b0102f6 0x217c1948a7711be 0xdc261837b0712 0x4640f787f900aa))) (q (q (w 0x23941e586410cd2 0x20ba21cc6ab108e 0x10e44728b0112fe 0xdc26183b502f6) (w 0x211c02a86410796 0x1e2223fc7f90d56 0x2c64111879d0dfa 0x2afc12d88df03da)) (q (w 0x11fc42f897f105e 0xf2c01b84c302f6 0x7bc3fc80550c82 0x185435588470232) (w 0x10e61da843911ca 0x10e423fc4970aad 0x10e61da811903de 0xf2c19482290789)))) (q (q (q (w 0x4640f787f90c82 0x2d3c23a85ce878b 0x373c4bc8a3b17de 0x5ec1e2885f1736) (w 0x130c28788bb0faa 0x15432083cb006e 0x211c47283b50ff2 0x10e443b83830d56)) (q (w 0xed408c81ef08fe 0x15dc65488de8873 0x2ea40f682610bbe 0xedc42f89290446) (w 0x7bc5f9882f057e 0x138c0bd88ad0232 0xf2c01b84c30872 0x1aac42380550c82))) (q (q (w 0x3ca23ac3b50ff2 0x25e407c8a2b169e 0x1c2c58d89250dfe 0x20bc47781f7057e) (w 0x76c08c87d5113a 0xf1442f88770706 0x130c271817b08ea 0x15432083cb006e)) (w 0x211c1da84390ff2 0xed421c89eb0d56 0x1e7 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,2150098839976533167854894152990724),(18,125357748953229),(22,1261056276323049479),(25,3763460089245669244944),(26,14496997529),(27,1144037463540572278),(33,1188989885118226436),(34,7969822190145161535621),(35,8449491577607535337605),(38,110514207400069),(41,65289410679056260041703569),(42,974901),(44,7379526383085729022084),(47,1040428282556997768),(50,1582216129874555527191914881269764),(52,6789181033131055235208),(64,14942214005766452543494),(67,103366643687583),(69,4612172439626294001684),(70,95668115996806),(77,12986944728738331500553),(81,128451320029296518781566984),(86,101166211170449),(88,1630311),(90,114911314493585),(91,7674638256168252833925),(95,3434420939639401350863678538959279347046883334),(104,5923146977392742264197138486566916),(111,8782533445845597685855752194072582),(121,900789752516059160),(123,1441221706257014815),(125,25994783057009696403808272),(127,10604445847),(128,12215107735),(137,84628054283725385901481992),(140,572023127736090648),(141,8523251546599267180693),(142,55617081703874596701413527),(169,109963243364404),(180,17614096554156082120542469248692330502),(184,53171067177950769392573696896862978054),(185,127006345191574),(192,10805772439),(194,633902376256387104910263582854),(195,10403119255),(196,103366643761308),(205,123616244075262640916799494),(209,990910678767444101),(210,106389051217824415410790417),(216,1582186419313723367543556622385158),(217,1947304454500553425822304321011718),(235,1416229364288332610021645656919887367909908486),(244,94019318235268),(245,7010609527556194721942),(261,125906229436536),(269,626458415152918408322833981464),(270,1139531665762648237),(271,815240603264786552),(272,68915560930597689567019140),(274,1324114368627269666),(275,96218677280931),(281,4248464844533715740419337089613372189506207750),(282,571985124563274103195517976710),(283,1035927981531652258),(286,7969745628951496278164),(309,128655344099495),(311,63144820948320800601846590331817443373),(312,13909408013969573388314),(313,9335110950025614958756),(314,34714232175998011382568290275386300969195655241734),(320,102815948365981),(330,4686036000204541804589),(338,1076457628526428294),(343,140754602549415),(344,837769594772398143),(355,58337570675921678262050950),(367,14499438109751106387972),(372,1387138925356941332),(385,1396149973036613654),(389,11842953824254979899400),(397,118759538204825),(398,7010591510957521100953),(400,869298094457921684),(416,472949921420412164803229081740),(456,119686534117683002794442758),(462,1582186424452580546205703156662278),(463,2555776748051376657561661292544006),(466,869299743993495686),(467,982944340424173133790978392070),(469,869299743725060230),(474,15302459512),(475,13423272056),(483,11437373172956055117849),(484,1144019321196298385),(518,1459208065542299652),(520,129757741686985),(523,563003833450930212),(527,170428463505415),(530,179227241021511),(531,1638599),(532,1884359),(536,20771337609745775615846075549136060422),(539,6789226074625692434568),(541,69219268287170575850406024),(548,14942340130748496445506),(550,1153061708245860542),(554,51177326554227825285614408649511403526),(560,140754468577477),(561,5192853998051396058752934149816464),(562,139101174407331),(566,8707800064226497896588),(567,4605269957576641661647759859619637851299495942),(571,114912656949392),(572,9445602263284059447430),(573,31133049917325893372657684),(574,4686036009551195988016),(581,12396644407632368042000),(584,1148548761762881719),(585,15369281656),(586,208915733127217),(596,517249969381954759364457340669822100439046),(605,4612172460518357049369),(617,13422755943),(636,106389051204313617468227613),(637,208915598762085),(640,115457101795695840645857311),(641,12913153249393756520478),(642,12913288357932669026334),(643,12913288357382577635358),(645,15034212510),(646,17047478430),(648,84632813588743944178704389),(650,62642445459561250032830964955716427782),(651,6936876267617840779204269000892438),(671,250093812170447533423001124868),(674,14905446649199623692322),(694,1148547113099509926),(709,124826092376219787239112746),(715,14610312254268725903426),(718,207261633257508),(722,1441221704109383712),(726,4612140932570844381229),(733,139103590449325),(741,453124442200733290843865456660),(745,36573252963063720784953361),(750,131407344877742),(755,14056991008397483057214),(756,63140865323836744350787136037151031302),(761,103366375415928),(762,8301863583471933489288),(763,139101979648157),(767,1544801750317023282),(769,76775312806084401725612195),(772,12148056150),(773,38386973832963681820024854),(775,17046634615),(788,1711436586065559629),(805,1720444884026638398),(806,1144045712897966267),(823,247607956756579826726766428164),(824,14499438098204019703812),(825,1825580282690812405835944039596036),(826,14647012050793696116740),(827,14794766178158820032578),(828,14610172612439680614406),(829,544750443182392329141432295544),(830,2150187987981889525463080228667396),(831,8301940138067320078360),(832,2398342471100536193044),(833,13909281931324297969696),(834,3514653),(835,3547417),(836,869278850789572753),(837,23576710020813959689478148),(838,3252489),(839,3350793),(841,3219725),(842,14351918195407746891782),(843,14462598659850004201478),(844,129660245848911147956273160),(845,14794640053176776130566),(846,1896082521251921970),(847,15089787958356128956422),(848,1945622117152997426),(849,3481969),(850,163418362088262686699541282820),(851,3252501),(852,517249968732870609721648218416342255255558),(853,12147687448),(854,238048629858336),(855,103366442524835),(856,6789181033129847095416),(859,3449113),(860,3514649),(861,208915598884965),(862,3219739),(865,3350811),(866,3416349),(867,846779546565206189),(868,3547421),(869,1139536613564973213),(871,3219749),(872,3252517),(874,3252519),(876,3219755),(879,3350827),(880,3416365),(881,2531629),(882,3481901),(883,3547437),(885,2398315446753187594260),(886,4686035995256739479588),(889,1277980),(890,217896187293811511616619069460),(892,3449143),(893,11474406290286323621910),(894,3547447),(895,3383611),(896,3416379),(898,3547451),(900,126456052408487),(906,3547457),(907,3219805),(908,3252549),(911,14499618272979467206722),(912,14610298737421724516418),(913,262472305979671133941301526556),(914,1603406818917769252),(915,15053020595190753755202),(917,3383639),(918,1544804497485185075),(919,3318111),(920,292182262275129497289530671136),(921,10872717379),(923,104465954168995),(926,13355991172),(927,10872717391),(929,3137889),(933,3514721),(934,109962035494984),(936,139648849444990),(937,4686036011203349413976),(938,3416421),(939,11437535333329435811862),(940,3481957),(941,125355198283876),(942,1744450650320982405170890815881220),(945,89070911914012),(946,126454709911654),(947,1860053724232958002),(948,1878068122742439986),(949,10872717398),(950,100066430844982),(951,89070643478552),(952,138550613155964),(955,96723437352898582714703904),(956,139100503318701),(960,6899906537417474179206),(961,1393944955634238029669111417706056277599240196),(963,209465086230616),(964,1396149973036736550),(969,1031427131354554541),(970,1396149973036736534),(972,21104029971996780498509908616191320089),(978,119697676230353639839383581),(980,12148056108),(984,102262634897459),(986,837765198806908986),(987,118477608307068424572575750),(990,1148521271623344298),(992,14647012061241271173124),(993,1062973220876525708),(995,1148520721598988442),(997,12986944728738331762705),(1007,109961364316249),(1017,123155503849561),(1023,557133772990082832345339166854),(1025,7121294495048188510236),(1027,386269332112014665571836854288),(1028,109961632604188),(1031,99517413499000),(1038,846777897163325484),(1039,7969822190145161560209),(1055,1139541013222031412),(1060,68009087958339149318226040),(1078,128656552181818),(1080,26599061548916969174122513),(1088,103366442524716),(1089,128656552230976),(1091,544983936980631572),(1116,1711436586065584219),(1118,4686035998006323953693),(1119,1324114368627302439),(1120,1144053409278304382),(1130,6369444227231715122961091739967534),(1141,175926223028269),(1142,1441187618846335021),(1144,125356540370998),(1145,15436906617),(1146,119686534126683053747281926),(1147,83571004678233),(1148,842272647731642501),(1149,12986944725439058542621),(1150,12618009843965538787359),(1151,12618009843414642122777),(1152,12148056198),(1153,1013405584475791494),(1154,3416373),(1155,3088693),(1156,4464643538976615276576),(1157,3121529),(1158,15089733908562725355524),(1159,208915598770235),(1160,3449141),(1161,140754468831457),(1162,2150158270771006118228631549427716),(1163,77076068507949713904205980),(1164,169328482099220),(1165,169328750534692),(1166,1153060607928787101),(1167,176475307679764),(1168,176480140075096),(1169,36574359871296433486536729),(1170,3383607),(1171,2629943),(1173,9445602264933595521200),(1174,170982179258456),(1175,3416445),(1176,4612172460517820334109),(1177,209461327675424),(1178,169328750534676),(1179,3121461),(1180,37783433354950488090910740),(1181,1441205211435089945),(1182,20771662187728112083574090005259632685),(1183,1013416030708703366),(1184,9371846792941266739289),(1185,1387164214124494893),(1186,106390084249006641569333277),(1187,39216140836325772330354567397378334854),(1188,102816485245085),(1189,103366241058973),(1190,15705350308),(1191,1013405584475758726),(1192,101166882029605),(1193,101167217803417),(1194,125905155440772),(1195,3121467),(1196,11400484171913575448596),(1197,2548021),(1198,3547445),(1200,1031427680908771462),(1201,11843381705806361141307),(1202,139104127590520),(1203,15503769783),(1204,4685909891718796730393),(1205,139104060145821),(1206,1139536612423999645),(1207,106390158035981836896362528),(1208,544750443182392329141432254584),(1210,3449209),(1211,1139515171880231093),(1212,3383679),(1213,129757741351045),(1214,1148557008570163405),(1215,572025876515373101),(1216,4464643538976615301152),(1217,99516675170438),(1218,37783433305411993916342304),(1219,11843246596168339816480),(1220,4612172457769041264672),(1221,36574359871296432546979857),(1222,15369707684),(1223,101167352012952),(1224,2150158270771006118235229424582662),(1225,115457101795695840444506167),(1226,14966554779),(1227,797232252404760710),(1228,8301940162809621061767),(1229,1153060607593291957),(1230,8412440461270913384512),(1231,15839568073),(1232,837769047366082618),(1233,105563988983872),(1234,1441187618107924497),(1235,101715094208564),(1236,15369576612),(1237,15369535661),(1238,15369576621),(1239,2398355982999265583140),(1240,169328347611155),(1241,98966919217204),(1242,869294245496012936),(1243,7416419867933875028104),(1244,10872717432),(1245,2629933),(1246,1693419988264427607),(1247,125907571605613),(1248,85838345315523856779345932),(1249,15369576582),(1250,106114751643782),(1251,37783433354926297895436300),(1252,1139511872942612644),(1253,15369535651),(1254,106115154436232),(1255,106115154436246),(1256,101167352012950),(1257,99517413433464),(1259,105015240040582),(1260,855785096552407190),(1261,77078355922232001445683334),(1262,6789226074624954228872),(1263,96218878599304),(1264,208915598639163),(1265,1711437685778587693),(1266,101167217672326),(1267,106115221594269),(1268,1040432130243633288),(1269,16980418733),(1270,1139510223138218132),(1272,855784544783171718),(1273,279253417023684628),(1274,101166882250888),(1275,1148524020670529670),(1276,1715941283929243707),(1277,140754468479133),(1278,77379554481080115515695264),(1279,101167217746054),(1280,1153060607593193629),(1281,1031445275444060308),(1282,7416311779893550694536),(1283,842274297670394006),(1284,1148521271623278762),(1285,1148520721666203798),(1287,140754468429981),(1288,14093884496543493054526),(1289,125357211459648),(1290,1148522920890466438),(1291,4464508418342739378208),(1292,16980484269),(1293,125906699329684),(1294,11585104753182225391642),(1295,2398355982999265476628),(1296,544983936980459539),(1297,846779546565075101),(1298,8264961083725065166902),(1299,1878069770264682516),(1300,1139513522344337528),(1301,1396185707433091094),(1302,7121271969902220304520),(1304,1720444882952634419),(1305,11585127269531094761514),(1306,4612231004565740625940),(1307,169882936098924),(1308,729666711377092697),(1309,208915733127276),(1310,103367511432038939214929945),(1311,1153061707843117231),(1312,1441221704109449264),(1313,8523265057397478129798),(1314,2398355982999265525792),(1315,206716709838936),(1316,1876101),(1317,4612235524110300315736),(1318,4464503914742642090009),(1319,2555776747748960717202868393869318),(1320,1153027620230865041),(1321,869298094726373530),(1322,207261499015204),(1323,37783433354953237272592409),(1324,208915598770275),(1325,1396180759362289671),(1326,8523265057397478064262),(1327,4612172442925231693872),(1328,36573252963067569612496921),(1329,562985691509088301),(1330,217897094246408121622296969236),(1331,125907571605637),(1332,65288857168646558186635400),(1333,71636972302900499246719124),(1334,32154218092820564902849630935278565915110611746822),(1335,175926222888992),(1336,1441187619047448601),(1337,139650191532151),(1338,12986944727638820331552),(1339,127006345199799),(1340,14966800539),(1341,103366442524829),(1342,106115490029721),(1343,869292046472691846),(1344,11437373172956055093273),(1345,9371648620259916914713),(1346,169328482099236),(1347,26296534919090384597680153),(1348,104465954169007),(1349,1013420430231576724),(1351,93701122533612496628408345),(1352,29232106888804904921361410019384981129472417923088),(1353,1143983582705557529),(1354,1143997876692525145),(1355,93694961046369001565208601),(1356,11437512780696078565398),(1357,26598323611591230288461832),(1358,26598766324441800062976008),(1359,842272647731773588),(1360,76471310414177632592076863),(1361,26296534932601183614009369),(1362,16020111928430140967780360),(1363,869298094323564692),(1364,1711436585864273949),(1365,1711436584387567645),(1366,210560839303200),(1367,139650191573111),(1368,16624685518704097037041672),(1369,905324691983745177),(1370,1153060608666984621),(1371,14351864145614343290884),(1373,13909376508015984435222),(1374,905324691983745169),(1375,127006143783075),(1376,6936818041613744103564),(1377,131403183644834),(1378,4612235524110300184664),(1379,572025880273715288),(1380,11069113891348883546124),(1381,169334790332466),(1382,1148522920622030982),(1383,124826276843648976442286105),(1384,126457259958374),(1385,15436677241),(1386,9445602264933595480097),(1387,12214804599),(1388,5192928275965058066074050271379590),(1389,1153061708111863998),(1390,127006881472551),(1391,7969714099904672096277),(1392,1153061708246114494),(1393,1058450378654703789),(1394,918838790138994845),(1395,7969898764533436194964),(1396,127006345191605),(1397,12752183431),(1398,3137913),(1399,1058441031329284259),(1400,855787295844180131),(1401,2580789),(1402,102816485318804),(1403,140200014717072),(1404,93696104843578564000661529),(1405,1764762774112797123438590556241924),(1406,76170960599260626574221445),(1407,7121298999746791448729),(1409,9408902456312050704557),(1410,6288081817707545731848874188267570),(1411,517249968874847473924858459855352206852102),(1412,12215083159),(1413,140203505017030),(1414,15237848374478862467139),(1415,26598766346968594762637317),(1416,292180448849430017757340286998),(1417,106179065807071620372715647736749119029252),(1418,2251510887994791519974630409420804),(1419,262472608100405034160608231430),(1420,1720444884832018494),(1421,572013781887442992),(1422,7416329789343385321605),(1423,76472675527300427052908684),(1424,125357748330599),(1425,1720444883556614203),(1426,14093884482798926413883),(1427,292182262275129476396125175828),(1428,101167352037528),(1429,14093884482798926438459),(1430,119688341966159519812812806),(1431,124830113842996745295560791),(1432,4685765761137155244052),(1433,3501383072076922303766703468608220092350824471),(1434,139104127631589),(1435,66497782988262836897218700),(1436,11806488200064876650521),(1437,2398315447853504561184),(1438,1026921882258145380),(1439,1139539913710731452),(1440,7646782886665987351421507783270406),(1441,130857387204771),(1442,1720444884832018526),(1443,1720444883556638779),(1444,14093884494344268292155),(1445,1139536614571606189),(1446,36574359911841474718187549),(1447,1720444884563222575),(1448,14093884494344469569567),(1449,1860053724232704050),(1450,729669461498568728),(1451,8117540280463506178182),(1452,1441187618846138393),(1454,1585320401054588960),(1455,1139536614571606173),(1456,1441205211435089949),(1457,11585104751532957933594),(1458,12986944727638819971089),(1459,2150158270771006118239079124484100),(1460,819754096349077556),(1461,12148056184),(1462,93696104717477774434230294),(1463,1441187619047464985),(1464,76776124606957525323391133),(1465,1139536614571597981),(1466,15237542078024470020118),(1467,564532698138107373520033136656),(1468,425883413369146834369548369936),(1469,125906229436460),(1470,38388006895683750492110877),(1471,14093884496544902504510),(1472,15237560108913170620451),(1473,1441187618107891729),(1474,628911625031406149845175746576),(1475,6369374850604339645513806182055954),(1476,115457101795695841518247991),(1478,130857387352227),(1479,309054435489309509357263969192755336566393591541399558),(1480,11437512782895235981337),(1481,96725650673923516201844767),(1482,12986944727638819987479),(1483,1031443075414147225),(1484,66497856833787026402869393),(1486,169882935853115),(1487,4612235516959112183844),(1488,14093884496544365551703),(1489,77378373727307819138678941),(1490,842272647731773593),(1491,12618009847264073670681),(1492,1058448727910678691),(1493,9334903776744562966552),(1494,1387137825643929625),(1495,102816686710957),(1497,4685765758938131906580),(1498,128654404575399),(1499,76169337240737896247361660),(1500,144294678971646624732074253445688142643204),(1501,1441205211435089951),(1503,4612235522460361703474),(1504,869299194237894814),(1505,1135009372893569078),(1506,84628386437707053687554068),(1507,100617461981336),(1508,15503056935),(1509,1391679362986426418),(1510,89070710726776),(1511,9445602263833815285905),(1512,15705350341),(1513,1441205211434975257),(1514,15237542081323072151622),(1515,2555776747748960717201219126427654),(1516,633883637574137179581516587142),(1517,1139513522411446436),(1519,2576170576490284032236265043787782),(1520,9372085523308365701277),(1521,139104060022941),(1522,15839568045),(1524,12986944728738331959328),(1527,4686036004053637849120),(1528,208915733127269),(1529,1139536614571597997),(1531,106390084249006641569308697),(1532,238047824592932),(1533,314474553264218045378514632729),(1534,15369576485),(1535,171516769864796046878317748015293614186502),(1536,25502392427),(1537,517250301749810843667535316035428029693958),(1538,21103644591356310488466182758950109190),(1539,11364225794680527855669),(1540,65289410742128095838478472),(1541,8377618127575923848265120891322372),(1542,5192928275965058066074050271355014),(1543,419240837358325359305714266051415610802180),(1544,119997251088368065554096134),(1545,435579043897361967706576557386363226685446),(1546,4259921482563412648321592448472620445607854167),(1548,980563363679120083354257047618),(1549,208915598680141),(1550,208915598639195),(1552,229256563998828),(1553,1711436585126076507),(1555,208915598770227),(1556,99517413490845),(1558,208915598639149),(1559,2535571098588731946571302363709446),(1560,208915598762029),(1561,423332035604668458008967032172087485792262),(1563,869290396399935622),(1564,982954919004746136508650536964),(1565,99516339388460),(1567,12483076154),(1568,4685909891719199416349),(1569,10883930309550351187974),(1571,7969822189595405746312),(1572,7969817686545936883848),(1573,20936923117559486195339417478492135430),(1574,175928370536465),(1575,175926222757905),(1576,1445722006745423892),(1577,207266465685612),(1578,207261498900500),(1579,837736057117556761),(1580,14020912673430744506413),(1581,208915598630941),(1582,1693419988264427545),(1583,4612231007312170688537),(1585,12987079838376689066057),(1587,127008962298021),(1588,1711437685778554909),(1589,38388006895680451890389021),(1591,84628054328772927114387461),(1592,990902432094691476),(1593,990902432094724249),(1594,9334903781140932263999),(1595,1031432078418542712),(1596,905329640322924689),(1597,11437553315291882373142),(1598,1724948484660699181),(1599,1035933478955040817),(1600,106115154485405),(1601,105564659695665),(1602,1711436585126076493),(1603,14093884482798926389303),(1604,139650124783742),(1605,15369576629),(1606,1031434827935907973),(1607,208915733127213),(1608,66497856833787026402918545),(1609,828759100070363269),(1610,9408681751338913300631),(1611,12349530247),(1612,7563903741933061734533),(1613,815240603197677592),(1614,1153061705091317911),(1615,14093884498194169970782),(1616,101167352037535),(1617,12618144968447705677891),(1619,1022575348745992497062811754541),(1620,15973802147),(1621,103366442524805),(1625,1139540462862295197),(1626,102816686727343),(1627,869297544769233062),(1628,1153060608600219836),(1629,9445602263833748152454),(1630,14093884495443981221947),(1631,89070979162232),(1632,108863933055078),(1633,628941246924170598080312639648),(1634,1657385143259897873),(1635,114912388489360),(1636,109963243216948),(1637,7969822202240259268753),(1639,84628386433217747979804692),(1640,1153060608599883949),(1641,65288783480748355504734344),(1643,8032626513990533241755717719015430),(1644,15705145464),(1645,1387141124380139545),(1646,206716306989143),(1647,1711436584656314445),(1648,9371972910221762240575),(1649,1693423287000637465),(1650,1067482317055295675),(1651,6936818041063988297868),(1652,14093884496544902397999),(1653,8707709976289488380037),(1655,100067706183734),(1656,154484940767252),(1657,119997251088368065554128902),(1658,1135036313747824796),(1659,56826413320329801267052684),(1660,1396185707433091110),(1661,208915598860396),(1662,140754468577468),(1663,4685765758938132119588),(1664,2398315446753187569689),(1665,15906676909),(1666,16979959965),(1668,14093884498192760496190),(1669,15973540006),(1670,8302034751047790231709),(1671,138553766903917),(1672,7564011834922329342092),(1673,84628054283725385901482004),(1675,169334790348853),(1676,2580791),(1677,26296534919090384597655577),(1678,36574359911841474718187545),(1682,102816619602093),(1683,15237582626914528878645),(1684,77378373745328265700499616),(1685,1153060608667033787),(1687,7969849226587675009158),(1689,11806353092076055748637),(1690,828762947824410776),(1692,140754468380829),(1693,10604470301),(1694,229256563998765),(1695,1711436585125912605),(1696,208915598516253),(1697,208915598368813),(1698,93696104699460626273296406),(1699,20771398447066532342024390612902699014),(1700,284378992093234247449779208708134702832377378155773958),(1701,123615100264523036400721926),(1702,106115624263846),(1703,1441187618846335024),(1704,1139540462862295213),(1705,93998668479510228809474070),(1706,1153060605445210140),(1707,1441221704109482016),(1708,12986944728738331992096),(1709,121504357351452),(1711,9335083946570597466156),(1712,1139541013222129728),(1713,15503769735),(1714,1012654901366972714194714017796),(1715,810733705035423879),(1716,139103926198392),(1717,139103590490232),(1718,1917132),(1719,118761014403205),(1720,56826376431345803499569292),(1721,9372085530455996473470),(1722,58160661711664728167154769337147179033),(1723,15369347236),(1724,581861138236033145084582281222),(1725,140754468315293),(1726,16980459741),(1727,140754468831466),(1728,1035937872303824921),(1729,4686035980413466705965),(1730,1441205211434950681),(1731,3434420939639604184864141953612790400483901444),(1732,983017480915911197967628943364),(1733,1139541011544252536),(1734,139104127131768),(1735,139104126697516),(1736,1139536614571483293),(1737,175926222970927),(1738,1139539913710534820),(1739,990910678767476869),(1741,1148557008570163320),(1742,65976670953497),(1743,1153060608532775032),(1744,7969849226587675009144),(1746,140204712665245),(1748,140754468774093),(1749,139104127590604),(1750,140754468774113),(1751,1153045213423935648),(1752,869290396399902854),(1753,837735505751171127),(1754,1139531663614910584),(1755,76470941222587126853607445),(1756,15503786150),(1758,16980484325),(1759,16980418761),(1760,139104127385773),(1761,139102986404013),(1762,125357748330568),(1763,15302459513),(1764,1148520721598955670),(1765,15301812310),(1768,1139539363417530488),(1769,1693479911849508961),(1770,125905155424376),(1771,15503769763),(1772,176475173322772),(1773,129757741424773),(1774,119307280253029),(1775,230905965682733),(1776,176475576115236),(1778,7527127368818645770360),(1782,207266465685549),(1784,9372085523310244790460),(1787,119686534126683053747314694),(1789,163418362088262687799254237188),(1790,15302344762),(1791,125356406153268),(1794,12618104422856315822087),(1795,1153060605378101292),(1797,15436021861),(1800,1040457420286140552),(1806,15237582615368985927750),(1809,104465886814358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2402541,get4 s2402541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2402541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237c11989e910bd 0x2364687856f1476 0x227447280571352 0xdc28788bb0faa) (w 0x211c02a86410796 0x4640f787f90d56 0x28646a840f981e6 0xf2c01b817b89c6)) (q (w 0x37c548423380aa 0x1e7416182bb0e2a 0x1f5444e8b471636 0x8cc43b850f1176) (w 0x7e4417885f0712 0x7bc4d488d90436 0x46402a83cb006e 0x19043fc80f301f2))) (q (q (w 0x24621e2c6ab108e 0x24944828a2b15be 0x253c520870b0e1a 0x237c02f89df056a) (w 0x217c1198877078a 0x23640fc821b105e 0x68c4dc80571352 0x1f5c07980f909c6)) (q (w 0x19041e580370986 0x1fe4355884700aa 0x1e22079c11903de 0xc0a07cc223124a) (w 0x3c44928acf15ba 0x86e15d88f48233 0x29ea119c0e50ec9 0x1c5449d43c586ae)))) (q (q (q (w 0x32c6ec83d28873 0x16a43914475833e 0x125e02a8bfa88ff 0x11ee1c58afb08f5) (w 0x13ec62d82d90f05 0x241449782e71476 0x67c06583d30e1a 0x15560fa81fd03f2)) (q (w 0x30422dec3890f31 0xaf43c8867912ba 0xe2c60745cf93c6 0x3840b345df871a) (w 0x67c0658a1e8d57 0x1e3606589f28e3b 0x360a23ec60d08f9 0x3c45ba4799857e))) (q (q (w 0x154c2da8bd08fb7 0x20641088d76902b 0x67c0658b3091df 0x253e52480109253) (w 0x204a1a0c34102b9 0x304447a495f93a6 0x173c38a895d07b2 0xe344f181f90f22)) (q (w 0x155423a45cf8716 0x25ce6878bee8aab 0xbec072898f1371 0x2a0446449d3841a) (w 0x277e19183c493ab 0x27be0728af11371 0x16862d885a10e4d 0x25c6140835b12e1))))) (q (q (q (q (w 0x177e0fb81f10bbd 0x26e2506c4d10b41 0x108c46f4a1f81ca 0x18343ed8119145f) (w 0x30a44094a8d896a 0x2a3438583d3033e 0x211c10a8799105e 0x109c078860b0b7a)) (q (w 0x22b445d889d1192 0xe2407988e5076a 0x34022dec3b710be 0xbf2305c2bf03f2) (w 0x2caa548c0e306e2 0x35b2556c1ad155a 0x13c45b94ab9967e 0x2b7e2b7876495bb))) (q (q (w 0x2522580ce1d0e15 0x2dd64098b5b96d6 0x27940728bc71371 0x2e9a5c5c7d70646) (w 0x1cb66a98a810e5a 0x217c5cdc38901e2 0x2e9e27e80f30be6 0x23aa5d8ccbf12e1)) (q (w 0x2ef61c181f91bc2 0x138c5eec9650c7d 0x16f41da835917cf 0x121c02e869897d7) (w 0x7c4389847b0082 0xafc68083d9161e 0x237c065819f096a 0x22b445d889d12ce)))) (q (q (q (w 0xd7441784271192 0x3cc2de835f1026 0xe2442f8beb108e 0x1a6658c88de890f) (w 0x1c2c54685cb10bd 0x109c46488ad07a6 0x3cc065819f105e 0xd7c4098487108e)) (q (w 0x2f9c5f585bd06ba 0x1ba2243c5bd076a 0x1d222e5c4fd17aa 0x121402e81a50146) (w 0x6960d68041057a 0xbb40fb81f108f5 0x108c06581ad0b96 0x69625a84fd034a))) (q (q (w 0x108c0d28b0116c1 0x75c42f896711be 0xd7c423882f1026 0x22742de835906ba) (w 0x12d421388bb0faa 0x190430788ad1192 0x69624388d301e6 0x5440658ba7108d)) (q (w 0x1b241bd83450262 0x6b427e851f0e9e 0x1d3c38a8b6101e6 0x37c42678d5b0a3e) (w 0x234c0d684fd034a 0x16f431383cb090e 0x232425a86410c1e 0x1a620d2c8ad01e6)))))) (q (q (q (q (q (w 0x25e4546885f12ce 0x232445683d30e16 0x21dc3108383084e 0xdc4409819f034a) (w 0x217a0ebc0f30b7a 0xf443858a8d0be6 0x232445680f3057e 0x69443b8383084e)) (q (w 0x75c2718d5f03ae 0x2dc20ebc5bd076a 0x234c62088131ab6 0x16f431383cb03ae) (w 0x69443b86411192 0x2a344b3885e83af 0xafc58d870b11be 0x232445680f311d6))) (q (q (w 0x69443b8383084e 0x77c0208afa88f7 0x31bc08a810f0536 0x25e435b83390c8e) (w 0x29c4385870f0dfe 0x18841c184b508ea 0x204c065819f05aa 0x3cc23d882f06e6)) (q (w 0x232445688bb113a 0x21dc2de86410c1e 0x75e0eb8847034a 0x2d2a242c3831559) (w 0x75c23d882f09c6 0x69443b848511a6 0x16f407988c9076a 0x2d1c35d88d6834b)))) (q (q (q (w 0x1c2c3868979125e 0x81439e41d78c42 0xb0c22a447b842e 0x15541ec85a5071a) (w 0x1e444ae8715033e 0x25fa243c6150d76 0x179c35d45558b9e 0x27022d2c61500aa)) (q (w 0x1b241ec8455012a 0x289c3c8870d12ba 0x25606584db18d2 0xc0a09dc13b029d) (w 0x29b22decacf1792 0xa043b245cb8ba2 0x2e6a2e8c82d0b9f 0x9da2f3c4b109fa))) (q (q (w 0x1cb234ccbd31376 0x35f431e472d89fa 0x3c4258872c8e93 0xe340d680948e5b) (w 0x379443b40958716 0x26e24ddc37b0706 0x2ba470549c18452 0x27fc4094a6d86f6)) (q (w 0x29b41e9819f0646 0x1e4438a87d701e6 0x217a536c8e513c6 0x2a364728a6d0f32) (w 0x2a3441783550be5 0x19043078646955b 0x26e430181d6959f 0xbec40980e51672))))) (q (q (q (q (w 0x17cc191820d06da 0x19041e58aad10ee 0x2a3441788e501e6 0x67c4b941d791b2) (w 0x217c1068c291026 0x3cc546882f03ae 0x204a0ebc8e511b2 0x22743ea88bb090e)) (q (w 0xe0c43b8da101e6 0x20bc0d284c106f6 0x23940eb88470aaa 0x22743ea88bb11b2) (w 0x75c42385a501e6 0x23920ebc8d911ca 0x82c4d44487991e 0x177a105c1d7034a))) (q (q (w 0x32c1ec82ed057a 0x22ec3ea889d033e 0x272c65f45a581e6 0x16944098a8b0bbf) (w 0x121c3c8871512ba 0x121e0d281d70826 0x1696417821118ed 0x6940eb8413090e)) (q (w 0x121c4bf88e4890f 0x6940eb84130b4a 0x75c105884683af 0x277c595887683af) (w 0x204c4f1878512f2 0x234c47288c918d6 0x204c61d84ab03ae 0x234c47288c918d6)))) (q (q (q (w 0x217a105c4ab03ae 0x2324307820b0bce 0x75c46980f30c82 0x23242588c6a8417) (w 0x21dc6d08813090f 0x75c469837b0706 0x20bc10588e501e6 0x22f44af420b94da)) (q (w 0x23940eb88d30416 0x2322105ca6d105e 0x179e30685a58e5a 0x234c105885f0712) (w 0x2fe2105c0f303ae 0xac3c887c103de 0x23c0248c03165a 0x59c009813d03b2))) (q (q (w 0x103c03a89b902ca 0xa041ad89bb197e 0xe2c4098877099e 0x31ac2428985071a) (w 0x12ac46484fd092e 0x18540d281030796 0x20bc0eb88d3035a 0x239410588470aaa)) (q (w 0x3cc44e87d51176 0x21dc6d088128093 0x234c1bd8383012a 0x211c2aa882f03ae) (w 0x1f5445d88e50416 0x12602480f3113a 0x211c02484971191 0x234c47288d90416))))))) (q (q (q (q (q (q (w 0x2632024c0f303ae 0x2563eb8a4912aa 0x121c46941d98092 0x82e07981d711ca) (w 0x261426785df0939 0x204c46484b109fa 0x234c0d686150416 0x104c47280f303ae)) (q (w 0x1260ec81a50092 0x1220ebc0f11191 0xd6431f41d99542 0x2e344c18b568417) (w 0x2d1c56788df0b8e 0x130427187d70c42 0x1c2c4bc81a50092 0x3cc0cf81d907ae))) (q (q (w 0x7660248a2910ee 0xf5e15f8779105d 0x35420ecc04903b2 0x20bc43b84879b1a) (w 0x211c065860b1662 0x3cc0cf88d903b2 0x21da0ecc04909c6 0x31d41ac83d512c6)) (q (w 0x3cc0cf88c90092 0x17cc469804907ae 0x18f46688d6887af 0x21dc24288c8892f) (w 0x1556258896e890b 0xf2c335860b1c0d 0x21dc02480f30c82 0xf5c42380cb1662)))) (q (q (q (w 0x2364079819f03b2 0xf5e1b885f283b3 0x177e02481d91026 0xdcc43b8bbd105d) (w 0x153a2f9c04906be 0x2a2c172840b0bfa 0x1c3406089050eaa 0x3432205c3d90dd6)) (q (w 0x3fc2868235091e 0x21dc511840b0326 0x7e42b78bbd11be 0x1f5c0818641057e) (w 0x18fc2ca80f30982 0x204c2ef88470be6 0x189c0ec8d5b11b2 0x362a11ac049034a))) (q (q (w 0x18fc11a882f0bee 0x23642ef88470be6 0x189c0ec8d5b1026 0x2f8424242358092) (w 0x12407986410796 0x764409823511a6 0x8d64b2855083b3 0x6940248d6b03b1)) (q (w 0xafc5fe8d0083b3 0x1c2c49289d48817 0xe240798b39090b 0x21dc16d83711026) (w 0x76442f804906b2 0x32c0eb8bb28aa3 0x217c07985f31026 0x15462a8884703b2))))) (q (q (q (q (w 0x237c46480f10b79 0x290438589250ade 0x217c1c480f3057e 0x154431f8d8f03b2) (w 0x7e44d745518092 0x138c2d288d28b7b 0x18341c480490aa2 0x3ce07981d910be)) (q (w 0x236420982350091 0x15ec024c1a501e6 0x6962a68a3a81e7 0xbb20eccd890ce9) (w 0x2f2c49a423583ee 0x93c519454d85aa 0x16c4318424f85c2 0x25d467d861285c3))) (q (q (w 0x1d7c3b08551925e 0x169615f85ab0be2 0x177e4c885e91705 0x25622f9c56f11b1) (w 0x185c2ef45fd81e2 0x5bc68945df8c32 0x183e3c585e88c07 0x1c32375c2c30d01)) (q (w 0xabc0464755944e 0x293c6e4808f15d6 0x1d7e17f837b10ee 0x2f5a05bc45f016d) (w 0x26023b0c1990352 0x177245ec1a90586 0x35b24b1c5910556 0x196467e863b0b1a)))) (q (q (q (w 0x25ce535863e92df 0x1a2a4c6c20d05f9 0x1d1428f49af80ba 0x26ee2df86388e8b) (w 0x322417b49cb89ce 0x28a615f882e93bf 0xf4438685510e1d 0xc0a2a8c2bf0b56)) (q (w 0xc8c64b4a6b852e 0x24ce499862a94db 0x24944978c271501 0x16ac1e8870b0e1a) (w 0xee418b4a8d857e 0x2ab639d85049543 0x21d43e987811059 0x153630d854c959f))) (q (q (w 0x221a575c6110fb5 0xb544264b0185a6 0xee44b74b1985a6 0x176c32c496f86be) (w 0x91a595c08d159a 0xf4a598c9d70156 0x17ec35d47558eaa 0x1c34492892f060e)) (q (w 0xb544434b398e16 0xefc1e087b5168f 0x3c437a47b58772 0x59405381608deb) (w 0x2dc6681855896af 0x2e0e1dc89950cb5 0xc7e11683bf063d 0x43a5c6c1fd1871)))))) (q (q (q (q (q (w 0x246437886b903ae 0x1e525cdcb5b108e 0x2ece1e98ba7924e 0x19e412b809104f1) (w 0xe141c381f10db6 0x2ecc54281d91802 0x24bc5ad8847018a 0x1c3400b86e1120a)) (q (w 0xafc2d583d9153a 0x22ec3ea83351736 0x75c41788e5113a 0x184051401790be) (w 0x314607891508a2 0x7c40fb86190216 0x24646008385070e 0x211c5d98a850c56))) (q (q (w 0x24144978b5b0c62 0x16ac1ec870d0e22 0x23940eb8017057e 0x22ec44e882f10be) (w 0x17f448c40178faa 0x24624283d280c3 0x21dc42f837d05b6 0x255402c4017802e)) (q (w 0x2c4452487d70446 0x211c16980550206 0x22b421184b516b6 0x42e5d388ea8147) (w 0x121654281f7181d 0x28e0eb80a31191 0x26a424e8205197d 0x139405180950826)))) (q (q (q (w 0x26a402c409591a6 0x29244dc82050456 0x256081809511be 0x1b9418488bf04ed) (w 0x250c37486ef124a 0x25446c856f03f2 0x42c1c288f50daa 0x1541698a290b56)) (q (w 0x40c5ad88470666 0x22ec3ea80170796 0x217c0eb88e5105e 0x24bc385826e802f) (w 0x186c37b89250e02 0xb6c1be89d5012b 0x2394417801710ee 0x78c12b401790be))) (q (q (w 0x2a140f884848147 0x9f40ef825684df 0x18ac2ef845b04f2 0x121661885ab0c62) (w 0x42c4758105123d 0xb6c0d680908bbf 0x2465ad887706fa 0xaf4583893704dd)) (q (w 0x26222fec387070a 0x18642d0891509ae 0x31433a890d1832 0x246461881f103ee) (w 0x1c34482892f150a 0x9ba36dc1ad17a6 0x3b4486c70d120a 0x30cc2fe830707a6))))) (q (q (q (q (w 0xb4c36d82bd056e 0x2394048884700aa 0x22ec44e882f10be 0x5e00b81ad0faa) (w 0x246488870f1b09 0x17f65e98c4d160d 0x1b6e17380c503b1 0x18c42fd84d70e42)) (q (w 0x236248fcc310c56 0x244c54281f912ca 0xf1c37b89050cbe 0x21dc42388c906fa) (w 0x217c32f8a0f1402 0x25560a186271ab6 0x2d6c43b8a871191 0x234c0d6885f057e))) (q (q (w 0xd7c5ee49d592aa 0x42a500c37d10ee 0x189c6ad8a0103ae 0x244469410b8286) (w 0x7e4542495592aa 0x280408588d89403 0x217c4ea884712aa 0x27fa00bc017105e)) (q (w 0x1c8a085c7d70646 0x30042f8861908a2 0x1c4449786a30c56 0x11464c483d90e1a) (w 0x29241db8dd51351 0xb9c066891e876f 0x17ec30c8905125e 0xafc6c28a570e1a)))) (q (q (q (w 0x13444c2491f8b56 0xb9460885fb0e42 0x1f0436d4955835a 0x1c8430c8c188db7) (w 0xede1db801693ab 0xf4413b829911e9 0x1e4438a86e707b2 0x7e42d78c591822)) (q (w 0xf643b083d093ff 0x2444372870f04ee 0x190451489ff0dde 0x227445d87d505fe) (w 0x42c42381f90b5e 0x1d864728335105e 0x21dc30d8a371235 0x211c0fc85af0ec2))) (q (q (w 0x236441788e50216 0x154a085c017076e 0xede48d81ef12ca 0x17c457d85cd11bd) (w 0x109c241804112ce 0x232444e88bb115a 0xeda241c9a90083 0x211c6c2870d120a)) (q (w 0x2dcc43b88d307ae 0x22b21dbc4f11b36 0x23c03285390a22 0x234227845f1b5e) (w 0x176c2848cd91206 0xe0432c865b15b6 0x1f540a183cf06f6 0x2b6a032c8bb0fae)))))))) (q (q (q (q (q (q (q (w 0x36bc6068cd9077e 0x64c2be88ad0982 0x9dc46f824d00ca 0x1c3c15f856f04fa) (w 0x1bbc48886b90dca 0x165443b891b0de2 0x1f5c32f891312de 0x1a62032c1f909e2)) (q (w 0xd7c3de824b057e 0x21dc048891a879f 0x19446981f9079e 0xf5c42383b711b2) (w 0x42c1db88d90b4e 0x18aa00bc017105e 0x24944978cfb0eae 0x2461e9870b0e1a))) (q (q (w 0xb7c3388d4504f9 0xfc061814d0d2e 0x249454e810f10e2 0x1adc38686e10e16) (w 0x36740cf83d90e1e 0xe141c38c8b115a 0x18c467d81d70122 0xafc1ec870d125e)) (q (w 0x217c44e88bb0faa 0x23942d5882f033e 0x29ba01fc82f1026 0x2464061c9110e1e) (w 0x217c01f88470196 0x20bc00b8813033e 0x42e25888c8807f 0x9f413c81f304ad)))) (q (q (q (w 0xe141c3869f00ba 0x75c3938b390dbe 0x1b8449784fb19f6 0x262438684dd09aa) (w 0x1f5415f8a6307b2 0x16bc0cf889d1176 0x12d403189ae829b 0x53446c41f384fa)) (q (w 0x217c40988e5007e 0x232201fc017105e 0x53642f88771a36 0xb7e08784b51159) (w 0xe141c381f3021d 0x2a944f986b90dca 0x28040fc86f10dde 0x32c4648d9b11b2))) (q (q (w 0x5341ac884705a6 0x244c27185950c7a 0x217c45d865f03ae 0x29aa0a6c2bf033e) (w 0x1741a1868b06f6 0x15f434c827d0496 0x7bc10a88d90b4e 0x32443b835905fa)) (q (w 0x2a1c47e8a9d0182 0x232407884b1199e 0xafc0cf885f1176 0x1b84385872b124a) (w 0x361438786b70e1a 0x2322064c14d11a6 0x32442380cb199e 0x234c6c2870f0d6e))))) (q (q (q (q (w 0x20bc42f8813029a 0x24d201fc03f002e 0x1e92064c9e1126e 0x7dc482892f0db6) (w 0x16ac1ec8d010e1a 0x2f1c4c189e4829b 0x28a40a641d78646 0x40c4728b8b108e)) (q (w 0x227445d87d5007e 0x5c409819f105e 0x1f5c08181d6829b 0x92c5c187c683af) (w 0xbb437786e504ee 0x259446c82bf03f2 0x244c31e859506ea 0x211c41783cb09c6))) (q (q (w 0x166c205804083e7 0x13e447d80eb122a 0x1a8c3a5810f022a 0x1c4c0f888d90d6e) (w 0x182c587870f0e22 0x12c415f8d851a02 0x211c06581f311a6 0x227445d87d503ae)) (q (w 0x2324409819f105e 0x24542cd84828083 0x23640f781f101d6 0x2c3c680810f022a) (w 0x75c42380cb0c16 0x1a8c3a584f911f6 0x1c3c38887130d6e 0x234c25882bf1b0a)))) (q (q (q (w 0x23240a680410cbe 0x22744178813033e 0xfc00b87d51176 0x2b44cb8240802f) (w 0x1060658918807f 0xcec09c84cd0945 0x13944b888770c36 0xa045d840ad9026)) (q (w 0x2f444d5414d89ca 0x260a0ebc5650baa 0x9de1068a9f157e 0x343c13b8db30121) (w 0x1f5c2bb88df03ae 0x109c472885f01e2 0x257c0cf88c9115a 0x2a7c578898283af))) (q (q (w 0xdec1be887706aa 0x23644df809084ef 0x75c13b83d31672 0x18443eb895f033e) (w 0x83442f88c901e2 0x27bc54f41d791ca 0xdec1be887706aa 0x1f5c481814c84ef)) (q (w 0x22b40278b1c876f 0x83c52488d90afa 0xa0465f89b900e2 0x13e1be8877002e) (w 0x316c6178d3f0bd1 0x2444387878b07b2 0x13c40980cb1232 0x22ec3ea8bb3070e)))))) (q (q (q (q (q (w 0x18aa1e7c8e5113a 0x1c04497870b1a92 0x21dc37b89250c36 0x234c027814d078e) (w 0x67c0cc81ad1026 0x1f5400b83cf0326 0xb4c078889d1176 0x23240eb884711ca)) (q (w 0x27ca027c85f002e 0x32c1be88c901e2 0xdbc1ae884710ee 0x13c6bd8813092e) (w 0x274a0ebc01710be 0x1e0a1e7c1030646 0x161c05d84cb019a 0x246c4f0862b03be))) (q (q (w 0x24bc19c833b126a 0x1c2c38686ff120a 0xf5e16a861b07a6 0x150c129858b0f09) (w 0x94e30d8c010b32 0xb3414382110be5 0x176446f808d00da 0x102e56d85910b1a)) (q (w 0x21404183b70a15 0x952241c7d70f02 0x132c2a6833f03ca 0x300431586dd185e) (w 0xb0c37f878b0102 0x32434086e91222 0xb5430d8055126a 0x77c382833e83cb)))) (q (q (q (w 0x150426584170d42 0x1a5c39c867109be 0xb5430d80550d3e 0x343c108828684ab) (w 0x15043b344178b2a 0xb0c3c286970ce2 0x237c20b84510c56 0x23459582c50556)) (q (w 0x227445d87d70faa 0xaae472861b0b8e 0x1d415581c9166d 0x21dc0a1865919b2) (w 0x196c28484e50a1e 0x19643eb85090816 0x94c33842ab8cb6 0x261a129c6971322))) (q (q (w 0x13441298c4d0912 0x234c258898509ae 0x30406680c50556 0xb541bf838103ca) (w 0x9b424188770c36 0x15444e88bb0faa 0x232447283cf108e 0x196c27b86590b8e)) (q (w 0x9643e3425386f6 0x1d7c0478187011a 0x1f5c3ea8641149e 0xaae43b82ff1176) (w 0x3a413f87c305bd 0x1bc0b987c7068a 0x196466c85dd1706 0x23442388130196))))) (q (q (q (q (w 0x1be32d85090fae 0x2454360801b0275 0x137416c813b8cee 0xb9c6008c5b05ae) (w 0x1b14482892f144e 0xa4c1ec8d010e1a 0x22ec3ea81030556 0xc7a0b9c0cb113a)) (q (w 0x2d9a13fc259192a 0xbb46008c5b0036 0x2414497814f05ce 0x1bc22786b50d8a) (w 0x227445d87d519b2 0xaae42388130196 0xaac2c889950f8d 0x2324284817302ea))) (q (q (w 0x204c1bd86590cb6 0x21dc13f83cf108e 0x289c3a241738206 0xaae06584db0962) (w 0x7961bf838103c9 0x32c15588d302e6 0x196c27b82531026 0x227445d87d504da)) (q (w 0xdec47283cf108e 0x28bc25041739192 0x22b421384b512ce 0x1aec46c82111352) (w 0x1ba4488872b0f16 0x232430d8055126a 0x336403a8b3684a7 0x234c0a684e505bf)))) (q (q (q (w 0x94c060840b1026 0x196432d84f70a12 0xdec1e788470fae 0x204c0a6887711ca) (w 0x64c0d688d3033e 0x132426f417382e6 0x53a129c0c904a6 0x164400d87c70262)) (q (w 0xb6426e806f122a 0xb9c3aa88d305ae 0x32c155847518b6 0x232413f84831026) (w 0x196432d8c0109ee 0x1b14482892f0d6e 0x21dc386870f0772 0x9b408183d707a6))) (q (q (w 0x211c44e88bb0faa 0x75c0b988e5079e 0x351c315406f802e 0x1c3c3c5833b07a2) (w 0x32437489110dfe 0xaae16a861b126a 0x196c284840b05bd 0x1a7216fc7d70cb2)) (q (w 0xf4415d8c0f03c2 0x1bfc488870b1236 0xb5430d80550e06 0xb7a18fc2ab019a) (w 0x4c40af806d159a 0xaac060831f0676 0x53443b861b05aa 0x6b440988d309ca))))))) (q (q (q (q (q (q (w 0x64c0cf81990352 0xf3c423817300de 0x1f5c3ea801711ca 0x1be0eb889d1176) (w 0x5ce4e58d8b1225 0x1bc6b489bb19b1 0x16c14342df802e 0xbb40aa82b503de)) (q (w 0x1c544ae86c907b2 0x18e4267851f0e9e 0x12c416f85b70b22 0x196432d84f71192) (w 0x204c065819f06f6 0x211c0b988d31af6 0x5c0eb806f0ef2 0x1c344828934850f))) (q (q (w 0x234c14382df9276 0xd74065887702e6 0x35ec24b88471026 0x5c0eb806f0ef2) (w 0x32c424881280df 0x256448c41738182 0x29c401e830a83af 0x3284074837b00d2)) (q (w 0x26e411489d10e6e 0x204c06080e5033e 0xc8c1068c2905f6 0x9fe13f83b6850f) (w 0x9b413f81e510ed 0x79644e88bb0faa 0xb941618b81181d 0x1e4438a895d07b2)))) (q (q (q (w 0xc2e16a80550f0a 0x95421182c30e61 0x109c25a896711be 0x1c8c2648055115a) (w 0x2784600862b0b52 0x2274464861b0616 0x343c4d687d51176 0xdfc1c0830b0c56)) (q (w 0x31413f88770c36 0x40c40981e5019a 0x211c44e88bb0faa 0x79628788e5050e) (w 0x5440a784dd00cd 0x293c55b81750d22 0xb0c16b82d90032 0xbb4173810d0576))) (q (q (w 0x257434386c907b2 0x19a185c0cb0e2a 0x13543074067802a 0x324340891109ba) (w 0x293a1dbc9350702 0xf621e7c2bb0586 0xedc38a830b17fe 0xb5c09d430b8196)) (q (w 0x241451382e709ba 0xf64680870d0d8a 0xedc07580ef079e 0x26a445640eb8196) (w 0x18ac5938d0f096a 0x10a077c8e50bf6 0x116c00a87270d1e 0x43c0a78151096a))))) (q (q (q (q (w 0xb9c37886b90d0a 0x343a00ac0cb154a 0x17ec077862b0422 0xf3c0ba817d002a) (w 0x32c1db80550586 0x1e446008c5b01d6 0x2274472826d0616 0x5a200ac7d51176)) (q (w 0x137408682d705b2 0x241451386b705ce 0xf64680870d0e1e 0x300462d80eb002a) (w 0x32c464830b0f22 0x1f54136864103ca 0x211c17f889d1176 0x239400b804f050e))) (q (q (w 0x5603783cb0cda 0x1e2c31585a904a5 0x239430d89351222 0x25745c0891a81d7) (w 0xb5402a87850f22 0x9542138cc081df 0x343c2d482111352 0x1f5407789e10c56)) (q (w 0x239430d889d1176 0x3ac06680c50cea 0xdfc47a87b70e2e 0x204c469814d10ee) (w 0x67c0cc81a9035a 0x22ec3ea80150326 0x13c1438847113a 0x316c3c14015802e)))) (q (q (q (w 0x9fc25a8c6f1026 0x343c4d488ad1192 0xb5c16c81ef0c56 0x40c17382ed0bf6) (w 0x227445d87d504da 0x1adc600817311ca 0x1c3c1dc8905125e 0xf5c1e988770e1a)) (q (w 0x227445d87d504da 0x5c0278287108e 0x19d2075c01511ca 0x2b448d86bf03be) (w 0x1e143c8872b12ba 0xce402a889d0faa 0x53443b82d50c36 0x132c23f40ad9026))) (q (q (w 0x278460080ef8c56 0x143c18f833b015a 0x33406082d50c36 0x53443b82ab018a) (w 0x1f5445d889d1026 0xaac08281091192 0x6a4409814d10ee 0x3ac0c9819f0332)) (q (w 0x211c44e88bb0faa 0x239400b804f050e 0x1bc1e5866d002a 0x1b5c2b08224802b) (w 0xc0c47e82dd0102 0x249439587db1502 0x299435982bb0586 0x184407884b1021e)))))) (q (q (q (q (q (w 0x6b445d87d51192 0x9dc037865f11a6 0x543bc885f041a 0x3044c6404f802e) (w 0x5400b836f009e 0x148c27c8d78809f 0x121c2678d5b1ad2 0xdf435b88770e8e)) (q (w 0x1bd40878385070e 0x189c44e87d501e2 0x121a040c4b1035a 0x2b61ae8ae31ad2) (w 0x2644311853d0d41 0x25743a588fb09f2 0x1a0449a82c30de2 0x36d440989eb11b2))) (q (q (w 0x6b444e88bb0faa 0x234c46484b100aa 0x19a075c84705aa 0x1d2c349815511f6) (w 0xb0c37886970d0a 0x356c34089351536 0xdfc1c080eb099e 0xdec056887705aa)) (q (w 0x189c45d87d504da 0x211c46484b1035a 0x5432f88d3009e 0x2b2033c01700de) (w 0xb7c43b40ad8772 0x20442f8067015a 0x5c02788c9108e 0x1bc00a865f11a6)))) (q (q (q (w 0x189c02788471b6e 0x154a00ac017002a 0x97c14140178b6a 0xd6c038802b15fa) (w 0x24bc583893a8057 0xaf43bf87750e2a 0x6b425e8a170c26 0x1b64242404f8c0e)) (q (w 0x1edc38a86e7125e 0x12a2033c77f0eea 0x16c4391406f96b2 0x278466d862b0996) (w 0x1dfc4ae861b04e2 0x2063ba892f1862 0x184c1c2838700cd 0x181c25b8a8d142e))) (q (q (w 0x424309406794c6 0x25744ba83d91232 0x181c3c8878b0e2a 0x9bc3718484815b) (w 0x1edc1c381a90db2 0x298c6c988eb07b2 0x3142688bb881d7 0x356428f8955019a)) (q (w 0x4260d6817d0c06 0x293c36d80cd1269 0x24ec61881090cf2 0x2574343892f0e96) (w 0x1df415e82b70e2a 0x184c4c0877f0eea 0x42625e81ad00aa 0x442b485750fa5))))) (q (q (q (q (w 0xd0c11c8ac30e7a 0xd5c101821314f6 0x2ab4251413b9292 0x202c07884b70d36) (w 0x22e4251414d901a 0x201c07884b70c32 0x11040a6414f901a 0x5363d18c31029e)) (q (w 0xe140a7c2b707a1 0x5ce28284a282d3 0x132425141e58c32 0x18b431585a1041b) (w 0x1a6c34f873b03ca 0x1cfc30480f10473 0x80c109841f0e66 0x190409d894906f6))) (q (q (w 0x1dcc39589250a1e 0x33bc4a442538c26 0x41c49e42559002 0xb6c1be8095060e) (w 0xb6c54b40958c36 0x21ac15f8066820f 0x19e43788670f66 0x12dc3ef8c8b1b95)) (q (w 0x1dfa137c1030c26 0x2b5c13782778d5a 0x80c1098a3884ff 0x5a40a6894904a6) (w 0x1dd43958715125e 0x19c13787730efe 0x143c3208103012a 0x19e0d48199033e)))) (q (q (q (w 0x4ec4978bc30c55 0x1544309837b0eea 0x215c40085ab096e 0x2b5c13f819f00ce) (w 0x25620384a480cf 0x8e42388473094d 0x1eac1698a5a8277 0x24bc04a81690276)) (q (w 0x1dd4492872b0e2a 0x12dc30987730efe 0x7dc608414d81e2 0x241460342398db6) (w 0x2624462870d099e 0x21042d5857b07b2 0x12ac25b87df1906 0xf2c08182770c26))) (q (q (w 0x3ac1c2890c84a7 0x225442080ad0bbe 0xf2c3e28c831166 0x6a40a681a90332) (w 0x122a056c2530332 0x18c422d85810e52 0x24bc13c85a50472 0xa64150895d0dce)) (q (w 0x1dfc3ba8081149e 0x22f430985510332 0x26a445740819212 0x6a42e9414d8b02) (w 0x230c078813a84a7 0x225209dc8970f92 0xb4027840711fe 0x1dcc39581ad16ba))))))))) (q (q (q (q (q (q (q (q (w 0x1df43a5877f0d0e 0x2dba137c6070c26 0x9bc09d4277870e 0x1dcc395816904a6) (w 0x1c5413b8775125e 0x40c3f986130efe 0x17f449d413b8c0e 0x1e9c41088251052)) (q (w 0x24bc3bf87150276 0x40c3f986130eea 0x251412a42538c0e 0x190419a8a4f02fa) (w 0x1ba12ac8550f5e 0x1d2c12a884d1786 0x21443ba877d125e 0xaf40d688550f5e))) (q (q (w 0x1c5449d8bd3056e 0x2b2037c6130efe 0x190409d850f00ce 0x2de2056c0150c0e) (w 0x18ac31685a9041a 0x300434d873b03ca 0x9dc28788bd1b26 0x20943d3864104a6)) (q (w 0x1c543b9872b01e2 0x184c3ba892f0efe 0x543038827096e 0x289403740ad815a) (w 0x206c033810310b2 0x1be25b885680cf 0x20209dc45b04f1 0x1bc2d582bf0212)))) (q (q (q (w 0x214432080671066 0x2b5c40d88550f5e 0x44a033c015015a 0x3742fa408182de) (w 0x44e69e87748213 0xc3c0f6858f04d1 0x334c095416f877e 0x79603387708257)) (q (w 0x24bc4ba8aa90c25 0x148a106c70d0e1e 0x2aa43c7874b0bde 0x2f4c26d81ad0c26) (w 0x35d2129c4bd041a 0x1a6c52784070e76 0x185c0be80a11322 0x2fdc2918b5d08a6))) (q (q (w 0x2aac62d86310c5a 0x1a1c497874b005a 0x1dfc3ba877d0e56 0x2f4c14982530ee6) (w 0x12f426d820d158e 0x3c404a40a1835a 0x185c30d89910742 0x1c1c318862d08a6)) (q (w 0x1cac28386050d36 0x148c3ba892f0ee6 0x1a1c016869b0e76 0x147c0be8b5d0efe) (w 0x1df43a581ad097a 0x12f452a8612812b 0x30c460c425380aa 0x192c1498bde84ab))))) (q (q (q (q (w 0x15ec446426f8c8a 0x268c102827f9112 0x16044464287804e 0xb6627e8a3c8557) (w 0x191a16ec0550962 0xa6e1ca83390536 0x35b216fc0150ff1 0x24845b04303881e)) (q (w 0x69c1ec430b8092 0x97c1638288861f 0xc7e16a8942858f 0xf441e981970bd1) (w 0x135c390439598b6 0x35b21d0cc310c62 0x13c465943b79b2a 0xb0c15d81b2879f))) (q (q (w 0xcec0bb864887af 0x15ec3fa4177872e 0x18046f68612872f 0x1e140d282e4880f) (w 0x270c1cb41a58dd2 0x102e02487a10fbe 0x191c1e885e31475 0x1dd44bc8715125e)) (q (w 0x12430087730efe 0xa043f144178c2a 0x11060d08b7c883f 0x333a228c3571009) (w 0x186c3b344538196 0x11fe3108b8888eb 0x2332241c01f181d 0x15ec4734485802a)))) (q (q (q (w 0x2332245c8dd090f 0x239c44882bf149a 0x205c072875108ca 0x125e06e87fd01c6) (w 0x125c418836f1b85 0x15ec415449789c6 0x12961b7882f1916 0x35b4042848d08c5)) (q (w 0x138c260858f04d2 0x9a6055843c810b 0x11844fe848d08c6 0x75613481d488c7) (w 0x195c56c81910a4e 0x138c32f82af0cb2 0x163424d800f0982 0x244c0f684631ada))) (q (q (w 0x9a626084e30cbe 0x346c3b68a6d0021 0x1d8c4d1876b057e 0x21413489a11936) (w 0xdbc1ac82f3094a 0x197c489863d1336 0x37407180e5092e 0x28e43da408589c6)) (q (w 0x1964566800f0f5a 0x36bc2478d6d0b1a 0x13040ad80e10a72 0x3274505400f8182) (w 0x9a60078375122e 0x11844fe848d03a9 0x1964284858d1ada 0x244c27184c10cb6)))))) (q (q (q (q (q (w 0x149c21e41d58cbe 0x123c29742f38982 0x8456c808d05e6 0xeec24d80e70016) (w 0x138c26081d5077a 0x23ca179c65f123a 0xf0c1578d0b0ada 0x2b6c47942af8b1a)) (q (w 0x14246b685b3055e 0xdd40ad85331b5e 0x244c260826905e6 0x9b4271865f0c7a) (w 0x104c1db415b85be 0x22342bd888912fa 0x37020adc15b050e 0x206a143c65f1396))) (q (q (w 0x12dc134888705a6 0x1f8c413882f1032 0x138c31e80c102b6 0x56e32f8913050e) (w 0xccc007891703a9 0x244c14384e30c7a 0x7ca007c15b0cbe 0x1fe44b288d900ca)) (q (w 0x3c4178333108e 0x197c48982870182 0x36b4444400f82b6 0x3c32f888d0af6) (w 0xf6c6d7844c801f 0x244c31e800f07da 0x244a032c4e30cbe 0x10a20adc65f15c2)))) (q (q (q (w 0x840c28435147e 0xfbc0e980e70016 0x130423089fd091a 0x3694271865f0c7a) (w 0xf7c6b38ad88017 0x2c6b6815b0762 0x13040078da500ca 0x2e271865f0c7a)) (q (w 0x123c4cc89f70cb1 0x744271865f0a72 0xf6c32c400f8982 0x36bc6b6858d001e) (w 0x197c489863d03a2 0x15b43e9400f89c6 0xe43e78d0b0ade 0x14e42478ae1142a))) (q (q (w 0x15ec3eb40218b1a 0x73c5708a150f9e 0x8632f85b30042 0x27f424681230879) (w 0xdd40108d6d08c2 0xa1c00580d7001e 0x130432f89130c7a 0x36fc46e400b89c6)) (q (w 0x21400588e70af6 0x3e2bd88dc8017 0x138c24e84130915 0x2102010c4c10016) (w 0x1cf2032c0550c0a 0x23cc58585670456 0x1ffc69a8010810b 0x127420a82fb192e))))) (q (q (q (q (w 0x104c04240e78982 0x35b4489858d082a 0x130432f849d081e 0x2dac0f6408589c6) (w 0xf0c04482ad0022 0x1304271849d082a 0xbbc0b7408986b2 0x2241df89b901ce)) (q (w 0x18f420a899b06b2 0x142432c858f050e 0x35b4489858d0cae 0x138c260849d081e) (w 0x19fa044c0850cbe 0x50c60687b9002a 0x39e1d78917077e 0x1cf401c856d15bd))) (q (q (w 0x237a01cc0110eb6 0x3e40f641238be6 0x48c5428b430dd2 0x236441781f910be) (w 0x10542098039108e 0xdec26084e3093a 0x1964042808901ce 0x18f4143858f0b1a)) (q (w 0x35b4010865f1226 0x138c005849d081e 0x3c43c6400b8982 0x26a423d8b968043) (w 0x26442f489a48073 0x2166008c5b1a82 0x350404283870729 0x77458a40899b26)))) (q (q (q (w 0x33e451986470172 0xa6c00f83931456 0x77c05d800881cf 0x28cc19d86470b12) (w 0x342207cc29b003e 0x4d4589412398fa 0x188419d8a330266 0xfec0e683a482b7)) (q (w 0x136c616416f8806 0x75602a8d26830b 0x9120f6c1c91731 0x3144d841f380ae) (w 0xa1e2098a8a84d3 0xab6277840f18e5 0xf42157c90b0c61 0x86e59683d30436))) (q (q (w 0x9a410d8b8d1821 0xbbe4ae8715117a 0x231a179c3890a29 0xf0e30983b7896e) (w 0x1a1c17680bf0229 0xe341c582d712ba 0x298444389810efe 0x67c0658055148e)) (q (w 0xa4c6258114817f 0x1a1c30182d505a6 0x1dfc53088871302 0x32c0cf80bf0c26) (w 0x15445b889b0fa2 0x2c56943ed876e 0x36444168d8511a2 0x13c4309877f0e2a))))))) (q (q (q (q (q (q (w 0x4ec26f43ef80aa 0x1cd447a86190532 0x8e4484862b0c62 0x31fc1e885ab123e) (w 0x22dc44d87d1105a 0x1b9c4ae87150796 0x184c3ba892f0efe 0x26b4479440f80aa)) (q (w 0x2834315443595a6 0xee4572444d8c5a 0x13dc01984a688c3 0x1074108805888c7) (w 0x54471447b8826 0x222c2c0848b8092 0x126e1088814892f 0x2c7a252cadd11c1))) (q (q (w 0x12bc46344a781ae 0x2174692882c8953 0x105c497838913c6 0xc9439b44c98eea) (w 0x141e03886aa8a0b 0x18aa288c2810eca 0x1d9228ac33b12ae 0x2382297c219040e)) (q (w 0x12f468e45419522 0x27462188be8a87 0xc1419c8b930522 0x1bf43828d4f07a6) (w 0xdf416d86070e2a 0x18ac2f58d4e8a9b 0x1b4c11245518c36 0xa5c0f185870e3e)))) (q (q (q (w 0x1bfc19d83390996 0xb6c18285510e16 0x18ac316845906fa 0x186c303854d0f22) (w 0x14640a3872283c7 0xce41e984cb0b0e 0x2494380870b0676 0x18ac22c81e30dee)) (q (w 0x184c2a687910c5a 0x186c1be82db0c0e 0x186c2a6877e8ac3 0x226c3e885610b13) (w 0x1e4c43a4561916e 0x24bc46b882d1556 0x262438685a30b56 0x162e26d81a707b2))) (q (q (w 0x164610182130ec9 0x12f4050820d16c1 0x16666d58638841b 0x39406e8bc70ec9) (w 0x1646191859105f6 0x100c1fe83ad1389 0x1abc65587648b37 0x16c627888108b4b)) (q (w 0x16d630884b71495 0x164442e87f711be 0x16ac1a688750c36 0xd84416836511c2) (w 0x10ea2e6c8c70b4a 0x235c10a805718f2 0x10a446f8ad30af6 0x1314569443b8b9a))))) (q (q (q (q (w 0x10ee2e6843b11be 0x4222e9c6110c25 0x174c25988ab00ae 0x237c315878b12ea) (w 0x231c2e6843b03a2 0x2384416861b0b56 0xd341b2836110ea 0x4262c8885d0b4a)) (q (w 0x3b60768195021d 0x235a084c32b0211 0x10ee4b081958af6 0x264a2d2c5950ea5) (w 0x85447945cd8c42 0x21742b088110a82 0x21d4084888b0b22 0x21d4303837d169a))) (q (q (w 0x424445859110ba 0x2c45545418952 0x174e26180348017 0x1dcc2bf8a470015) (w 0x1fdc54084b7124a 0xdf416d88c70ba6 0x164442e856111c2 0x2b4a005c1091116)) (q (w 0x234400588d71916 0x231a005c8750a82 0x2c46f4541937a 0x15861e288108017) (w 0x14be005852f1749 0x263410680e31021 0x222c46f852f0fee 0x83600583550212)))) (q (q (q (w 0x1fdc197858b0ac1 0x226c3e882bf009e 0x1644005885d116e 0x14be46f81091116) (w 0x836297820d1059 0x24bc3bf87150111 0x181c1e140898eea 0x14be2c8885d11be)) (q (w 0x12ac29780350fed 0x164442e86070c26 0x2bc4119403591be 0x238c0568355131a) (w 0x67c1e9837b0712 0x1dfc38a85d30fee 0x1644005885d006a 0x222c10688d10c4e))) (q (q (w 0x132447140358212 0x8540f2861311ae 0x25244c688c7096e 0x164442e86070fee) (w 0x222c07188df0c4e 0xd440883570212 0x174c46840358016 0x10ea01ac035041a)) (q (w 0x2c46f83590fa6 0x652056c03511c2 0xd447088df0b66 0x62413287648213) (w 0x13c46b680ad01ca 0xd4470835909da 0x4246b640ad8016 0x238400580ad0416)))))) (q (q (q (q (q (w 0x16e40ca4109806a 0x2b410588df0212 0x2e005803511c2 0xd641680710ba1) (w 0x361a056c9071379 0x26040bc80990032 0x6b4087811507a6 0xb9c16b82ed00aa)) (q (w 0x211402a86128133 0x8d2084c4bd0016 0x8e412a4179819a 0x82e02a8c0a83cb) (w 0x1d92106c2d5067d 0x1dd42a0423380e2 0xcc40b74255920a 0x35b403882c68877))) (q (q (w 0xd9c3e984ef0eca 0x3842e742c78502 0x122e245888a8993 0xd0a21ac43511bd) (w 0x2714661452f8746 0xe8c4ec80fd022e 0x1541148aa1006e 0x2c42287d30652)) (q (w 0x45e06d87650a1e 0xb4c254c4a9110d 0x237c2a0c00b108a 0x45e060811710ba) (w 0x12f402a81ad1211 0xc9450382668ac3 0xe8c59f83430a0a 0x15042bd885d11ae)))) (q (q (q (w 0x237c2b0888b06a6 0x2c422882d0fee 0x14161d1850484cf 0x1a1c08780e904cd) (w 0x15425e86130efe 0x45c3fb80c111be 0x99e0058845086a 0x7e446b8b3f1669)) (q (w 0x1d94282885d05d2 0x99c0d0881101c2 0x158444583530c7e 0x12f4309877f12ba) (w 0x2c422805511be 0x1fdc21a882d0182 0x17ec6104267822e 0x12f430988870eea))) (q (q (w 0x99c47085ab11be 0x10d441681170fee 0x304005884500aa 0x2c2548844822f) (w 0x45c43a82d50182 0x45e46f800b108a 0x173a133c4b1118d 0xb3c1d240d381a6)) (q (w 0x922167c40307fa 0x2b4a174c0570662 0xb5417281ef1352 0x18fa21ac00b108a) (w 0x12a61a98b3f166a 0x12a443a82550869 0x956005884500aa 0x273a21ac4c5172d))))) (q (q (q (q (w 0x277208fcdb1023e 0x104c56944a9840a 0x158426287f68a0b 0x12742dd882d15a6) (w 0x211412a888b0a0a 0x103a12ac1170016 0x13143fb8c5f135a 0x2b4c255800b108a)) (q (w 0x9544708117093a 0x5f44c845419116 0xf3453a8be909a2 0xd6c288417d8576) (w 0xdfc21889e08a23 0x14142a044318702 0x11240f085448a0b 0x135c2688c010ece))) (q (q (w 0xb544f0861b1236 0x9645e0454180aa 0x71c61b81b7074a 0xe82288c7d30a22) (w 0x20b42d582391846 0x24bc2a088750a22 0x1dcc3bf877512ba 0x104c63987f70212)) (q (w 0x22dc44d87d115a6 0x23842a3800b108a 0x31c2084c50504aa 0x317c3fb8ad30826) (w 0x95447081091022 0x23cc08b800b108a 0xa04119410991be 0x16ac163882c822f)))) (q (q (q (w 0x278431888750b2a 0x184c4088775125e 0x133c02a84bd18be 0x8ce00588450212) (w 0xb1e245825591be 0xaec4978c1d0129 0x22f44c08ac70eea 0xb1c25e86130a86)) (q (w 0x15412a888b035a 0x2c4228109099e 0x23842788108858f 0xe8c6724505858e) (w 0x217443a83531a56 0x12f444382d305aa 0x141440880cb11be 0x13b46b6800b108a))) (q (q (w 0xb1e08482c711c2 0x2c288c3ed1089 0xb1c445848b0a83 0x3342163c5051022) (w 0x32c2d8448b86d2 0x542282c00b108a 0x294c40881310342 0x217443a863509e2)) (q (w 0xb4c16a88e10d92 0x184c44382330efe 0x2c422805511be 0x8ce1638109099e) (w 0x8cc282825511c1 0x15042d842338212 0x143c44588df0cda 0x8ca12ac2c70212)))))))) (q (q (q (q (q (w 0x1d92119c25504ce 0xd0212ac20f0402 0x70c57f80d3022e 0x13d408bc2cb069e) (w 0x424287846704aa 0x99e11987f70c4e 0xa2c08b846909e9 0xb2c1a781090a1e)) (q (w 0x8cc3fb826704aa 0x15ec46f41178c4e 0x126c2ad426791ae 0x652163c25504ce) (w 0xd0646f8ad31352 0x23416680510485 0x11846738cf7046e 0xd6c14080d3006a))) (q (q (w 0x424233826d0fa6 0x237c4d48ad0806b 0x119c01a8cf50b82 0x45c01b8255058e) (w 0x143c005884500aa 0x189c11987f70212 0x25d46e988de806b 0x20b42d586310f16)) (q (w 0xd608484cf006a 0x257448d81ef0681 0x42426789e10f22 0x2c422803510ea) (w 0x16cc4cf8ad2806b 0x238408484ed1ada 0xd613388df006a 0x39a01bc62101f1)))) (q (q (q (w 0x25d41e140d38c42 0x154084c62b0f16 0x2c42288df0fee 0x1c2423d8558822f) (w 0xb2c4a38367050a 0x16542d5882d0422 0x18543e981cb022e 0x198c471857b11ae)) (q (w 0x234433288e111be 0xd3c1fc4117806a 0xb5442e88750746 0x8ce005884505a6) (w 0x1fdc11bc3b7110d 0x90e005884511be 0x8cc49f83f30d8d 0xd446887d30596))) (q (q (w 0xb5443a82d310ba 0x184a119c00b108a 0x8cc1db882d0226 0x45c40880cb0486) (w 0x198c47088e30c2a 0xd446880550cca 0x2c42288df0fee 0x1542d581088227)) (q (w 0x2c42288df0fee 0x1f4c65a893e8213 0xb4c42e803511a2 0x2c42282d510ea) (w 0xd4c08488e0822f 0x21d41d1811707fa 0x17ec16982d510ba 0x426089800b108a))))) (q (q (w 0x45e3fb83b711bd 0x237c3fb8109046d 0x892084c00b108a 0x2a040788309071e) (w 0x278407782708467 0xdac4708c310c36 0x231c119885d1976 0xb940f886710da6)) (q (w 0x1dd4492895d125e 0x45c30987730efe 0x204423c887505aa 0x42406580cd018a) (w 0x226c3e987d1105a 0x1fdc01a8055116e 0x44c005884511be 0x1df))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,2150098839976533167854894152990724),(5,15436521574),(7,139653278580857),(10,140195786137625),(11,129207985610916),(16,3210012722242485723161),(18,125357748953229),(21,5111630262894033054227367273234565),(22,1261056276323049479),(25,3763460089245669244944),(26,15435874401),(27,4259869748676089639589028280855962115845038086),(28,125908578541721),(31,6789181033131122344070),(32,1387138925356883993),(33,1188989885118226436),(34,7969822190145161535621),(35,8449491577607535337605),(36,8523808833),(38,110514207400069),(39,20771641845885296476352523478652624902),(41,65289410679056260041703569),(42,974901),(44,7379526383085729022084),(47,1040428282556997768),(48,26599578012717786016718868),(50,12080586871),(51,77078318979195458072092697),(52,6789181033131055235208),(55,819721658608042009),(64,10330573032681254363144),(66,63144820480365258807557029473636556806),(67,103366643687583),(68,933444571431029033247564865542),(69,4612172439626294001684),(70,95668115996806),(72,37782916652445147303510038),(74,4203861993007592461054597037361256371992076304),(76,29233467442514989572536451664111882163536412180486),(77,12986944728738331500553),(80,37783396411907901631995929),(81,10994736881380318601255),(86,1391678813230604375),(88,1630311),(90,114911314493585),(91,71636418769958504596865157),(95,21103948822548604737441629194953105414),(97,169878908936224),(100,563000534916046868),(104,5923146977392742264197138486566916),(105,34896853230242715349830735872704910629640182341638),(111,8782533445845597685855752194072582),(115,285875021662148324811482088793416111501365822936489990),(117,4237577169921246823641147195335253842301493254),(118,84628054247696038992486420),(119,8486371569801089974374),(121,8523653185),(123,1441221706257014815),(124,34896852981155191996206415951936071773734733783046),(125,25994783057009696403808272),(127,10604445847),(128,12215107735),(131,11437373174605591011353),(133,65977207955481),(137,9482662387916226101350),(139,126454038577241),(140,1022608295221289510076091392025),(141,8523251546599267180693),(142,55617081703874596701413527),(143,8006756223334147629190),(145,38388006913699798202171437),(149,7969822202239789465736),(157,90673421386694209130831914),(166,1135033011185614969),(167,1441187619047596077),(169,109963243364404),(173,28683385836118142332270315980964047803659843584004),(180,1441187618577834029),(183,633883637721729152618023035014),(184,53171067177950769392573696896862978054),(185,58160661711671075064601244185485623318),(187,945881095376892777165056524319),(188,1387137825308352517),(189,139103321940141),(190,263409090249937834912967881976542579777309193615310854),(192,10805772439),(194,1711436584387452957),(195,10403119255),(196,103366643761308),(202,126459139006566),(205,123616244075262640916799494),(209,990910678767444101),(210,15200689142615601750066),(216,1582186419313723367543556622385158),(217,1947304454500553425822304321011718),(234,1860056471669530677),(235,26598397412078324008796180),(236,983017480915911197966488092676),(241,51510120437478266527277065374001455110),(242,517280375533267470870809750645561933111302),(244,94019318235268),(245,7010609527556194721942),(246,68010194767487171518693521),(249,905324691312640153),(261,1022658462838767802048319635460),(262,11585104749883287748634),(269,980545229865414659283049644038),(270,1139531665762648237),(271,815240603264786552),(272,68915560930597689567019140),(274,1324114368627269666),(275,96218677280931),(282,1387137825308311557),(283,69517699199303317662670868),(284,119997251088368066158075910),(286,7969745628951496278164),(289,1035911484024438804),(295,11585127269531094720547),(297,4464548944141980303385),(307,15436906598),(308,169328347652115),(309,128655344099495),(311,4259615215970089092412976636790541391918923782),(312,13909408013969573388314),(313,9335110950025614958756),(314,34714232175998011382568290275386300969195655241734),(315,1441187618577702937),(319,15302393920),(320,102815948365981),(323,1031448023216136340),(330,4686036000204541804589),(333,945881095376892777165056524335),(338,1076457628526428294),(341,12885499968),(342,112713432015001),(343,207266331328604),(344,837769594772398143),(359,633883637721729152617821765766),(364,846789374619841371450957553689),(366,103367843486942512965656601),(367,140197934071873),(368,1711436584052170797),(372,905329639786053785),(375,4828284219031242757552493056776739349936152582),(377,7646782893012847904398310682042374),(385,15705120965),(389,4685909892268955254813),(391,1441205211434975261),(397,118759538204825),(398,7010591510957521100953),(399,1387164214527172653),(400,869298094457921684),(456,119686534117683002794442758),(458,63144820480365259176496424994962907142),(459,125354527105048),(462,1582186424452580546205703156662278),(463,2555776748051376657561661292544006),(464,8032775075258835173467764929609773),(466,869299743993495686),(467,982944340424173133790978392070),(469,869299743725060230),(474,15302459512),(475,1035894441594527769),(482,102816686710941),(483,11437373172956055117849),(484,1144019321196298385),(487,139104060137629),(491,1947304460243541378314050268758022),(502,69517699199309914933796889),(503,344403975273929091850477113006372940062745),(515,572025880273682477),(517,684616968321900568),(518,1459208065542299652),(519,38218793762789743024217926709239054361),(520,129757741686985),(523,1697926886896181310),(527,6899816456628497383448),(530,179227241021511),(531,1638599),(532,1884359),(536,517249969057436205706030699464956550709254),(538,125907571884185),(539,6789226074625692434568),(540,1950111969327955993),(541,77378373745328265163382918),(544,38388006895683750492086297),(548,14942340130748496445506),(550,1010273924621969205002758537261),(552,7084401007450525270044),(553,84628386433217749590450201),(554,51177326554227825285614408649511403526),(561,465543332571803222146343073465450558046224),(562,139101174407331),(566,8707800064226497896588),(567,4605269957576641661647759859619637851299495942),(570,15237573619715274137650),(571,114912656949392),(574,572025876515315760),(575,14093884494345341984823),(577,3434420939639401343433318109454383192194809862),(578,567519529518243865),(579,17046683749),(581,1153060608599924909),(584,1148548761762881719),(585,15369281656),(586,208915733127217),(587,1035933474257182745),(594,8486533701035935891558),(595,76472675527300427052949644),(596,8449437548707537248392),(605,4612172460518357049369),(612,8486344542155005141094),(617,13422755943),(636,106389051204313617468227613),(637,208915598762085),(640,115457101795695840645857311),(641,12913153249393756520478),(643,8117414164280642871429),(645,15034212510),(646,17047478430),(648,69519876000699347351347225),(650,37783433354933995416469530),(651,6936876267617840779204269000892438),(663,869298094726373546),(671,250093812170447533423001124868),(673,4464643543924417740825),(678,8782585452324528456806313499222022),(680,14020966716623857082423),(682,106390158035981836828803097),(688,4464548950739251470361),(694,1148547113099509926),(708,7646777942160270625346916821950470),(715,14610312254268725903426),(716,1153060608197492940),(717,77378373745326616365760646),(718,207261633257508),(720,123315045777652445849600045),(722,8744328716818601181272),(726,4612140932570844381229),(730,37783433413506081218813977),(734,3726535070953660391469),(741,2157848764361953546605947792102113713034398750393055182854),(742,14093884494344268242999),(750,131407344877742),(755,4686013480007985717273),(756,63140865323836744350787136037151031302),(761,15301804135),(763,139101979648157),(767,1544801750317023282),(769,10330573032681254363156),(788,1711436586065559629),(805,1720444884026638398),(806,1144045712897966267),(823,247607956756579826726766428164),(824,14499438098204019703812),(825,1825580282690812405835944039596036),(826,14647012050793696116740),(828,14610172612439680614406),(829,544750443182392329141432295544),(830,2150187987981889525463080228667396),(833,13909281931324297969696),(835,3547417),(836,869278850789572753),(837,23576710020813959689478148),(838,3252489),(842,14351918195407746891782),(843,14462598659850004201478),(845,14794640053176776130566),(847,15089787958356128956422),(849,3481969),(850,163418362088262686699541282820),(851,3252501),(852,517249968732870609721648218416342255255558),(855,103366442524835),(856,6789181033129847095416),(859,3449113),(860,3514649),(861,208915598884965),(862,3219739),(865,3350811),(867,846779546565206189),(868,3547421),(869,1139536613564973213),(871,3219749),(872,3252517),(874,3252519),(879,3350827),(880,3416365),(882,3481901),(883,3547437),(885,2398342471099462352913),(886,4686035995256739479588),(889,1277980),(892,3449143),(893,11474406290286323621910),(894,3547447),(895,3383611),(896,3416379),(898,3547451),(906,3547457),(908,3252549),(910,2398355982999265452057),(911,14499618272979467206722),(912,14610298737421724516418),(913,262472305979671133941301526556),(914,1603406818917769252),(915,15053020595190753755202),(917,3383639),(918,38387748641262868523048985),(919,3318111),(923,104465954168995),(929,3137889),(932,140754468815036),(933,3514721),(934,109962035494984),(936,139648849444990),(940,3481957),(941,125355198283876),(942,1744450650320982405170890815881220),(947,1860053724232958002),(948,1878068122742439986),(949,10872717398),(951,89070643478552),(955,96723437352898582714703904),(960,6899906537417474179206),(963,209465086230616),(964,1396149973036736550),(970,1396149973036736534),(972,572025876515315757),(978,119697676230353639839383581),(980,12148056108),(984,102262634897459),(987,118477608307068424572575750),(992,14647012061241271173124),(997,12986944728738331762705),(1007,109961364316249),(1025,7121294495048188510236),(1028,109961632604188),(1031,99517413499000),(1038,846777897163325484),(1039,7969822190145161560209),(1055,1139541013222031412),(1078,128656552181818),(1088,103366442524716),(1089,128656552230976),(1091,544983936980631572),(1118,4464643538976615112721),(1119,1324114368627302439),(1120,1144053409278304382),(1130,6369444227231715122961091739967534),(1141,175926223028269),(1142,1441187618846335021),(1143,125906161401900),(1144,125356540370998),(1145,15436906617),(1146,119686534126683053747281926),(1147,83571004678233),(1148,842272647731642501),(1149,12986944725439058542621),(1152,12148056198),(1154,3416373),(1156,4464643538976615276576),(1159,208915598770235),(1160,3449141),(1162,2150158270771006118228631549427716),(1164,169328482099220),(1165,169328750534692),(1166,1153060607928787101),(1169,36574359871296433486536729),(1170,3383607),(1171,2629943),(1172,4685765761137155219481),(1173,9445602264933595521200),(1174,170982179258456),(1175,3416445),(1176,4612172460517820334109),(1177,4612235516959917588512),(1178,169328750534676),(1180,37783433354950488090910740),(1181,1441205211435089945),(1184,9371846792941266739289),(1185,1387164214124494893),(1188,102816485245085),(1189,103366241058973),(1190,15705350308),(1191,15369257094),(1192,101166882029605),(1193,101167217803417),(1197,2548021),(1198,3547445),(1201,16040902827),(1202,139104127590520),(1203,15503769783),(1204,4685909891718796730393),(1205,139104060145821),(1206,1139536612423999645),(1209,76472675581359015945543828),(1210,3449209),(1211,1139515171880231093),(1212,3383679),(1213,129757741351045),(1215,572025876515373101),(1216,4464643538976615301152),(1217,99516675170438),(1218,37783433305411993916342304),(1220,4612172457769041264672),(1221,36574359871296432546979857),(1222,103366241132692),(1223,101167352012952),(1224,2150158270771006118235229424582662),(1230,8412440461270913384512),(1231,15839568073),(1233,105563988983872),(1235,101715094208564),(1236,15369576612),(1237,15369535661),(1238,15369576621),(1241,98966919217204),(1242,869294245496012936),(1243,7416419867933875028104),(1244,10872717432),(1246,1693419988264427607),(1248,100616522203256),(1249,15369576582),(1250,106114751643782),(1251,37783433354926297895436300),(1252,1139511872942612644),(1254,106115154436232),(1255,106115154436246),(1256,101167352012950),(1258,980563363679048020811141709890),(1259,105015240040582),(1261,77078355922232001445683334),(1263,1144017671794630782),(1264,208915598639163),(1266,101167217672326),(1267,106115221594269),(1268,1040432130243633288),(1270,1139510223138218132),(1272,855784544783171718),(1273,279253417023684628),(1274,101166882250888),(1276,1715941283929243707),(1277,140754468479133),(1280,1387164214258737197),(1281,1031445275444060308),(1282,7416311779893550694536),(1284,1148521271623278762),(1287,140754468429981),(1288,14093884496543493054526),(1289,125357211459648),(1291,4464508418342739378208),(1292,16980484269),(1293,125906699329684),(1294,11585104753182225391642),(1295,99516675170424),(1296,544983936980459539),(1297,846779546565075101),(1301,1396185707433091094),(1302,7121271969902220304520),(1304,1720444882952634419),(1306,4612231004565740625940),(1309,208915733127276),(1310,103367511432038939214929945),(1312,1441221704109449264),(1313,8523265057397478129798),(1314,2398355982999265525792),(1315,206716709838936),(1316,1876101),(1318,4464503914742642090009),(1319,2555776747748960717202868393869318),(1320,1153027620230865041),(1321,869298094726373530),(1324,208915598770275),(1326,8523265057397478064262),(1327,4612172442925231693872),(1328,36573252963067569612496921),(1329,562985691509088301),(1331,125907571605637),(1332,65288857168646558186635400),(1335,175926222888992),(1336,1441187619047448601),(1337,139650191532151),(1339,127006345199799),(1340,14966800539),(1342,106115490029721),(1343,869292046472691846),(1344,11437373172956055093273),(1345,9371648620259916914713),(1346,169328482099236),(1348,104465954169007),(1351,93701122533612496628408345),(1353,1143983582705557529),(1354,1143997876692525145),(1356,11437512780696078565398),(1360,1148520721666203814),(1361,26296534932601183614009369),(1363,869298094323564692),(1365,1711436584387567645),(1367,139650191573111),(1368,16624685518704097037041672),(1369,905324691983745177),(1370,1153060608666984621),(1372,1139536614571737276),(1373,13909376508015984435222),(1374,905324691983745169),(1375,127006143783075),(1376,6936818041613744103564),(1378,4612235524110300184664),(1379,572025880273715288),(1380,11069113891348883546124),(1381,169334790332466),(1383,69519986843316468421443628),(1385,15436677241),(1386,9445602264933595480097),(1390,139103590375581),(1393,1058450378654703789),(1394,918838790138994845),(1395,7969898764533436194964),(1396,127006345191605),(1397,15237406969484752117785),(1398,3137913),(1399,1058441031329284259),(1400,855787295844180131),(1401,2580789),(1402,102816485318804),(1403,140200014717072),(1404,93696104843578564000661529),(1408,544983937114873876),(1409,9408902456312050704557),(1410,6288081817707545731848874188267570),(1412,12215083159),(1414,15237848374478862467139),(1419,262472608100405034160608231430),(1420,102266795630643),(1421,572013781887442992),(1424,125357748330599),(1425,1720444883556614203),(1426,14093884482798926413883),(1427,292182262275129476396125175828),(1428,101167352037528),(1431,124830113842996745295560791),(1432,7047484989758755709062),(1433,3501383072076922303766703468608220092350824471),(1436,97020909241572704186195990),(1437,2398315447853504561184),(1438,1026921882258145380),(1439,1139539913710731452),(1440,7646782886665987351421507783270406),(1442,1720444884832018526),(1443,544983937383309332),(1444,14093884494344268292155),(1445,1139536614571606189),(1447,1720444884563222575),(1448,14093884494344469569567),(1449,1860053724232704050),(1450,729669461498568728),(1451,8117414155484147122321),(1452,1441187618846138393),(1454,1585320401054588960),(1455,1139536614571606173),(1456,1441205211435089949),(1457,11585104751532957933594),(1458,12986944727638819971089),(1460,819754096349077556),(1461,12148056184),(1462,93696104717477774434230294),(1464,125907236135076),(1466,102816484884508),(1467,564532698138107373520033136656),(1469,125906229436460),(1471,14093884496544902504510),(1472,15237560108913170620451),(1474,628911625031406149845175746576),(1475,6369374850604339645513806182055954),(1478,119989614136321549866778630),(1479,309054435489309509357263969192755336566393591541399558),(1480,11437512782895235981337),(1481,96725650673923516201844767),(1482,12986944727638819987479),(1486,169882935853115),(1487,4612235516959112183844),(1488,14093884496544365551703),(1489,77378373727307819138678941),(1492,1058448727910678691),(1493,9334903776744562966552),(1494,1387137825643929625),(1495,102816686710957),(1497,2398355982999265476630),(1498,128654404575399),(1499,76169337240737896247361660),(1501,1441205211435089951),(1503,4612235522460361703474),(1506,84628386437707053687554068),(1507,100617461981336),(1510,89070710726776),(1511,9445602263833815285905),(1512,15705350341),(1513,1441205211434975257),(1516,633883637574137179581516587142),(1517,1139513522411446436),(1519,2576170576490284032236265043787782),(1521,139104060022941),(1522,15839568045),(1524,12986944728738331959328),(1528,208915733127269),(1529,1139536614571597997),(1531,106390084249006641569308697),(1536,25502392427),(1538,21103644591356310488466182758950109190),(1540,65289410742128095838478472),(1543,419240837358325359305714266051415610802180),(1545,435579043897361967706576557386363226685446),(1546,4259921482563412648321592448472620445607854167),(1549,208915598680141),(1553,1711436585126076507),(1555,208915598770227),(1559,2535571098588731946571302363709446),(1560,208915598762029),(1563,869290396399935622),(1567,12483076154),(1571,7969822189595405746312),(1572,7969817686545936883848),(1574,175928370536465),(1575,175926222757905),(1576,1445722006745423892),(1577,207266465685612),(1578,207261498900500),(1579,837736057117556761),(1581,208915598630941),(1582,1693419988264427545),(1583,4612231007312170688537),(1585,12987079838376689066057),(1587,127008962298021),(1588,1711437685778554909),(1591,84628054328772927114387461),(1597,11437553315291882373142),(1599,1035933478955040817),(1600,106115154485405),(1602,1711436585126076493),(1603,14093884482798926389303),(1604,139650124783742),(1605,15369576629),(1606,1031434827935907973),(1607,208915733127213),(1608,66497856833787026402918545),(1609,828759100070363269),(1612,7563903741933061734533),(1615,14093884498194169970782),(1616,101167352037535),(1617,12618144968447705677891),(1619,1022575348745992497062811754541),(1620,15973802147),(1626,102816686727343),(1627,869297544769233062),(1628,1153060608600219836),(1630,14093884495443981221947),(1631,89070979162232),(1634,1657385143259897873),(1635,114912388489360),(1636,109963243216948),(1637,7969822202240259268753),(1639,84628386433217747979804692),(1643,8032626513990533241755717719015430),(1644,15705145464),(1645,1387141124380139545),(1646,206716306989143),(1647,1711436584656314445),(1648,9371972910221762240575),(1649,1693423287000637465),(1650,1067482317055295675),(1651,6936818041063988297868),(1652,14093884496544902397999),(1653,8707709976289488380037),(1656,154484940767252),(1657,119997251088368065554128902),(1659,56826413320329801267052684),(1660,1396185707433091110),(1662,140754468577468),(1663,4685765758938132119588),(1665,15906676909),(1666,16979959965),(1671,138553766903917),(1672,7564011834922329342092),(1675,169334790348853),(1676,2580791),(1677,26296534919090384597655577),(1684,77378373745328265700499616),(1685,1153060608667033787),(1687,7969849226587675009158),(1689,11806353092076055748637),(1692,140754468380829),(1693,10604470301),(1695,1711436585125912605),(1696,208915598516253),(1697,208915598368813),(1701,123615100264523036400721926),(1702,106115624263846),(1703,1441187618846335024),(1706,1153060605445210140),(1707,1441221704109482016),(1708,12986944728738331992096),(1709,121504357351452),(1712,1139541013222129728),(1713,15503769735),(1714,1012654901366972714194714017796),(1716,139103926198392),(1718,1917132),(1719,118761014403205),(1720,56826376431345803499569292),(1721,9372085530455996473470),(1723,15369347236),(1725,140754468315293),(1726,16980459741),(1727,140754468831466),(1728,1035937872303824921),(1730,1441205211434950681),(1735,139104126697516),(1736,1139536614571483293),(1737,175926222970927),(1739,990910678767476869),(1743,1153060608532775032),(1746,140204712665245),(1748,140754468774093),(1752,869290396399902854),(1756,15503786150),(1758,16980484325),(1759,16980418761),(1761,139102986404013),(1762,125357748330568),(1763,15302459513),(1764,1148520721598955670),(1765,15301812310),(1768,1139539363417530488),(1771,15503769763),(1773,129757741424773),(1774,119307280253029),(1775,230905965682733),(1787,119686534126683053747314694),(1789,163418362088262687799254237188),(1790,15302344762),(1791,125356406153268),(1794,12618104422856315822087),(1800,1040457420286140552),(1809,104465886814358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2402541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8da084c1cb1745 0x204406588df05aa 0x44c07782cb0212 0x21143fb803511a2) (w 0x74c1d241098016 0x21d41a7840307f6 0x1f4c07782cb0212 0x3be089803511a2)) (q (w 0x1fdc66d8d7b1021 0x426416800b108a 0x2574084838311d5 0x24743bf88750e2a) (w 0xedc408861307de 0x1fdc02a826707da 0x2344005884511be 0x45c3094109806a))) (q (q (w 0x2c42288df00aa 0xd0c5da83168227 0x20441af896b19ca 0xf641bd885d033e) (w 0x9b415f88eb05e6 0x15445b889b0fa2 0x238c00588450fee 0x1c5401a88d10cbe)) (q (w 0x222c08481130efe 0x5ec468411781de 0x45e08b882d006a 0xe0c31088eb01f1) (w 0x21d416a89351236 0x1c544ae811701f3 0x1dcc3bf86ff12f2 0x42432f811311c6)))) (q (q (q (w 0x234402a889b0fa2 0x222c0058845006a 0xa1c569411781de 0x1dd449786bb11ae) (w 0x30446f803511a2 0x186c12180cb1022 0x2c42287f705aa 0x2b4c14388f282f7)) (q (w 0x90c06080cb1022 0xd4468800b108a 0x103a119c8df0fee 0x21143fb84b7149a) (w 0x31fc46388df0016 0x2b4a11bc88b11c2 0x237c08b8237135a 0x3be46f88f301de))) (q (q (w 0x8ca08bc92d1501 0x3bc192885d05a6 0x22aa119c00b108a 0x8dc3fb89ad092e) (w 0x17ec35d88d70c4e 0x21143bf895d05ce 0x8cc0898775125e 0xd6c0f642378016)) (q (w 0x5ec43a8acf0992 0xa1c6c0840f04da 0x222c46f80ef0666 0x139406081130466) (w 0x1fdc11b80cb1022 0xd4468800b108a 0x1fda077c8df032a 0x8cc44588df0a22))))) (q (q (q (q (w 0xedc177417b8016 0x15445b889b0fa2 0x197c47188450fee 0x237c46b81130efe) (w 0x2c119888b0212 0x3bc470803511a2 0x204407784a4832b 0x257407c819502f6)) (q (w 0x1dfc37f89790e2a 0x197c08988e30ee6 0x222c07788e10212 0x15444d87d10466) (w 0xd4468800b108a 0x37dc1d38cf28017 0x10a421a40359442 0x237c4798ad30016))) (q (q (w 0x3be1938d288017 0x5bc1fe82d10749 0x148207cc33106a6 0xec6b141098356) (w 0x82a01dc5750fa6 0xb2c1ff411383c2 0xee01d87d682df 0x2a0bdc55d11e5)) (q (w 0x15ac00541958aca 0x7b62b3800a8357 0x1772105c5690015 0x8c400542338aba) (w 0x8de2eb800a8463 0x2a121c5d50015 0x8ac00542558bb6 0x8be117800a8457)))) (q (q (q (w 0x2a133ca430015 0x27a40054287965e 0xbbe633800a858f 0x2a179cabf0015) (w 0x2974005411b8236 0xd062b6800a8667 0x2a1d3cb030015 0x384400543b794ee)) (q (w 0xfb66dc800a8787 0x2a1f7cdd70015 0x259c005405f80be 0x103e574800a87e7) (w 0x2a214cca90015 0x15744b1400b8232 0x118630080488233 0x420f2c61503c9))) (q (q (w 0xd6431e40118076 0x11e60658bc488d3 0x11b223dc02f0eb9 0xdfc0a7441b8836) (w 0x1c544438b590906 0x1dfc4ae82e503e2 0x53e16a80550c26 0x278413884cb0b41)) (q (w 0x1dd4497861b0c56 0x53c15e898a84e3 0x136c157414f80aa 0xec0f442af937a) (w 0x23601d808c83d3 0x1e021d2c03b0749 0xec152446d8076 0x120e01d89f0854b)))))) (q (q (q (q (q (w 0xeaa24bc03b13ad 0xec53f43ab8076 0x99e01d82668937 0x2f62252c03b186d) (w 0xec48044c98076 0x141601d89c489eb 0xcca288c03b1305 0xec6d843338076)) (q (w 0x150601d89da8a43 0x34ba2a2c03b13c9 0xec01f45598076 0x156e01d894e807f) (w 0x270a2aec03b1661 0xec21d45658076 0xb3e01d82ce8877 0x3e208fc03b023d))) (q (q (w 0xec2cd40f98076 0x159e3c38a3a8077 0x32c44345698c02 0x13f4220456b897a) (w 0x96c14081888883 0x89e13082268adb 0x232130c5b3133d 0x8c40f9457f81fa)) (q (w 0xca41db458b8652 0xd1409e85048b23 0xc74282459b87f2 0x18e22d8c33107d2) (w 0xeac20045bb8b66 0x10ee1a9843a8b83 0x229a2e7c3a50689 0x15ec46785810aca)))) (q (q (q (w 0xe626280388ba3 0x174e02883ab0905 0x35f20adc24f02b5 0x122c3a445d599ca) (w 0x176630a86468baf 0x1822edc3311565 0x3742a245dd8196 0x4aa2f1c32d0bbf)) (q (w 0xcbc2a245eb898a 0x17d60e6881e8bdf 0xbea23ac2db08e9 0x31c5c645fd8646) (w 0x2bda304c2e705ca 0x5ac1eb460b80a2 0x186c52f85151266 0x1bfc4bc80e682d7))) (q (q (w 0x3243768785124a 0xb5430d805513c2 0x39e10882848193 0x183e16583611255) (w 0x273a2e8c5d111a5 0x476290822d023a 0x23231ac2cd15ed 0x23e2166c2cd058a)) (q (w 0x3dc354464581ca 0x134426b8715125e 0x184c563877f0eea 0x140630185008c8f) (w 0x284404d8ce90739 0x64280847b09fa 0xbb448c85fb05ae 0x32c0d08887022a))))) (q (q (q (q (w 0x12f402a847919b6 0x1d2c343877312f2 0x1dfc4ae82690efa 0x17dc6b9401999c6) (w 0x16dc1d3409b97c6 0x1a340218080873b 0x27540be85e9019a 0x24bc4c085430132)) (q (w 0x2d74343802d0eea 0x135c0d6877d0e96 0x1dfc38a8c4d09a2 0x10e02a84bd0c26) (w 0x22ca040c4a11165 0x1cac040417d8966 0x11c402a86130ee6 0x22ec0be88bb08e6))) (q (q (w 0x22d42bd88ba8103 0xe9e2dc841082fb 0x1742208c4c10ba1 0x72c2e844718cca) (w 0x11ce33185d08397 0x174223cc65f0ba1 0x130c2e8447b89c6 0x130e27585d08983)) (q (w 0x17420e4c1c90ba1 0x13942e841c5838a 0x123624685d089c7 0x1742272c4e70ba1) (w 0x13842e844e789d2 0x13a628485d089c3 0x1742275c5290ba1 0x149c2e8448f891e)))) (q (q (q (w 0x142629585d08a03 0x1742263c4c70ba1 0x14942e845278a5a 0x7460e885d08a4b) (w 0x17420dfc1bf0ba1 0x6e42e841bd837a 0x74e0e985d08373 0x17420e7c1cf0ba1)) (q (w 0x14cc2e845298a72 0x14b629a85d08a57 0x1742298c5310ba1 0x143c28545338a6e) (w 0x14d6287866c8a17 0x199a29bc50f0cd5 0x13140d1450f8a1e 0xee192803a8347))) (q (q (w 0x11fa29cc60d0b99 0xcc42fa447f8c1a 0x129e0e184a68b73 0x1cb208ec3310239) (w 0x18840bb45cd8c22 0xa6e310829a82ef 0x235228ac61b0a29 0x183406945d18726)) (q (w 0x17a62b28b7681a7 0x17a22fac47b0c79 0x20445d88a30af6 0x10fc03f807d00f6) (w 0x22ea03dc4450886 0x20f464588a30b02 0x91203dc17d00f6 0x744094407d8456))))))) (q (q (q (q (q (q (w 0x206270852880ff 0x17ba0bec3030879 0x1904334443f81ba 0x111610a85528887) (w 0x14ce24781d30a65 0x126a2f4c1bf0119 0x17be1fe8403075a 0x8c40f644c98992)) (q (w 0x197e03d868a8bef 0x1e92331c07b149d 0x1ec617466580f6 0x19a603d86788ccf) (w 0x1a52335c07b0e41 0x1ec34b466d80f6 0x19e603d869a8cef 0x1c9a33fc07b0d3d))) (q (q (w 0x1ec38f468180f6 0x112603d84488d0b 0x2642345c07b0e45 0x1ec1c8468d80f6) (w 0xe7e03d839e8723 0x304a347c07b1665 0x1ec607469180f6 0x1a5603d8cd68d27)) (q (w 0x37da0d9c07b0365 0x1ec5a0469780f6 0x6c603d81b08d33 0x66a34dc07b171d) (w 0x1ec29f419b80f6 0x1a7603d8bde8a7f 0x115213ac07b04e9 0x1ec0b8445580f6)))) (q (q (q (w 0x1a7e03d88f482e3 0x3012350c07b0f6d 0x1ec07d46a980f6 0x37e03d80de81f7) (w 0x1682355c07b1229 0x1ec07545a180f6 0x13e03d804e81d7 0x2121cac07b0729)) (q (w 0x1ec137408580f6 0x165e03d859684df 0xe821ebc07b07ad 0x1ec04c43a180f6) (w 0x10c603d84308133 0x7920a7c07b029d 0x1ec13841e580f6 0x162603d858884e3))) (q (q (w 0xd20f1c07b03c5 0x1ec044403580f6 0x86e03d821a8113 0x2fa2a6c07b0a99) (w 0x1ec22640bf80f6 0x56e03d815a889b 0x191a0b5c07b02d5 0x1ec00c464780f6)) (q (w 0x1ee33a86688033 0x1ab66d4847b0b31 0x2b630280ad1235 0x97612e85b70509) (w 0x103620687190cd5 0x1bb235ac0ab0119 0x29642a746c589b6 0x1bbc48887590f16))))) (q (q (q (q (w 0xaa404646d9950a 0x1b8e30d89388db7 0x232376c4790be9 0x1b6a37ac1bf03a6) (w 0xa2c14280a70306 0x14640a3868a8307 0xf4c22c84cb0b0e 0x1c2c31683390676)) (q (w 0x1bdc49287910e02 0x16240f186130a9a 0x181c16d861b06fa 0x1b6e0c7852a8a33) (w 0x652383c3811775 0x4dc3554195884e 0x1cbc2814709826a 0x174419d86d7099a))) (q (q (w 0xea281c2db0c42 0x142a2e8c3ab03a6 0x21c282418b8316 0x21e19583fb07fa) (w 0x23236bc5a11909 0x7c33a41c98392 0x9a414781df0d3e 0xf441e9891b126a)) (q (w 0x1bfc38a895d0672 0x1c4e16a87730efe 0x2a3a38bc47b0c71 0x2e1238cc70b124a) (w 0x30c462d85a11a7e 0x1c7e3ee867f1142 0x25d4390ca930c25 0xaf438f878b0e47)))) (q (q (q (w 0x2abc1ec827702d2 0x10fc3fe88e7033e 0x1c8c387427790c6 0x1ff44738aaf04ee) (w 0x32245ed4277887e 0x1c7c13b88e88e3f 0xf145d788171062 0x1ff45498922878b)) (q (w 0x38c2a2471f86fa 0x239c557871f102e 0x218c1e2887b087e 0x9940c443c59122) (w 0x15b441841899182 0x21ec0c488e904ee 0x39440b80110e3e 0x239c55782f101c6))) (q (q (w 0x205a0c4c863087e 0x1f74027827709c6 0x218c21f87fd1142 0x16cc007404f91ce) (w 0x23a41ac88c10c76 0x239c57a8831009e 0x138c38f8816809f 0x21ec1be87fd0a86)) (q (w 0x239c5578189009e 0xf144488863087e 0x1c842ba8588809f 0x29c20c4c7fd0fba) (w 0x34e440b837d0e32 0x1ff4473818911d2 0x22843ee808884ef 0x218c4488aaf0c26)))))) (q (q (q (q (q (w 0x32244a442f191ce 0xbc61788817078b 0x21ec23488e91526 0x1ff4448804f04ee) (w 0x2abc4738863087e 0x9de21f8a94809f 0x16ac234c787121d 0x20c455782770b13)) (q (w 0x277c1a6887b06c2 0x9de473804f0656 0x277c13b836511d1 0x277a027c04f0656) (w 0x1dda13bc32b06ca 0x2494083471986b2 0xd6438c887b0e16 0x30450d88dc8e33))) (q (q (w 0x1c3c35b810f0af6 0x233438c80f1096e 0x23a413b889111ce 0x1c7e21f87fd10c6) (w 0x23a413b8537009d 0x15ec4b688dc809f 0x23b45388831102e 0x29bc418472186fa)) (q (w 0x1c7c24388dd1696 0x13c23d82771122 0x249c390404f91d2 0x205c1e2887b020e) (w 0x2244431804f033e 0x239c21f87fd04ee 0x1c62027c8e9119a 0x233402783711506)))) (q (q (q (w 0x1ff447482771122 0x2372027c863087e 0x11a44a0857b1916 0xd34418887b0b56) (w 0x239c55789df06c2 0x2a8a083c8910656 0x21ea13bc37d05b6 0x1ff40c48a9305e2)) (q (w 0x239c5398863087e 0x13c08383cb009e 0x263c3a8404f887e 0xc8c21f85fd01ca) (w 0x26a2027cc89009e 0x15454c410785de 0x75c04b839e8313 0x1bc435c80ed0222))) (q (q (w 0xc0414e80cb1232 0xc941188cb6812f 0x20cc4f3880081db 0x75e28283fa8223) (w 0x11c401d85d1037e 0x2b241a1429d864a 0x13f43e542ef8c7e 0x27e04f851c85e3)) (q (w 0x88c21085630415 0x28c42e383050942 0x249439589790c96 0xc0627e84af0c0e) (w 0x181c18087731379 0x15c262812e8603 0xf1627a82fc873f 0x181c0788abb19c5))))) (q (q (q (q (w 0x6c2243c4fd095e 0x6c66ac851d09b2 0x1dca04fc09f0a3d 0xa1e25784fd050e) (w 0xa1a26cc21714cd 0x184c18085750c86 0x6c2143c607095e 0xce019869d085a)) (q (w 0x1a146ac84591989 0x27c2c084250e36 0x187c30e84a10066 0x328c70282871742) (w 0x1cac4bc874b0d46 0x184c3b9877d0ef6 0xe2427e84af0c0e 0x15d418083990736))) (q (q (w 0xb242904033890e 0x6c64018864813f 0x6c60d8834d08a1 0x1fa43f0841f16a9) (w 0xc0621084a0850f 0x18f21ccc22f0481 0x2b9a1cdc47b08e2 0x1434296441f898e)) (q (w 0x181c25b8116884b 0x1054008411785a6 0x11462478528885b 0x25ca243c26d06e9) (w 0xf0a28ecd6d09e6 0xf0e02b84350162 0x6f60e781bd0119 0x73e61881f70d55)))) (q (q (q (w 0x18fa21ac21712f5 0x180c331451f88f6 0x49c19381008ac7 0x331c04180af025e) (w 0x1442e0461f893a 0x1706194823f023a 0x236c4398d431055 0xccc02882668c87)) (q (w 0xcce21a801084cf 0x388a21ac5790e99 0x36c21a464b87c2 0x192c09082488d0b) (w 0x922090c32907e2 0xca41fc83ab00a2 0x120a08fc121023e 0x47e08f82d107d2))) (q (q (w 0xca42d885d3047d 0x16e42bf81288243 0x42124c5210652 0x47c124822901b6) (w 0x47208fc121045a 0x1a145e6411d813e 0x26e421a82668243 0xc4c528808c8493)) (q (w 0x12c092831381fa 0x8b411481210492 0x47c08e82670652 0x14141ee831c8243) (w 0x47401d83290b82 0x47c1894125823e 0x49208fc125045a 0x15c4db41218242)))))))) (q (q (q (q (q (q (q (w 0x47c08e83290242 0x15c263812c823b 0x23642b78266823f 0xe7a090c11d0926) (w 0x1434298412581ae 0x4428289f4845b 0xca4262804d1892 0x99c05889cd0a42)) (q (w 0x14141d6831c809b 0x47419481e713ea 0x4410b8b2083cf 0x48408e8267009a) (w 0x324a026c5d303ce 0xdc49a411d8096 0xb1421b41e79236 0x18841c18b62842f))) (q (q (w 0x9240a289348493 0x1c543b986ff1aae 0x5c2133c77f12ba 0x1c5434c86490536) (w 0x1dcc3bf86ff12f2 0xb541c1862108c2 0xfcc2ba88c8858b 0x2322189c3c3084e)) (q (w 0xc4e18988c50af6 0xc7619b85fb0679 0x4cc346428f851e 0x15ec4234337826e) (w 0x15e41f9433d9086 0xcf41e184271076 0x109c10543c3908e 0x8a43588af687bb)))) (q (q (q (w 0x12447383290c16 0x4721f4c121111a 0x12447386350652 0xfa44dc8121111a) (w 0x1054604804487d3 0x12c1948045898a 0x239c57b858b0162 0xfc6090888d0092)) (q (w 0x2f3464c441589a6 0x109c1a0800d1ada 0x223402488e707e2 0x8c411f80a90242) (w 0x2bdc0258329082a 0x484446804911ce 0xca44e08244801b 0x1244738af700a2))) (q (q (w 0x360068121111a 0x145a122c3751b3d 0x1c3c2f883d50a36 0x1bbc488872b0d46) (w 0x3041cf43418dd2 0x3744296834105d6 0x1540f782bf048a 0x23642d3887705aa)) (q (w 0x2744074837b105e 0x6ac210855d016a 0x19441218655076a 0x7b42e383290e6e) (w 0xc4c57b84930786 0x223402488e70452 0x35c440942458242 0x14544e380c10292))))) (q (q (q (q (w 0x23941bb861b0116 0x91c2ae80a9048a 0x14404181ef057e 0x21dc1e182d515ee) (w 0x20bc24988d90b4e 0xca439b837b0452 0x484446804911ce 0x22e24988d90ade)) (q (w 0x2c42be80451159 0x8c42ae8590808b 0x2bdc0288329008a 0x484446804911ce) (w 0x1146ee812e808b 0x236404589b9004e 0x341948b6b0926 0x239c57b805107d2))) (q (q (w 0x116090888d0092 0x2a8424985f30461 0x239c194800d008a 0x36090888d0092) (w 0x116024801511cd 0x3419282311651 0xeac2828abc8117 0x2232054c325075a)) (q (w 0x1fe404580b1808a 0x2c43fc408b801a 0x287c2fe4121801a 0x9161928ca08293) (w 0x1412123c5770115 0x13644dc4245848a 0x914114856f11b2 0x2c412388ad0116)))) (q (q (q (w 0x2f1a058c00d0ff2 0x5265b58149001a 0xdec1d78b2311cd 0x239c4fc8d42848b) (w 0x21dc6a6837b075e 0x1102123c325196e 0x25e465e43418962 0x21dc47389e10f0a)) (q (w 0x1e144bc824486eb 0x133c1d1887713c2 0xd9c28784c886ef 0xc941ba84db1026) (w 0x343a1bac82f0c4e 0x18ac125859501ce 0x1e5c382892f0672 0x189c1f082450f3a))) (q (q (w 0x18541d1887706f6 0x1092073c3af11ce 0xdd40e980e7016a 0xe8c43b82d506ee) (w 0xdec1d683ab075e 0x22c123882f1a9a 0x211c09083250162 0x8d40ad40b58292)) (q (w 0x32fa073c2d50196 0x58c5ab80a50952 0x204c6ad836b038e 0xcec46c813101ce) (w 0xc943ea889d0ade 0xeac047837b11ca 0xb541d788e70c42 0x3242073c3a310ee)))))) (q (q (q (q (q (w 0x8d61b484f1038e 0x4c411a8bad1025 0x39c41782d50676 0x9143ce895d0e0a) (w 0x18841d5837b11ca 0xe8c43b83af11ce 0x11c420040e7908e 0x39c6a6423583a6)) (q (w 0x22c00687f9016a 0x360a481210162 0x11c411a85e90801 0xc9464689b8816b) (w 0x8a42b788d909a6 0xfe40c0831881cf 0x484073800c8293 0x2a9a006c08b0162))) (q (q (w 0xcac3578b6b143e 0x17416d815a8163 0x130403f406380c6 0x39e21c877e80ff) (w 0x11ec208842d0939 0x3744c785108243 0x56e19184f505f6 0x6a43498673051d)) (q (w 0x1c4c31283d307a2 0x221c06280cd14c2 0x25743b986ff05aa 0x184c3bf871516b2) (w 0x15ec417418180aa 0x63c11984908353 0x372421380ff07e6 0x8a45d489a9044e)))) (q (q (q (w 0x3840234227840a 0x6a60d4882a808f 0x32da054c2310151 0x8ce29784a5054e) (w 0x8d630b86190cd5 0x14a2069c0d31235 0x11e46d442458c3e 0xa3e26d8ac4848f)) (q (w 0x78a153c6d50cd1 0x78e38589250aea 0x313c6c9838708a9 0xdd64ae871501be) (w 0x20bc2c085651045 0xeb61c3830686ef 0xf5630c84d11589 0x31720d4c3770351))) (q (q (w 0x186c14743778c0e 0xbde27a82f687d3 0x3e21f8c22f0bb5 0x2cfc441409f813e) (w 0x217a20ac4f10d96 0xe4c2f34425801a 0x13c45af88d8885b 0x10de2be8581086b)) (q (w 0x210221cc4f11571 0x1b2c21c44418066 0x10dc1b582aa8923 0x10de22088328557) (w 0x2f426681f70ce5 0x93c3248b5105ca 0x25e44ae8a2b0676 0x1dcc3bf89250dfe))))) (q (q (q (q (w 0xb4c02a84b90c26 0xe8c2cd40bd8c42 0x1e2119c3250466 0x131415681a300a6) (w 0xaac44688ad094e 0x10d2029c0d709e2 0x281221ac36b0ade 0x1e405281611612)) (q (w 0x70c15681a3064e 0x13c406b8053094e 0x22341b582ab115a 0x25a4045885e80a7) (w 0xd0c1bd85cc80f3 0x170c2c7852f10be 0x239c1b5839b12d6 0x173442f408b9b4a))) (q (q (w 0x7b2052c37b0746 0x11061a1864d176a 0x22c1e7844b014a 0x239c464807910ee) (w 0x1fe41b5839b1b4a 0x14c21a836b0922 0x15ec4394053911a 0xe8c0c381ea80f3)) (q (w 0x231416c88f114a6 0x1e42bd87f511ba 0x37fc47b8da5168e 0x4430987730e56) (w 0x30407180e100ca 0x11040a0408b91ee 0x6dc1f5846b02ca 0xe9c045851d12d6)))) (q (q (q (w 0x3694156844b09e2 0x5ea045c9fb0736 0x2bb45d041418d96 0x22e0a0808a830f) (w 0x14c04586cb1425 0x50650980528117 0x320447841eb8922 0xb6601987f0855b)) (q (w 0x3e00780331b95 0x12440f58da5055a 0x369400741eb80a6 0x3e045843900a6) (w 0xc045a282310415 0x26f43b9872b12f2 0x231431084af09fa 0x15ec46e885b10e6))) (q (q (w 0x23c2032c0651b4a 0x163c2c680650a5e 0x10e44b585c312d6 0x7ac0458053001e) (w 0x3c21c8140801f 0xe6c20a400f8116 0x14c007839b1426 0x3c2488dc4801f)) (q (w 0x2222007c0530556 0xdac319857b133e 0x15ec6b0888880cb 0x1941b584f10c72) (w 0x14c007836b10fe 0xcc442400f8556 0x6e40e44053909e 0x17ec0fb82e480cb))))))) (q (q (q (q (q (q (w 0x22e1d0862b03b2 0x17d20a0c4c31b21 0x5fc09f41b986b2 0xe8c529823307f2) (w 0x3b209fc2cb064a 0x1fba0e4c00d02f6 0x15e43df88930032 0x22c20ecc3cb1992)) (q (w 0x20240ec81eb8b02 0x4fc5da85b3133e 0x8cc00683170392 0xe8c07689770a5e) (w 0xa741928541009a 0x32c443800c827f 0x212c09f887b05aa 0xa7446684b1009e))) (q (q (w 0x13419285410ffa 0xf2c04d800e809f 0xc942a0804f102e 0x13e66d8dfc801f) (w 0xff420183b30a09 0x7261b481a88137 0xf240c682a30119 0xfea0ecc3fd0806)) (q (w 0x26c29083b10592 0xb6c3b4409b8662 0x2ad40d4420b8c36 0xa761a781a88467) (w 0x6a2156c4b50945 0x16542d5830197ca 0xe861a9839a869f 0xe9e42384b71081)))) (q (q (q (w 0xb821e4c4d70c51 0x24bc0b4827509ae 0xf543bf87750e2a 0x5a630384af19ba) (w 0x211c2bd85651085 0x6a213ac84702a6 0x32c67842118422 0x2d4c21842e188a6)) (q (w 0x1a421f5c0550c36 0x30c422686190dae 0x10c62ac81a8882b 0x6a221acb9d1235) (w 0x16ac5cf42098412 0x28ac26b868e8873 0x18541c989e1121e 0x1ba437f892505a6))) (q (q (w 0x1b12220c9110f16 0xb4c14a444b85a6 0x114e2728cd8852b 0xe4c5158d190675) (w 0x48a248c61505b6 0x8446441238726 0x23740248888894b 0x6c60d882f8894f)) (q (w 0x1f821e1c3c31065 0x1c5415f8d85061e 0x2c9a254c6130efe 0xc72264c4fd01e2) (w 0x249437f8789052e 0x1e2c042431d871e 0x6a415e8454899b 0x1fa41ac835d0fca))))) (q (q (q (q (w 0x3dc1e9838b0706 0x26043bf871512ba 0x11843cf87ed148e 0x1fc222ac049034e) (w 0x13663b98979164a 0x1fba22ac4550ff9 0x8544d484e58b02 0x2eac0d4450d8092)) (q (w 0x1f9452384a904ce 0x12423081430a1a 0x1fa41628a468953 0x1f841b88a0f0fca) (w 0x14dc3cf87ed0952 0x12a602486410796 0x143631e8cb91af9 0x14dc28688f70951))) (q (q (w 0x12a602486410796 0xc02286ca470091 0x145e51d8c8f0b2a 0x102c2868775125e) (w 0x109a254c4a90ff6 0x41e11883f3020e 0x146e3f082670fd1 0x14760798dbd0fe9)) (q (w 0x111607987f5088a 0xd434b81f119e5 0xe0c3f483cf0fc2 0x1fb447589090716) (w 0x257438a84610f3e 0x1242058a470efe 0x2fcc0a0851a806b 0x291c28e80350352)))) (q (q (q (w 0x3cc3fa84450fca 0xd623d840b0092 0x101a0a0c2670589 0x12401a87fb0816) (w 0x1fb40cb808484cf 0x24bc3bf87150f3e 0x1242058a470eea 0x2120cbc0350ff6)) (q (w 0x1c540cb83d3071a 0x291c3ba892f0efe 0xd43fd80490816 0x105a0cbc7ed0f3e) (w 0x5c432442c58716 0x142420d417188c2 0x1d43b781671ade 0xa1c1ad8ae50502))) (q (q (w 0x5c41bd83830fd2 0x165416281970fc2 0x1e7c5628a3b099e 0x99c0d4861508c2) (w 0x1dfc38a877312f2 0x102c5238775125e 0xd602480350ff6 0x191c226819b07b1)) (q (w 0x1dfc38a861508c2 0x291c1628775125e 0x161464f41718092 0xf640d785130d52) (w 0x65e26b846107a2 0x11841e685130c91 0x106c059846c835f 0x2b9403a801102ce)))))) (q (q (q (q (q (w 0x1fa4143835b0502 0xdec1c483830fce 0x6a40cb81af07a6 0x1f84267859502e2) (w 0xa3c1ea8ac51476 0xd4230879f0fda 0x1c543b989790c2a 0x291c3ba892f0efe)) (q (w 0x1432059c0490816 0x175431d41978816 0x12a43fa41af8c7a 0x2d841bd81af08aa) (w 0x283c3bf87e10e2a 0x19041e58537148e 0x1fec01a840b0092 0x50452340b38166))) (q (q (w 0x13640cb41af8092 0xd405987e90706 0x1bfc3c28550806b 0x65e31187088167) (w 0x18e2133c2470b31 0xa1e0d4847b1432 0x15ec3f785650fe9 0xb163fc828f8b02)) (q (w 0x6a21e6c3ab07f5 0xaec33443cf9a0a 0x101e62687070d2a 0x6a209fc353027d) (w 0x17fc250436f86de 0x106e01a87ea8817 0x23121b4c3690bad 0x35dc0d44445896e)))) (q (q (q (w 0x99e23c8266889b 0x21a222acb710351 0x18745bf44618742 0xa0e14181a88943) (w 0x1e22254c4af10ad 0x10ea14fc29f0542 0x9640d4409f813e 0x2f61c980bc84b3)) (q (w 0x9c40f881f71ac9 0x9c63098253168e 0x1ce07080731a21 0x24bc6a585a10115) (w 0x1dd40f880c512ba 0x94c1ea88870efe 0xb4c02a84bd06ee 0x15416a82708117))) (q (q (w 0x10840054271897a 0x12dc08786b315d6 0xd840d4410f81e2 0xd861b681a88543) (w 0x6a21adc35b0351 0x8640d4436786ce 0x81e10381a88433 0x6a2100c2010351)) (q (w 0xd540d4420f841e 0xd761ae81a886ab 0x6a21b6c26d06f1 0xa140d4428b8516) (w 0xde62df81a8850b 0x6a203ac0750351 0xb2c0d442898512 0xdce1b981a88597))))) (q (q (q (q (w 0x6a212dc25b0351 0x9b42e1407180e2 0x10ee2db81a88843 0x6a226cc26d0b89) (w 0x1ac0d4425f84be 0x1b603681a880d7 0x6a2110c26d0441 0x11b40d44509936a)) (q (w 0x144e4f681a888db 0x6a228dca2d0351 0x27240d4451d8d8e 0x154657181a88a83) (w 0x6a22accac10351 0x2edc0d4449b8936 0x161657881a88abb 0x6a22cccd030351))) (q (q (w 0x1a40d442818502 0x9ce13981a880d3 0x6a22cdc80f0351 0x33ac0d445b18cf6) (w 0x5e00b81a88b6f 0x6a201fc03f0351 0xac0d445bf99ce 0x17064c681a88057)) (q (w 0x6a2033c26d00cd 0x370c0d445c395de 0xb3e16781a88b8b 0x6a2283c5070351) (w 0x25b40d4416f82de 0x122e24581a88b8f 0x6a2179c2f30351 0x26ac0d4405f80be)))) (q (q (q (w 0x175630781a88ba7 0x6a22ebc5ef0351 0x15b40d442cd859a 0x179e32281a88adb) (w 0x6a21cec39d0351 0x376c0d441838306 0x97612e81a88bd3 0x6a210ec21d0351)) (q (w 0x9b432145ef95ea 0x85e10b81a884db 0x6a208ec11d0351 0x15b400841a986d2) (w 0xdbc2fa43698bce 0xaa415182828bcf 0x82e29d820a8547 0x1702154c35506d1))) (q (q (w 0x86417e436981c6 0x144c008421981ca 0x171210cc36f0432 0x2e545b644998932) (w 0x66c20a451385b6 0x3d607a83ac8337 0x7921d6c67f0b41 0x11520f2c95d125e)) (q (w 0xa042d842098412 0x78429f866e882b 0x364025812e83c3 0x18841c187128097) (w 0x1c5a0a0c14101b3 0x8e4334445588f2 0x1ea42fe453f8366 0x8ec2e145a181ba))))))))) (q (q (q (q (q (q (q (q (w 0x131418d423b84ba 0xc6e238871684bb 0xe6a2d8c29d0689 0x72c37945c38392) (w 0xda61b486f28397 0x171a071c0e30de5 0x186c21c45c786e6 0x116c34545f385aa)) (q (w 0x17fe06586f288b7 0x4bc09480510afd 0x138c3794129837a 0x15ec2b288dc8aff) (w 0x7ae47381eb11ce 0x26f2305c37b076d 0x283c379460f80aa 0x187e14086f28c3b))) (q (q (w 0x1bca314c2111351 0x384015436786ce 0x19401482a28057 0x3840388507093a) (w 0xa041ad84310022 0x1c3c266402989c6 0x1c744888387070a 0xe1c1ca42a38082)) (q (w 0x2166c98d41010a 0x1bca218c70f0f16 0xa3411244cd8082 0x109c1f78010851b) (w 0x18ce06b86f287df 0x1bca1a4cb090691 0x161c0044635838a 0x4dc09983ac8013)))) (q (q (q (w 0xce419d862f049a 0x4de30d87030f16 0x346a104c4130411 0x117c21043ad857e) (w 0x190e4a586f28b0f 0x16fa322c0491119 0x1545b445bf841e 0xb3410782828c8f)) (q (w 0x15430688328c93 0x19361b584cc8c97 0xce419d824d066d 0x1946252885e866f) (w 0x35b467b825f0c91 0x10544dc84e700e2 0x3041ad8281038a 0x25741ba82e70de6))) (q (q (w 0x139e16987d5113a 0x7161ad81c50829 0x10c433289110c11 0x18c426781c50de6) (w 0x1f5444e84e70f22 0x189c2a38d0f05a6 0x223432281eb05be 0x5ac06f8790838b)) (q (w 0x37e169837d121e 0x1b94346809304f9 0x2cec30c861708ae 0x1b643778387070a) (w 0x16f415f85ad0872 0x21dc0e281f9150a 0x7ac687801501be 0x22742a38645111a))))) (q (q (q (q (w 0x37e16986270faa 0x160446d8565115d 0x12dc6e541c58af6 0x1a4a22bc613082b) (w 0x221c1bf8381019a 0xb5445e818112ba 0x115c43984b70efe 0x226402a82f3118a)) (q (w 0x15ec2ba88430f9a 0x17a43b5418183b6 0xb2c1fc42098412 0x96437a816e89cf) (w 0x17a608187de8b5b 0x34e16980d31269 0x14e424f855f0a05 0x33e40bb829b08fe))) (q (q (w 0xa0a23fc3931456 0x9ae28482cb04d6 0x185430081871379 0x127e01988c4830f) (w 0xa741a1450390b6 0x14e62cf8ca68a13 0xbea0b3c1670de5 0x81c4a9421f843e)) (q (w 0x81e197859b043e 0x87e15082cb0505 0x157e423891910bd 0x2312116c4790459) (w 0x12bc462416982d2 0x32c15586f28b37 0x167e1e786f28557 0x8ba304c04d0a05)))) (q (q (q (w 0xfdc29085db0aea 0x221a1fbc331073e 0xfdc06086178b36 0x216c42188d905a6) (w 0x371c04d8473009a 0xe7c6e3409b91b2 0x7aa32ac0d707ef 0x371c46c409b8136)) (q (w 0xcc40e181250cd7 0x24446ef82ca824b 0x36c3ad82e713ea 0xb4c198839f0182) (w 0x19ee02b804d10b6 0x148422582c912a1 0xcc41e5867b133a 0x15c026885b1086))) (q (q (w 0x494379809b0897 0x371a092c8d91b8e 0x236407c81d9023e 0x49432088db08e2) (w 0x267402683310136 0x1d6a04dc5e30796 0xcc432a40f98406 0x15415788c483b3)) (q (w 0x70c0ec46558b56 0x210c46c86550de6 0xf5c268866683b3 0xf4c1e8862d121e) (w 0x195630d870b0f0a 0x226400a871308ad 0x199e30d80550f9a 0x7ac253814108ad)))))) (q (q (q (q (q (w 0x1543e688990cce 0x44c59d41418796 0x1af433c86a10586 0x19cc09c86bf0d82) (w 0x243c22c868a8227 0x94c488878b0c5a 0x129e16a861b1236 0x140ef8113067d)) (q (w 0x1bfc1bf838105aa 0x19b434f86ea800b 0x7fc06286cd0da2 0xdfc1c080050cde) (w 0x44e222814e800b 0x42316c7cd1132 0x18b417180130302 0x143b984568027))) (q (q (w 0x1f3444c862d0026 0x160a1861b00aa 0x129c488878b1801 0x50c44c80051236) (w 0x5041c181eb002a 0x25d402a8456800b 0x6043ad40138f16 0x371c27184111b2e)) (q (w 0x16ac009862a802b 0x4e30c82e3002a 0x5602a84bd07a9 0x1bcc26a84451589) (w 0x5430c80550026 0x6c32f810c8027 0x55415d80fb02ea 0x313c48c82ed02a2)))) (q (q (q (w 0x1a1c36483d914e2 0x12fc25b871512ba 0x67c0658ac50f22 0x186402a84d518b6) (w 0x365c10280108037 0x17a425589a909c6 0x6e00d86f3002a 0x1dd4497834f0c55)) (q (w 0x15ec009801b0c26 0x196a00dc61900aa 0x4428385270a4a 0x138c140835b0052) (w 0x18543b381a481f7 0x12dc44a410d80aa 0x1eec16a83ea8283 0xa042ad4155888e))) (q (q (w 0x22f42b0815510ce 0x184c3b98775125e 0x150c05084bd0de6 0x2862bd889900aa) (w 0x15430d82d516a5 0x10442c0889282ab 0x1dcc0aa88670052 0xa605080550c26)) (q (w 0x19c050c575020d 0x189c0148c8f03d6 0x1dd4497857b1132 0x19da014c0550c26) (w 0x180c14981ff0d9e 0x29844c0890905da 0xa4379819f0196 0x22f43bf895d0d0e))))) (q (q (q (q (w 0x1eec2bd80550c26 0x1e0a080070006 0x1ea014c25f0b25 0x7c0b6829103ba) (w 0x1e543c4809d0172 0x29041e98919150a 0xe2438a895d0dfa 0x2760c7812c80f7)) (q (w 0x1bca0a0c2591411 0x249c3c4415586ae 0x345c582416d91d6 0x1c2c3868925120a) (w 0x10c20bac2d300aa 0x35c48c86f31222 0x186422d40d78182 0x3004315863104f2))) (q (q (w 0x1b8449784310496 0x2c2437b86f90696 0xdec06b823d160a 0xb4c02a822302da) (w 0xd6c37940d78b56 0x1ac107828a82db 0xc12035c083059a 0x6243d7418186fa)) (q (w 0x79a018c02f0062 0x25e437f82d500aa 0x63e66e88c48313 0xa0c01582590d69) (w 0x141c008402b80e2 0x79e23c81ea834b 0xe720ffc4ed0439 0x8761e585370aea)))) (q (q (q (w 0x8f602482df03d5 0x10ec28f8233043a 0x8761ae81ff1ada 0x8ce3f78261072d) (w 0x1a1c43387b30131 0x221c3bf82d512ba 0x32c25e861318a2 0x1604119424b80aa)) (q (w 0xf3c37984550496 0x2fa119c43b043a 0x24a443387b318ae 0x8cc0f5803504c3) (w 0x8f410e83cf0de6 0x8f612580448467 0x11540f582610091 0x1fd211ec6f3047a))) (q (q (w 0x8f43fc857b0602 0x8741198d6d06f2 0x1664222421d879e 0x82420a42338af6) (w 0x8262f484b70466 0xb54119c6870ac5 0x298444382bb0efe 0x260445e8613017e)) (q (w 0xa8c0cf80cb00aa 0x92e081821c847b 0x22643e68445017d 0x8cc3bf42618af6) (w 0x53c15e82b705a6 0x260453088870c26 0x11140cf80cb00aa 0x15ec44c87cd04c2))))))) (q (q (q (q (q (q (w 0x236c104823c8467 0x8cc44c87cd0496 0x16fc03242338af6 0xa043ad80710a0e) (w 0x4c002887306b6 0x236c11986f309c6 0x16dc3ad40058496 0xa0446d8a3b0b2a)) (q (w 0xad4497835b0496 0x1a644c0877510e6 0x140d684bd19c6 0x1bcc02a87cd1132) (w 0x162bd81eb0466 0x4e283814100c9 0xb5448d8b810cdd 0x33413487730c36))) (q (q (w 0x1c5444c86870132 0x184c3bf895d0f9a 0x92c2bd88db097a 0x5fc015406580aa) (w 0x35b4233807302ca 0xd6c141828b0b1e 0xa043ad820f00e2 0x264060806510e6)) (q (w 0xad438a895d0d0e 0x12f430989810efe 0x8cc3798055035a 0x92c2bd88990f9a) (w 0xa04009875a8057 0x1ce2009c4e306b6 0x132c26f81390d86 0x19bc22c81df067e)))) (q (q (q (w 0x246c4f0890f019a 0x186c16a8b59126a 0x24bc134801310e6 0x1dd437f871512ba) (w 0x82430987730efe 0x1f3444c88db0056 0x154002824b0af6 0x44c002c2330de6)) (q (w 0x8d2009c8990f9a 0x18ac31882990276 0x6642d5853f0472 0x33942c3822c8057) (w 0x18fc3768ce11446 0xac46d835f141e 0x1b9c49788eb06f6 0x1dd40c9871512ba))) (q (q (w 0x115c48488bd0efe 0x15415f88c5096e 0x21cc44c87cd000a 0x8cc37984e30026) (w 0x4c2088dc68027 0x162bd80050ac2 0x4e00285650bd1 0x133c27185ff1469)) (q (w 0x221c2ca8c268057 0x104450180c1133e 0x184c3ba892f000a 0xae009802b00aa) (w 0xbb40f785530009 0x18ac2ca877f12ba 0x1dd449788870bf6 0x19602a80130c26))))) (q (q (q (q (w 0x214a039c5950665 0xafc07585750bee 0x35b419985990b1a 0x1cc318868b089e) (w 0x300400d80cb0f7e 0x1c540328775125e 0x1402a86130efe 0x1ce01580070026)) (q (w 0x21a4140822700cd 0x86c2d481eb121e 0x40c0ed86750d56 0x300403987bf0c4e) (w 0x33437988bd0036 0x1c00280650196 0x9a43ba892f0e2a 0x154309877f12ba))) (q (q (w 0x6e2c0802b0026 0x306c35480430129 0xb414988bd1802 0x6b42a1801517a6) (w 0x2574343892f0036 0x184c3bf87750e2a 0x1e0098055000e 0x1bcc2e382110299)) (q (w 0x158400380050196 0x197c2bb8106802b 0x454301800310a2 0xaec00a80991232) (w 0x6b45e9893b005a 0x257438a88bd000a 0x154309877f0d0e 0xfcc43040038026)))) (q (q (q (w 0x109c0ee8af90af2 0x1a4c3e082e51196 0x22bc44f80550cd2 0x32c07d86f2802b) (w 0xe34301887903d6 0x1dfc34380070702 0xc00980550c26 0x198a00dc24b06f6)) (q (w 0x22f432080fb099a 0xb41bd800312ba 0xaec309877f0d0e 0x1c43c801b1302) (w 0x15400989090496 0x11b420e80468057 0xe2437988610aba 0x21e401581eb017e))) (q (q (w 0x1dfc343802d06f6 0x2424125889f0c26 0x1c00280550026 0x3344d480148057) (w 0x8440158935002b 0x1dcc49288bd000e 0x1dfc343802d12ba 0x92c4c082bb0c26)) (q (w 0x4c484801b000a 0xdfc00a401b80aa 0x1dcc49288bd126a 0x154309877f12ba) (w 0x1f6400d81990026 0x14003824b0422 0xd6c283855c802b 0x1c125801510f2)))))) (q (q (q (q (q (w 0x1bcc271819306f6 0x56001801b033e 0x364c0f5822710c1 0x40c33a86930436) (w 0x9a438a88bd000a 0x154309877f12ba 0x1c44f87d90026 0x53c43c855b03b6)) (q (w 0x1c00287d9113e 0x540bc801b0332 0x154309877f12ba 0x2b7437940158026) (w 0x91c2dd886c8057 0xc271800508f2 0x7ac05082b0805b 0x12016c005005a))) (q (q (w 0x10e00184e304ce 0x10c0f583830059 0x67c37980150056 0x692002c0050036) (w 0x232a00ac28106b6 0x1c4c082862502e6 0x5443c893501b2 0x1f6444f867f0e82)) (q (w 0xaec0c9819909c6 0xf441e986f30496 0x22f40038a6111d6 0x257438a87730e56) (w 0x4c02a86130efe 0xe02280050006 0x342002c25f068d 0xb9435386d1003e)))) (q (q (q (w 0x1c544ae840705ce 0x1a3a003c2d50006 0x243c18384cb0b52 0xdf430d8435143a) (w 0x1bfc49282d300aa 0x2a14488878b0dd2 0x24c0cd81b28027 0x23ac13e8b3b070e)) (q (w 0x1b941698003057e 0x1c3c6c9878b0dde 0x246200aca851222 0x249448283071bf6) (w 0x7c4475870b0e1a 0x6e169800300aa 0xb3a015c297117d 0x125c0c1402d853a))) (q (q (w 0x1161a680868087 0x87a023c32f0095 0x124242404b8f52 0x19e25782f080cb) (w 0x1032039c003035d 0xca40944087880a 0x25630880f48127 0x60204cc6230a71)) (q (w 0x102433e40a185b6 0x346100823a817f 0x78200cc0030031 0x29432240d98812) (w 0x3ae33081ea814b 0x7aa07ac3b903d5 0x194c0f540fb8c9e 0x44e1d781ea820b))))) (q (q (q (q (w 0x7aa08ac3a903d5 0xf040f5412984aa 0x4ee1df81ea8273 0x7aa0a0c3b103d5) (w 0xef40f5414d8766 0x5961dd81ea829f 0x7aa0b9c24303d5 0x13a40f5417988e6)) (q (w 0x60632c81ea82ff 0x7aa0c1c65b03d5 0x19740f541998cae 0x696320850e8337) (w 0x1bca0d7c6410a6d 0x4f4379415782ae 0x5660ac86f2827b 0x1bca0d9c4f30de5))) (q (q (w 0x1d437941e189de 0x35606a86f280eb 0x1bca0f5c3630de5 0xdc4379420986d6) (w 0x87e1a886f28437 0x1bca113c35f0de5 0x70c379422d89e2 0x7060e086f28387)) (q (w 0x1bca0e3c1c70de5 0x1c437940e181c2 0x1b603686f280e3 0x1bca0dbc1b70de5) (w 0x130c37941b5836a 0x8d61b986f28467 0x1bca11cc3610de5 0x57c379416182c2)))) (q (q (q (w 0x58e0b186f282bf 0x1da0aec15d0de5 0x50c1b640778286 0x50e0a184868477) (w 0x268a11ec0750515 0x1642121c201041e 0x13dc0c1424781ea 0x9560b983dc8497)) (q (w 0x18f2130c50b0331 0x1cac16e4267845a 0xa0e07a819a8503 0xd0a145c13d068d) (w 0xa0e07a82830232 0xa46319857f0939 0xd2a149c0f50301 0x257402042999a76))) (q (q (w 0x1b40b142a38f22 0x312424b831482c7 0x15c034823f01fa 0x100a034c229098a) (w 0x99a07ec3310386 0x18243fa42b78412 0x1a0c30942bd8032 0xb3e0898180859b)) (q (w 0x23216ec1130305 0x100a0a0c14d0282 0x236a16fc1cb03d6 0x59a171c0490af6) (w 0x8e42e042f1804a 0x1614288430181c6 0x6be0d7863c860b 0x133c0d74307845a)))))))) (q (q (q (q (q (q (q (w 0x80c17e43158aaa 0x86c07181218242 0x37402b812a8407 0x21ca095c411065e) (w 0x304090835904ee 0x4ac01a819f021e 0x80c024885b0712 0x3cc0bd815b118a)) (q (w 0x38c17c410f8092 0x12f4185821b0243 0x9741db803506f6 0x4ae08780490646) (w 0x39e02480e719c5 0xac41ac831510ad 0x1df43a580e70712 0x1241e581ad19c6))) (q (q (w 0x39c21f841a81cf 0x39e087812b0796 0x4ae08785030091 0x39c09585710091) (w 0x12f418540e785c6 0x4ae024825d006a 0x86c095838300f1 0x39c19182f706b2)) (q (w 0x1e61718049021e 0x122073c3050bdd 0x1e603c810f9b8e 0x210c439859b00e5) (w 0x1e407987cd1132 0x172c2c8412b8092 0xdec1c5806704de 0x69c5b0830f1ab2)))) (q (q (q (w 0x12bc44c87cd0c02 0x25e4019885b09fa 0x3dc3be874b0ee6 0x124307877f0e2a) (w 0x8b411381ae80cf 0x210c03388c481ef 0xf2c09580f700f2 0x3cc421406781e6)) (q (w 0x19c01a800301ef 0x1bfc23f406780f2 0x1534385879d124a 0xb1c15a885b07a2) (w 0x4402b820100be 0x1cc16a81a30aea 0x21cc10e83830c42 0x3cc3e688991086))) (q (q (w 0x17e024847b0c02 0x2ec0fb80bf03a9 0x924250891b126a 0x1c3437f8979120a) (w 0x4447581db0e16 0x21cc0d183831636 0xc2bd841b0f9a 0x11ec02486010796)) (q (w 0x17e02f80f7057e 0x162a039c35d0b89 0x2464176885b03de 0xdec08d885a8257) (w 0x244438788eb1482 0xf2c001841b0256 0x46e024857b057e 0x7bc0498cff10b5))))) (q (q (q (q (w 0xc0c2148ba9046e 0x15ec11582bf093a 0x1240bd841100e6 0xc20d81a30022) (w 0x46a095c47b0796 0x1cc0bd812b0182 0xc20d81a30022 0x3dc024847b0796)) (q (w 0x17e03c806700be 0x43a033c2f10521 0xda02fc2e300be 0xde4bc86ff0726) (w 0x15414d81770d25 0x1e61f8852080e7 0x100207bc2590685 0x652087c11302f2))) (q (q (w 0x46e2a984d902e6 0x59a095cdc70769 0xeb4032415b8326 0x6560bf850482ef) (w 0x1aac38486250675 0x39e1aa80e6835f 0x60a06ac0d505e9 0x76e200850502fe)) (q (w 0xa24142802300ed 0x1de036808c8047 0x80e0b6813d0689 0x9260b380710eb5) (w 0x126210cc21911b5 0x86610c88db06de 0x80a07bc16501ed 0xdec073425d829e)))) (q (q (q (w 0x15d42a6879081cf 0x21630d81e3010a 0x14441148ca1007d 0xfe3d483230bfa) (w 0x1f3401f808510b5 0x21cc10c88d91132 0x8e4321403f8552 0x3e201fc7a9007e)) (q (w 0x298c46d40858426 0xbf40aa821b10e6 0x38c01f885b010a 0x3e404285fc81f3) (w 0x181448440f981c6 0x11143fa4155918a 0x1fd40cf8155087e 0x236401f80f9087e))) (q (q (w 0x6040a6850a807f 0x39455340f98332 0x482042c0850eb6 0x74c5e740e583d6) (w 0x222435780848243 0x126c1e64085807e 0x5562eb81b7038e 0x22240f583411189)) (q (w 0xddc42d82dd007e 0x26143c584f712ea 0x12f426d81a11556 0x21cc30d81eb11b2) (w 0xfc4448085069a 0xfc16e88888333 0x84c0bf80fe8427 0x44c18c81990206)))))) (q (q (q (q (q (w 0x162207fc03f1112 0xa8446c80ff0c02 0x2224042834d10e6 0x2364222885b007e) (w 0x16ac2da88c481ff 0x236430d82a10333 0x2141a6887301fe 0x66207fc03f1112)) (q (w 0xa8444041998c36 0xfc44481990427 0xd34042419991b2 0xfc444819910e6) (w 0x173c09e808c8333 0x8a607183208433 0x2141f0817b081d 0x3fc0cc885b11b2))) (q (q (w 0x142207fc03f1112 0x1d40b3419984be 0x4a40c0426f83c2 0xaa60b98d6c850b) (w 0xfc444832b01fd 0x1fd41968b3c81ff 0x37401f888901fe 0x3aa06ec0ff0fea)) (q (w 0x222207fc8c50066 0xd94042803f0656 0xfc44480dd11b6 0x216074811e807f) (w 0xc740d7814511f5 0x19c433a86770722 0x144c48d8b6503e2 0x249437f895d0e96)))) (q (q (q (w 0x1dcc3bf877d019e 0x12bc66e8b471442 0x15444c87cd118a 0x216c01f884305aa) (w 0xc6c46c8583009a 0x133c31d82090916 0x34ac4398d7f0c72 0x3742b587f481bb)) (q (w 0x18ec104831b11b2 0x210c695887305aa 0x50420040dd807e 0x14ac0bf8ccb0a0a) (w 0x13419881d10982 0x51606e839b0c6e 0xe3c0ce84630305 0x3c4540806106f6))) (q (q (w 0x32c16a84b702f6 0x1ba44928b910e56 0x10ac4628055009e 0x21cc01f88431b8e) (w 0x5ec09480b4833b 0xb3c089817f0a0a 0x67442d832505ba 0x82446c81450fea)) (q (w 0x371a05ac39b06a6 0x912042c9f3010a 0x214060841f0982 0xcc40e8885b0726) (w 0x51601f8843009a 0x1fd40658445168d 0x18dc43980b5028a 0x210c1cd820906a6))))) (q (q (q (q (w 0x2d646c80dd007e 0x3046e380570bd5 0x210c46284af110e 0x2c640268331007e) (w 0x2364421804d013e 0x8b204fc0b5007e 0x231206ec63d0ad6 0x8240d080cb00c2)) (q (w 0xfc42182d301ba 0x2d404f87f5097a 0xb542b5406191b2 0x4fc00788730412) (w 0x27c3fa806110b6 0x2d401f88d91086 0x6dc1d581d6801f 0x216c192803b038e))) (q (q (w 0x3c15e820900c2 0x22643e688d9016a 0x8f2007c03f1086 0x3fc238403b86f2) (w 0x1fd2030c00f11b2 0x27e030885b009a 0x6cc01d802702cd 0x1d6c6b6806d038e)) (q (w 0x187c12f82190936 0x294c297851d027a 0x9e030885b0412 0x5241bd8b230151) (w 0x21cc16583250cd6 0x338c3b98979004e 0x11c4075809f0206 0x216c104800f11b2)))) (q (q (q (w 0x1224084402780c2 0x7c4462807309fa 0xb545a382e5019a 0x25743a5813f10e6) (w 0x1dfc3be86ff12f2 0x1fd425e8ce30ee6 0x18442d8027009a 0x3ac42188990f9a)) (q (w 0xfc00788d908e2 0x22643e68018804f 0x236401f884301d6 0x3c2388027013e) (w 0x660f38286801f 0x189c007888900be 0x25d430788c4804f 0xfc4218d330e1e))) (q (q (w 0x7bc1398d6c8077 0x285c4ae82b5150a 0x231466e84af0efe 0x7fc421859f034e) (w 0xfc46c802706ba 0xa0a030c00f1112 0x3d41a285910316 0x1fd41ae806110b6)) (q (w 0x9c313805f0006 0xfc421800f1112 0x11bc0a582cc80c3 0x1a340ef8623041a) (w 0x13e447d866f01b2 0xb0c15d80cf0e0e 0x221c37f87150e96 0x1dfc3be8a211302))))))) (q (q (q (q (q (w 0x337425780ad0ee6 0xb5401d885b0626 0x9c0d3806110e6 0x22643e6859f11b2) (w 0x222400187f500aa 0x9e01f8843001e 0x189c02f81e70c39 0x5d201dc00f1112)) (q (w 0xdec0b288eb037a 0x1860b9818103da 0x1084181845f0879 0x131c02b80610e2e) (w 0xc3fa8dc70aea 0x189c02f81e71086 0x222401f88d9004e 0x46414c4061801e))) (q (q (w 0xa4c24185910106 0xec030885b01ea 0xfc42180030fea 0x3c444805f03ce) (w 0x1b4c146403b8c4e 0x2e40938671037a 0x77407480c1003e 0x2843ca8919150a)) (q (w 0x131c02b8925120a 0x371c2ba870b0e1a 0x22643e68d4f06fa 0x210c00187f500aa) (w 0xfc46c8027057e 0xec439800f1112 0x23ac1bd8590803f 0x7bc17289110e1e)))) (q (q (q (w 0x216c6e385750b16 0xec43982d5003e 0x222400187f511b2 0x9c01f8843001e) (w 0x69c2cd8908803f 0xfc421801f00aa 0x2364013800f1112 0x18625783128077)) (q (w 0x89c0b3805b05dd 0x1b9c319822d057e 0x15425789090326 0x1dfc38a88eb06f6) (w 0xc3fa88c519ba 0x9c0078889003e 0x1ce46c803f1086 0x23b442d832907ed))) (q (q (w 0x1c540c9807310e6 0x3374257877f1212 0x1fd402a88c50c66 0x210c00f88d90006) (w 0x3c4448027007e 0x80c24d400f8076 0x15b43ad401f87fe 0x42013c16701c2)) (q (w 0x18cc0b3856d00e2 0x1fd431a816d0afe 0x1b4013403b8006 0x9c1d2801e804f) (w 0x22240e583670afe 0xcec57982e6803f 0x58c0b381310182 0x29e40b0407180da))))) (q (q (q (w 0x15fc26086330a56 0x20e08b88c480e7 0xdec1b380730fea 0x210c44481cb003e) (w 0x19a00fc8d9007e 0x19e2bf84c10c66 0xd9c00f85d110b5 0xd9c0e5816f1112)) (q (w 0x1234154401f9112 0x15d426385290302 0x5b412440739b8e 0xf5a050c61f013f) (w 0x353c1e980b31726 0x236444c87cd03c6 0x284439861b05aa 0x1fd431a857f0c66))) (w 0xfc421801f0006 0x54c00f11b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4362510361),(2,8670825501939333283884),(3,8782530975707879837749997386039302),(4,2210946068787488179126735906848772),(5,1022598318963727440927959474201),(6,1499256),(7,16980410468),(8,1327236),(9,309504959495711182306547105820),(10,20771378097804237154147269260521734150),(11,129207985537068),(12,139096677417004),(13,10967449475370982866998374196578402308),(15,77379664621046622327242780),(16,3210012722242485723161),(17,584369360696268334557657661469),(18,125357748953229),(19,4624934140076279748807729174904860),(20,1071986469458370604),(21,161635054739495),(22,9445602263284059471916),(24,170436516552711),(25,572023679639806007),(26,83571407069208),(27,562167574041311186330745186004486857072646),(28,15369576601),(29,564557178885981585311741083676),(31,15302303844),(32,1387138925356883993),(33,8707723493684836311084),(34,1153027620231143605),(35,972877036053012613),(36,8523808833),(37,869294245294473260),(38,12953510041),(39,11364221272378262659097),(41,7084369449263758581824),(42,974901),(44,7379526383085729022084),(47,125352849408065),(48,824242852569292889),(49,52174774864004437486456014873999548422),(50,65976469561369),(51,68916151262428047923216412),(52,60755311661703143846256684),(53,1062952875884322860),(54,79724055724060),(55,819721658608042009),(56,299479722993871369440968082370001807704092),(57,5192861425690672324148526043832416),(58,112709404557340),(59,783713206043770908),(60,7416460409127151280230),(61,130870905743551643613831174),(62,828752502329507942),(63,7121271958906030162016),(64,9445705857621770371168),(65,68913236280493751958675481),(66,37886730239424232733582900536369651732),(67,3911115109379162546180),(68,113945870481970540329541638),(69,2535600811264852208619538729869318),(70,11678236816),(72,37782916652445147303510038),(73,7969817694242115584096),(74,11437373174605322534943),(75,171516935734336832270253374042989391978502),(76,124825649640847370432765997),(77,8412584595703999529056),(78,67405584265705722054123656),(79,4624934139773125956702035671089180),(80,564567155734015150836932771868),(81,10994736881380318601255),(82,57733107540905240348516377),(84,633894212575613929005999554588),(88,106115490029688),(91,71636418769958504596865157),(94,172883548936847477041372654469342331895814),(95,262474119626695481120495026180),(97,169878908936224),(100,2576175532481312576006844515188742),(104,9335110950575974670380),(105,520003635142338116702095508980667689304070),(106,6936804533563036999708),(107,1324216093947336038259849177016631953376488196573978009606),(111,58033051568008114838364213),(112,10000310300),(113,12147925020),(114,106115221594140),(115,102816484417580),(117,141304224292990),(118,106115422937190),(119,77378373745328265633202329),(121,8523653185),(122,105015911309438),(123,846779546027933740),(124,1153052359443595361),(125,141303285014654),(126,9445602263833278357532),(128,12215107735),(130,141302211010686),(131,15369429094),(133,65977207955481),(134,4686036000207561728050),(135,58337460022480482365063264),(136,7121271974842505527324),(137,106115691372670),(138,106115691405438),(139,4464503913093844607001),(141,623990998330176988236791726125),(142,828759098728161324),(143,7416419867933875028064),(144,9445602263833815162976),(145,314474552637028746871987167277),(146,68915893008022011106009188),(148,131403384602726),(149,1867976),(155,571695147480755868290649956702293539815430),(156,105015642677374),(157,105015642808446),(158,102815008776220),(160,106115691053182),(161,7084401006900702191645),(166,106115691176062),(167,105015911112830),(169,109963243364404),(170,77378373745326616364810268),(171,88521089064988),(172,121506437898268),(173,8117414150535404331036),(174,6936696432327499284508),(175,8117288053044910587932),(176,8117414157133414563868),(178,105015911243902),(179,8117414157133011845148),(180,37885533480682275068079510492235014150),(181,170159129985684600992166132798790010339334),(182,103916398542876),(184,314474552489414250341194899462),(185,131407411134566),(187,36270172930911075087654937),(188,141300197212256),(189,15301812327),(190,1053961074020786312),(191,122606217838688),(192,140753461821566),(193,140752388079742),(194,1711436584387452957),(195,4686036011203483672663),(196,8377397775758169701577374646501382),(199,1693478812337864801),(202,1004408831655002208),(203,2494924568084579732527707745992708),(204,1058452028056363052),(205,130856783429758),(209,120959769190533),(210,141304156643425),(212,140754468479020),(213,13288915046),(216,6789217052025824952348),(218,88521357598748),(219,106113677910044),(220,1153060605378601056),(222,95668317397088),(223,106113677910112),(224,88520954880028),(225,106113677860892),(226,16912449657),(227,106113677795356),(228,139101174472748),(229,106113677393948),(231,517249968732865654938696822434162918178822),(232,106113677860960),(233,106113677795424),(234,1860056471669530677),(236,564558995226446797216294903853),(237,77378373754333814076719200),(240,14832738332),(242,71952923351137846856800507142684745734),(243,141304223744096),(244,11476967556),(245,106115557138460),(246,15973269606),(249,905324691312640153),(255,139101979770924),(256,11074297900),(259,99516070953004),(260,139101174472732),(261,126035128912324906508050487),(263,11074052140),(264,15369281580),(265,106115221594156),(267,6789226074075198193708),(268,7121289991997847896092),(269,139100905971740),(270,1139494272970956844),(271,106115557187612),(272,68915560930597687151067181),(274,1324114368627269666),(275,139100906020892),(276,869298094457921564),(277,11208515686),(278,16980353052),(279,11745419366),(280,12282290278),(281,139103052759068),(282,139100904849436),(283,131407411535974),(284,103915995889692),(285,9298010295745848385565),(289,105564189753388),(291,842273745900912742),(293,140750240071775),(295,11585127269531094720547),(297,4464548944141980303385),(298,1058455874735947878),(300,102816082649132),(301,102815814148140),(302,842260549948768284),(303,129205167022124),(304,1153052357094785121),(307,140754468438044),(308,169328347652115),(309,4746561748936031561914460931162156),(310,14020660528482165227565),(311,7564011834921724510236),(312,2535600811264852226633937239351302),(314,1474612),(315,3210026235240525332505),(319,15302393920),(320,124826276785102180816691225),(322,1153025969956569190),(324,8707709976289286914092),(325,7010609527555322273820),(327,10201538584),(328,972885281919991836),(330,4686036000204676046893),(333,115464000900497403604779055),(334,106115557187628),(335,1396176911071617071),(336,106115557138476),(337,1715901698154930201),(338,131403519107230),(339,1328587180855132166),(341,9334381299257760227349),(342,103367511432038388519346198),(343,37783396506507135588950045),(347,140754468479004),(354,1245208),(357,12953460780),(358,36574359911843675285094432),(364,5608382222087343235096),(366,1153043563351040126),(367,77378373727310568118550556),(368,29319661106850701928275993),(372,905329639786053785),(377,102815276777516),(384,12147064860),(387,9334917295788104884252),(393,12282175574),(397,139104060186720),(398,15237276347502231412762),(399,1387164214527172653),(400,869298094457921684),(411,3501383071578177821898116451357111458084290566),(414,15302295604),(420,846779546498056343),(423,15368953965),(430,139100906020908),(435,106115556016156),(436,103366240075804),(439,139100905971756),(442,1072086601833347569394869575686),(443,1693419986854797337),(458,7708107968794513469805570184945670),(460,828759100204810342),(461,139101174464608),(463,905324690909896852),(464,139101174456416),(466,106115691405456),(467,98962019614745),(469,106115691372688),(475,104465954168934),(481,98966314598452),(482,12617949332),(483,11437373172956055117849),(484,1711436586065600589),(490,4612231018859996078168),(500,37783396506501087670788125),(502,13423132774),(503,13422854246),(507,8412544047914190798969),(517,302093036513296643832435753010),(520,14564270176),(523,1697926886896181310),(525,105563317854232),(527,7416419867933875011680),(528,1067481769849749549),(530,983094),(531,1638599),(532,15973245030),(534,4686013480007784390681),(536,126941823042827803957633030),(538,563000534916046884),(539,6715425560590312808500),(540,4612235486722341052452),(541,139104127639596),(543,1482905),(544,51344007512726368946235315768919498780),(545,141304157175935),(546,1026887242205569049),(548,1824016129241743426),(549,4624887099865685892923446224781341),(550,15369273388),(552,77379369995616730553131104),(553,1139539363417227360),(555,1693478812338012185),(560,9334953327331822338106),(562,139101174407331),(564,4612231018860734251067),(568,141304224292960),(570,15237573619715274137655),(571,114912656949392),(573,16980353120),(574,572025876515315760),(577,104465886814352),(583,114912455172192),(584,4686035977114931642390),(585,15369281656),(586,208915733127217),(589,106114751643692),(591,8412287321291396751415),(594,4427497831107316129817),(596,819721659145199670),(605,4612172460518357049369),(608,14563876960),(611,119310501748832),(612,2576158202832731638041313773035540),(617,13422755943),(620,1135037413930401837),(624,14832738400),(626,109961364316184),(627,7121298999747529670700),(629,141302210764896),(634,1482917),(636,106389051204313617468227613),(637,208915598762085),(640,122609573568608),(641,8412535022570846322785),(642,12953460894),(646,206716709568577),(648,12148031637),(650,4612172441275964211226),(651,208922578247805),(652,2535600814892957882582927252316166),(653,7121271966053728059436),(656,106114550341785),(660,9445723876418527690848),(661,9445732885817342558304),(662,9445732885816805687392),(664,8191345279406278180960),(665,77379443782593027605930080),(666,141304157175905),(672,1139511872942538796),(674,12349513876),(680,1058450378654703660),(684,6936818041613072826412),(687,1387208752868818964),(690,1876169),(691,4686036011204020633688),(692,572025880273846360),(703,14831845404),(706,855787295844098092),(709,905324141422518374),(715,1783485382601162818),(718,207261633257508),(719,16978903068),(720,100617461899308),(722,8744328716818601181272),(726,633883637795520634161420042284),(728,869299194237763628),(732,972883632652976273),(734,3726535070953660391469),(735,6936818041061773451308),(737,139101173710892),(738,139102986403884),(742,4685909891718998056985),(745,15369535532),(746,1153027620231094316),(748,14093884498194169970750),(749,905329639786070169),(750,26599578012717786016751641),(751,12349513881),(753,12953493657),(755,1153060604975251500),(756,109959283679257),(761,562982392571469860),(762,140754468438112),(773,101167351513151),(775,1693419986855059509),(779,68913236280512993277919252),(782,140754468429852),(783,102815276302364),(788,15369576492),(793,10268876828),(794,88520954478620),(802,12885942392),(803,100067638714487),(804,6936741470522259316780),(805,100067638763639),(806,93096623032126379108245529),(808,6715155308873978716185),(810,68457777247551356431249985034174791686),(818,14611532742963090702365),(823,247607956756579826726766428164),(824,14499438098204019703812),(826,14647012050793696116740),(827,1765436344710070278),(832,1837526928123854914),(835,3547417),(836,869278850789572753),(838,262470491963644309505084358662),(845,37726371519691101952776704016102376496093563322374),(849,3481969),(850,163418362088262686699541282820),(852,2576128490155725788161253572739078),(853,262470491963644302907209203716),(854,140754468773984),(859,3449113),(861,208915598884965),(865,3350811),(868,3547421),(877,77379369995594190497701984),(879,3350827),(880,3416365),(881,4612172457768638652436),(882,3481901),(883,3547437),(890,106114550341728),(892,3449143),(893,11474406290286323621910),(895,3383611),(896,3416379),(898,3547451),(906,3547457),(907,140754468831328),(914,1603406818917769252),(917,3383639),(929,3137889),(933,3514721),(940,3481957),(941,125355198283876),(947,1860053724232958002),(948,1878068122742439986),(951,89070643478552),(964,1396149973036736550),(972,572025876515315757),(980,12148056108),(984,102262634897459),(1007,109961364316249),(1038,846777897163325484),(1039,7969822190145161560209),(1055,1139541013222031412),(1088,103366442524716),(1091,544983936980631572),(1143,125906161401900),(1147,83571004678233),(1154,3416373),(1159,208915598770235),(1160,3449141),(1164,169328482099220),(1165,169328750534692),(1170,3383607),(1175,3416445),(1176,4612172460517820334109),(1178,169328750534676),(1185,1387164214124494893),(1190,15705350308),(1197,2548021),(1198,3547445),(1202,139104127590520),(1204,4685909891718796730393),(1210,3449209),(1212,3383679),(1215,572025876515373101),(1216,4464643538976615301152),(1220,4612172457769041264672),(1230,8412440461270913384512),(1231,15839568073),(1235,101715094208564),(1236,15369576612),(1241,98966919217204),(1244,10872717432),(1273,279253417023684628),(1280,1387164214258737197),(1288,14093884496543493054526),(1295,99516675170424),(1296,544983936980459539),(1309,208915733127276),(1310,103367511432038939214929945),(1314,2398355982999265525792),(1315,206716709838936),(1316,1876101),(1329,562985691509088301),(1332,65288857168646558186635400),(1340,14966800539),(1342,106115490029721),(1344,11437373172956055093273),(1346,169328482099236),(1348,104465954169007),(1368,16624685518704097037041672),(1378,4612235524110300184664),(1379,572025880273715288),(1381,169334790332466),(1386,9445602264933595480097),(1408,544983937114873876),(1412,12215083159),(1414,15237848374478862467139),(1419,262472608100405034160608231430),(1420,102266795630643),(1436,97020909241572704186195990),(1444,14093884494344268292155),(1447,1720444884563222575),(1456,1441205211435089949),(1458,12986944727638819971089),(1461,12148056184),(1466,102816484884508),(1469,125906229436460),(1475,6369374850604339645513806182055954),(1478,119989614136321549866778630),(1481,96725650673923516201844767),(1497,2398355982999265476630),(1503,4612235522460361703474),(1510,89070710726776),(1512,15705350341),(1513,1441205211434975257),(1524,12986944728738331959328),(1528,208915733127269),(1531,106390084249006641569308697),(1536,25502392427),(1546,4259921482563412648321592448472620445607854167),(1553,1711436585126076507),(1567,12483076154),(1571,7969822189595405746312),(1574,175928370536465),(1575,175926222757905),(1577,207266465685612),(1578,207261498900500),(1583,4612231007312170688537),(1585,12987079838376689066057),(1588,1711437685778554909),(1591,84628054328772927114387461),(1597,11437553315291882373142),(1603,14093884482798926389303),(1605,15369576629),(1607,208915733127213),(1617,12618144968447705677891),(1626,102816686727343),(1635,114912388489360),(1637,7969822202240259268753),(1639,84628386433217747979804692),(1644,15705145464),(1646,206716306989143),(1647,1711436584656314445),(1649,1693423287000637465),(1650,1067482317055295675),(1662,140754468577468),(1671,138553766903917),(1696,208915598516253),(1697,208915598368813),(1706,1153060605445210140),(1709,121504357351452),(1716,139103926198392),(1718,1917132),(1730,1441205211434950681),(1735,139104126697516),(1737,175926222970927),(1759,16980418761),(1763,15302459513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2402541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1b40578a6902bd 0x64431a813b011a 0x1c145c98654815b 0x2d243ce89790e2a) (w 0x2a442d80ad0167 0x15444c87cd06f6 0xb5429584f70a52 0x130405088730c36)) (q (w 0x1fd431a857f0c66 0xfc421801f0006 0x5ca054c00f11b6 0x2b66b6818102f6) (w 0x2a405683830165 0x28443982d50c36 0x14ac29484f708ba 0x15fc26086330522))) (q (q (w 0x7c00187f50c6a 0x236c02a88990f9a 0x236401f8843001e 0xd9c01383a4803f) (w 0x10cc53c8530804f 0xa44033812f02c2 0x19e2bf84c10c66 0x1fd401f80831085)) (q (w 0x216c03883aa8107 0x21cc16a80670106 0x210c1bd83e7004e 0x72c1b388d9007e) (w 0x7c44481790c2a 0x19e2bf800f11b6 0x27c038c0e10eb5 0x72c1b38585013f)))) (q (q (q (w 0x286033857f1112 0x26e44483670135 0x1762041c3930105 0xcec38087970bc2) (w 0x221a054c6150a2a 0xc941fc40ad888a 0x20c42d80b38596 0x19c05088730136)) (q (w 0x22241b381cb02f2 0xec033c01f11b2 0x146201dc03f1086 0x1f3442d816b02f6) (w 0xc00788db1132 0x20e01f884305aa 0x2bc0938311025d 0x20c09c813b011a))) (q (q (w 0x18d41bd81050a62 0xfc42180030fea 0x216c1be80828137 0xca440f84828107) (w 0x7c04d80830143 0xec439863511b2 0x1fd4319857f0982 0xfc42180670006)) (q (w 0x7c03383cb0886 0x4f4002401f801e 0x27c0f0849b1ada 0x16444836707fe) (w 0x6dc01dc0f70119 0xd9c0924067838e 0x3c46d803f1112 0x260ef80088107))))) (q (q (q (q (w 0x9bc08a81991ad9 0x49204dc88906ce 0x2d600788db007e 0x300419f81df0d55) (w 0x58437f892f0262 0x133c26b87730eea 0x334562861307aa 0x1fd425e8253018a)) (q (w 0x21cc16a861b016a 0x22643e680c10136 0x210c00788db00aa 0x23641b3801f007e) (w 0x1c404d40b59112 0x22241b381150b0a 0x21cc16a861680e3 0xfc42180b500e2))) (q (q (w 0x2e1a038c8d9003e 0x1aac34081df0d86 0xf541348c01019a 0x186c49a891b0792) (w 0x24bc07b887305aa 0x1dfc3ba86ff12ba 0x23425e86130ee6 0x70c0e381b70fea)) (q (w 0x15444c87cd00e2 0xfc421800f11b6 0x222446c8367003e 0x3bc28188d880e3) (w 0x22240388367003e 0x126c12d828a8137 0x22241b383ff000a 0xa2425e85a4800b)))) (q (q (q (w 0x35b4036825f11b2 0xe941f184cf03c2 0x26c3fa8005004e 0x7c00788db005a) (w 0x16038888906ce 0x5840988009067d 0x314066829b1476 0x25e449784cf0182)) (q (w 0x1dd456388870dfe 0x338c25e82530ee6 0xb5404187f511b2 0x22643e6800510e6) (w 0x7c01f884300aa 0x1c430a888906ce 0x1d6a002c00f11b6 0xd1c0ab85bf0ab2))) (q (q (w 0x126c1b383a504b2 0x140e381b7011a 0xc940aa40099112 0x221c3b9803710b6) (w 0x236467184bd04a6 0x1fd4004887305aa 0x22643e680050386 0x7c01f884300aa)) (q (w 0x16038888906ce 0x1c400f800f0349 0x3d42a84005800a 0x2340b680f68013) (w 0x49a013c1c1036a 0x59404680510692 0x210c00187f5029e 0x564324402d807e)))))) (q (q (q (q (q (w 0x5b41a3875b027a 0x371a01bcd6d04be 0x97c01b802d098a 0x1fd4319826f1ada) (w 0x27c0b688430006 0x1401f88d90c3e 0x18cc1378d6d0012 0xfc42180030fea)) (q (w 0xea004c16d000a 0x5b400481c1036a 0xfc42180030fea 0x1c3bf4009800a) (w 0x23643e688c519ba 0xfc4218005003e 0x122003c00910e6 0x31343544009893e))) (q (q (w 0xf5438a841709ae 0x12bc3bf85c9158a 0x216c1898cdd030e 0x15444c87cd0012) (w 0xfc42180030fea 0x3c46d86150092 0x16002801f000e 0xcc42dc841f198d)) (q (w 0x13042bf82910a52 0x1e0e1863302f2 0xfc00781d911b5 0x14c2003c005000e) (w 0x6ac03980fb085e 0x6c06b837b03da 0x15d46e381f710e6 0xafc2d5801514c6)))) (q (q (q (w 0xfc42188990f9a 0x13042bf82910c6a 0x2364444800f11b6 0x26002885b000e) (w 0x2224004816911b1 0x1444c87cd000e 0x1e42d800f11b6 0x21ca004c5811151)) (q (w 0xffc25b821f08d2 0x5fc0a08505118a 0x1044294852b091e 0x236c02a85ab0012) (w 0x72c0bc8005001e 0xc44488d90afe 0x263fa803f1086 0x1fd4004808b11b1))) (q (q (w 0x1444c87cd000e 0xfc421800f11b6 0x1e64444400790b6 0x57a004c00f11b6) (w 0x3a401284910262 0x15fc03f839f093a 0x87c43986330982 0x140048331024a)) (q (w 0x216c01f800f11b6 0x236a00dc635000e 0x236200fc00f191e 0x7c3c5897508ae) (w 0x1fd401f884300aa 0x6e00380050036 0x236445480bd10e5 0x494319839f043e))))) (q (q (q (q (w 0x22643e681c30662 0xfc421800f11b6 0x216c003801b0012 0xa044624009800a) (w 0x7c3c2803f1086 0x216c00280090fea 0x76a003c01b000e 0x5e40e58113064a)) (q (w 0x24c09d80a08013 0x1fd431a86330982 0x210c00488890006 0x91a004c007007e) (w 0x24bc002826d0aea 0x2446c8cdd0eea 0x1c00187f50626 0xfc421800f1112))) (q (q (w 0x71c16883f88037 0x21cc65a821f0432 0xc943fa88d904e2 0x2400d8113009a) (w 0xfc42188990f9a 0x1c002800f11b6 0x1dfc0f287748013 0xfda00dc7f519c6)) (q (w 0x1fd431a83290c66 0xfc42188890006 0x15a2012c8d9000e 0x2400285ab088a) (w 0x1fd446c800f11b6 0x960038025009a 0xc0b880610fe9 0xfc42188990f9a)))) (q (q (q (w 0x1c002800f11b6 0xb646c80250012 0xb4444804d0035 0x1f34004802511b2) (w 0x210c00788db1132 0x160038005007e 0x49c0c081290379 0xc243c480e906f6)) (q (w 0x33c02b866f03ba 0x2a146e380c1018e 0x15d448886f91232 0x15444c87cd0862) (w 0x3c46d82d3000a 0xc3fa84c111b2 0x19da003c03f1086 0x1e4438a8c4f1b26))) (q (q (w 0x7c433a86710cca 0x2a1404a80c7019e 0x244437c88c51232 0x22643e685ab0862) (w 0x3c46d82d3000a 0x1c004c03f1086 0x6f4094819a800f 0x3a41bd812709d6)) (q (w 0x19bc0ee83090f12 0x30406380cf00ae 0x2a1426080091b8e 0x15d448886f91232) (w 0xc3fa80070862 0x1402a88990f9a 0x2364169800f11b6 0x502003c03f1086))))))) (q (q (q (q (q (q (w 0x267426084010b72 0x30406587f50662 0x5e4002803f1086 0x8ac3ad40099112) (w 0xb2c19885db023a 0x115c3fa401b9112 0x1546e3817b0036 0x2448c89050eea)) (q (w 0x236400388890596 0x402004c03f1086 0x8ec08a818302fe 0xcc4092899d023e) (w 0x3c46d803f000a 0x24003888902f2 0x2b2003c85b0256 0x1400387f50196))) (q (q (w 0xfc42188d905a6 0x15e41db400790b6 0x1f346a0839506f6 0x1c5419480051132) (w 0x184c3ba892f0efe 0xc3fa83130966 0x236c42180551152 0x2646c803f001e)) (q (w 0x6e100820f0eb5 0x85c3ad80db0125 0x15c263801b00d2 0x6e00187f50652) (w 0x4ac003803f1086 0x21cc07a8316804b 0x8c42c581ef0be6 0xc3fa83290aea)))) (q (q (q (w 0x3c46d803f1086 0x4ac46c8007004a 0xc9454486f4804b 0x5fc16e402d8226) (w 0xb401bc10f0a0a 0x94444832502f2 0x1e4424a4007800e 0x1f34444807b08fa)) (q (w 0x236c01f88431132 0x52c0544025801e 0x21cc1c980c9010a 0xcc4092899d053a) (w 0x1402a88990f9a 0x1c01283cb05a6 0x210c46c800f11b6 0x2c02028c85b007e))) (q (q (w 0x1443fa80cb0bd2 0x1401f884311b2 0x112c002405190b6 0x18600788db007e) (w 0x11145804069800e 0x236403487f50196 0xfc421800500a2 0x146003885b004a)) (q (w 0x7e00f82a30fe9 0x1c42d80610049 0x216c028801f0256 0x1c01f8843000a) (w 0x31ba004c009003f 0xa7433780b30326 0x21cc17681cf0746 0xb5c4ae8687125e))))) (q (q (q (q (w 0x13543bf877505aa 0x291c510888709ba 0x32c46c85e9158e 0x24444804d0fea) (w 0x1444c87cd1152 0x3c46d803f1086 0x2222004c01f000e 0x7c01f88430036)) (q (w 0x182c4bf40098012 0x236400788db0aea 0xc3fa8329000e 0x7c01f88431112) (w 0x1dd422b40078012 0x236402a804f120a 0x7c003804d0fea 0x26002803f1086))) (q (q (w 0x1c004857501d9 0x63a003c01f11b2 0x236c44c87cd0112 0x23640038005001e) (w 0x2602004c88910b6 0xabc25782cd0bda 0x1fd446c80090626 0x1544448003034e)) (q (w 0x1c26d803f1086 0x2600788db000a 0x12e40f782e91151 0xa7443983e9086a) (w 0x49426d80550596 0x140038c5f0fea 0xfc00788db1086 0x1462f87f503b2)))) (q (q (q (w 0x3c46d803f1086 0x1646c8009000e 0x1dc0b340078af6 0x18f2004c25d01ee) (w 0xc423400f8436 0x79c11982c5001e 0x6e29d8474801f 0x6f4046845308a1)) (q (w 0x7e263812902e6 0x9647281e70bcd 0xfe47280df10bd 0x1ea4197823901a9) (w 0x5b412e803a809f 0x146080811e8077 0x60c0c0817f003d 0x269c2ef406183ce))) (q (q (w 0x14006803f108e 0xbfc01f800480d3 0x244073887680e3 0x1ce07885a304ee) (w 0x1fe44648301033e 0x140388847004a 0x96212806904fe 0xbf201fc2ff007d)) (q (w 0x28c13c407196d6 0x17ec02e86dd0612 0x13ec315868d0892 0x135438686e1125e) (w 0xf641c2838709ba 0x67c37c80911312 0xafc43b8b750862 0x16bc3ea889d14c6)))))) (q (q (q (q (q (w 0x23240788611000a 0xfc42388e50ff2 0x1a4002827f004a 0x29e42954025884a) (w 0x18d4319861d02be 0x7a01fc4c108f6 0x1844dc8429029e 0xfc0a1812b0346)) (q (w 0x1bbc372827d00b6 0x211c0fc8a010ade 0x1c5c2ca847b000a 0x6415f81e70bea) (w 0x7e21f802504fe 0x211c0bb81b910ed 0x7c162800f0006 0x9fc012801903ce))) (q (q (w 0x1fe2007c007084a 0xc9c0aa4019840e 0x4543d88a80803f 0x123c040402586f6) (w 0x5fc37a808d19b2 0x6040c1812902e6 0x60201fc41102f2 0x94419b405d82e6)) (q (w 0x72c1b383fe80c3 0x1de11181ec80d3 0x100403fc3310ff1 0x7443fc40818a0a) (w 0xb404040838102 0x332a016c1790226 0x21626080818662 0xb40a087f903a6)))) (q (q (q (w 0x5e4041800f02fe 0x18ba016c17f001e 0x14a4687892f099e 0x22b4012848f0dee) (w 0x12ac46484b5084a 0x5040e9802d02f2 0x3c08a88770c36 0x22615080b08107)) (q (w 0x9407886110df5 0x13dc04188c9084a 0xd0a041c00f005a 0x22e0bc829d0b5a) (w 0x24630880f10559 0xfa049c05d02f9 0x21dc04888ad0036 0x104374872b0116))) (q (q (w 0x5e42ea8069108e 0x18440bf850509ee 0xb404188c9084a 0xffa00dc005001e) (w 0xfa034c1cb043e 0x12d4456808b8ade 0x2a041848069012e 0xb4c4a186e9124a)) (q (w 0xf2c43b8045108e 0x184407887d502f2 0x22b2022c8c9084a 0x109430880f1055a) (w 0xc7c374872b0116 0x72c1ff81eb108e 0xb402288c902f2 0x3c27b817f0a0a))))) (q (q (q (q (w 0x2b542ee408b800a 0x7b204ac8470476 0x102a04bc129045e 0x1bd404b853b0846) (w 0x12d404a832b0802 0xb6c3088179115a 0x23240458335084a 0x141400d80450c36)) (q (w 0xb404184f702fe 0x24a04ac005001e 0x1404558803d0ade 0x211c11d83ff0326) (w 0xcd40bf850502f2 0x88c120403d8822 0x25c10586f70612 0xcac2008b6b0dea))) (q (q (w 0xb6c0458095007a 0x3c4308801b008a 0x140bc84251192 0xb40bf800f0a0a) (w 0x2143fc401b8106 0x3c0a081d3001a 0xf62528846805b 0xcec2bf813102c1)) (q (w 0x844f987010182 0xf6c01288470dee 0x5040e9837b0656 0x45443b82db0c36) (w 0xc7a010c42501e2 0xb7c42383c712b6 0x1374030402586ce 0x1be438081370672)))) (q (q (q (w 0x8fa022c61b0dee 0x4cc153406196d6 0xce419d824d0056 0x14b405780608057) (w 0x22b42b9825480c3 0x20c20885328107 0x88c03084e11ada 0xf41508045061a)) (q (w 0x18440108121004a 0xb6c01688c901e2 0x21dc282808f03a6 0xdec08a814d0282) (w 0x10943ea889d02f2 0x86002800f0036 0x6c012c1790305 0xa9200dc021001e))) (q (q (w 0x861fe83fb037e 0x6a016c22b143d 0x28f4420401b800e 0x15ec472403d89ee) (w 0x6e00d8045800a 0x17d2030c58d0841 0x6c00781790392 0x18ec67e80608107)) (q (w 0x3c0bc85f480c3 0x65403440858036 0x242012c179004a 0x1cac0c188ad09ee) (w 0xc7c2b786e9007e 0x5e4464884710be 0xd4c1ed8c3f000e 0xc941628083010a)))))))) (q (q (q (q (q (q (q (w 0x3c002832b0662 0x840c0403f8036 0x15bc142402182f2 0x4840a0802080d3) (w 0x20423b402182f2 0x117c295817f00a2 0x130418d847b0a52 0x5e4162804d03a2)) (q (w 0x20e01f801b001e 0x211a01bc179006d 0x8241bd80070ca2 0xfc01b802106ca) (w 0x76c007801b0106 0x6e01f800f02f2 0x6c37a83df00d1 0x3c0bc803f0042))) (q (q (w 0x2ec34d400f800a 0x2e4c62682e70d4a 0x1e4437f871512ba 0xb5430d890f0f0a) (w 0x6e0fe81f500aa 0xa2004c0270011 0x18cc004402182e6 0x53c130400982da)) (q (w 0x78466c805d02e6 0x6c00940098012 0x1f5429a800910ee 0x211c2d18425113a) (w 0x1f541ba40098032 0x18c43c88425113a 0x211c2d1800909b6 0x15bc13f800f0032)))) (q (q (q (w 0x142bd87f9000a 0x184c18984a88013 0x2392009c0550c1e 0x26002857b0012) (w 0x211c212807300c9 0x242bd81ad0006 0x11413f800f000a 0x6621d80208013)) (q (w 0x1da200dc2430b15 0x862a585970c4a 0x2912013c59f0011 0x6461f837d00ee) (w 0x363c31f8d6902e6 0x9c0d38009000a 0x81c423827f001e 0x35b200cc0050ade))) (q (q (w 0x150417e851101a2 0x7fc10e88470f52 0x15ec13f80090032 0x15bc1124019800a) (w 0xce424081968053 0xa7c18e82970be2 0x1b4c01080290576 0x31c0fa8b8d0ce2)) (q (w 0x227449a8a85019e 0x249437f89050d46 0x1c2c3868711005e 0x1545b08bb3148a) (w 0xb6c1be81a7108e 0xdbc1ae8c3f0af6 0x2400280270032 0x1092004c27f001e))))) (q (q (q (q (w 0x2600280090af6 0xc4392801511c9 0x1ba437789250eb2 0x22342d382ff1402) (w 0x211c212800503f2 0x38c2a240158012 0x128a00ac015065e 0x2ce4395837b0496)) (q (w 0x12c430880f10e16 0x14d43fc806517a6 0x14007801511ca 0x10944468009057e) (w 0x20ca00ac0050af6 0x56a00cc7e70006 0x89c13e83d900b6 0x244443b86e50e1e))) (q (q (w 0x16f4500837d0dde 0xafc1168633084a 0x7e444680150b4e 0x1fe40028009108e) (w 0x8644688470006 0x8410d80e30789 0x2a1200ac007002a 0x7e40d384250186)) (q (w 0x240078005108e 0x86002857b002a 0x5dc2124027887e 0x333c03240298ff2) (w 0x361438786b70182 0x5401387f9084a 0xd64038800f0012 0x84013802910ee)))) (q (q (q (w 0x2392010c009002a 0x142d382bf1262 0x8400a800f0012 0xe7a004c27f000e) (w 0x1200ac1c30c66 0x73404040218ade 0x3ac15b4027809a 0xbe0f58a7c8053)) (q (w 0x109201bc2e11191 0x2c201fc847150a 0x274046404583d6 0x50414281830a42) (w 0x13140758057004e 0xcc401080090256 0xa400440278012 0x1fe401b800e8053))) (q (q (w 0xa400281f9004e 0x95a013c847084a 0x7413e827b0572 0x1b7c2be80870002) (w 0x308c2fc86810a9e 0x18ac4878cdf09f6 0x16bc37287590f16 0x227447286ef1222)) (q (w 0x211c0fc800f007e 0x1e2000c027000a 0x13141cf8c470a0a 0x1c000401d80ae) (w 0xd9403080f88003 0x4004800f01d6 0x40228008804f 0x42f180088053)))))) (q (q (q (q (q (w 0x13608587f8807f 0xae16d802b0619 0x2c5c29e85e50131 0x13e427f802b071e) (w 0x186c464861101e2 0x148c5fb834d10ee 0x1d2c02680b116ca 0x1e143c789250dfe)) (q (w 0x1fe426d81850342 0x22743ea842511ca 0x3c0028029007e 0x9c00080210012) (w 0x9e19580e48003 0x99a000c0070001 0xb2c07e402981d6 0xd9c00f403f86ce))) (q (q (w 0x2407581a8803f 0x13600388e50002 0x2ac025858f04d5 0x4540a08043014e) (w 0xcac15085d50806 0x8a2021c7a90596 0xd9c033404b8542 0x1761008bcc80b7)) (q (w 0x15bc09582e9003a 0x2400082cb000a 0x15ec3fc800900fe 0x2b2c0ae4061800a) (w 0x14543c8813112ba 0x21dc58c806d121e 0x454089814107ca 0x2efa032c36706f6)))) (q (q (q (w 0xb9430d80550a92 0x243c3c8895d05aa 0x19e002804d0b46 0x26e466c80b700d5) (w 0xec1a1806d04be 0x187c00483670596 0x19c43b805b0002 0x1402685a300ca)) (q (w 0x157a01dc0010012 0x71c098815d0182 0x44c0a0851500da 0xe62032c36706f6) (w 0xb5417281ef0ade 0x6dc0e3849b011a 0x1e444ae806509ce 0x168c1b382d5121e))) (q (q (w 0x45402d84e680cb 0x1401d806510ee 0x40048367009a 0x16c201dc0050af6) (w 0x4c43718877022a 0x18c43c886c902a2 0x317c0d084db0b46 0x3c002803b0196)) (q (w 0x18402680010012 0x38c40e400f867a 0xa8419588808077 0x60048001001e) (w 0xe92004c2090735 0x3e20183fb038e 0x5603f80150ff1 0x250c37482811191))))) (q (q (q (q (w 0x1421282d3002a 0x211c0008049111a 0x33642358166802b 0x21dc0d88ce507ea) (w 0x1fe42e6896906f6 0x23240178d550c7e 0xc8442f88e51ab6 0x223400a81eb01c6)) (q (w 0x239200ac0010092 0x12444680150012 0xa5442340098002 0xbe0008005002b) (w 0x1244468425008a 0x52004c0090002 0x12444680050656 0xd4c1a340158002))) (q (q (w 0x4b443b8b09031a 0x25e40dd81e9190e 0x8ac374850503e6 0x36c5e682eb0442) (w 0x15c00e88c90182 0x223403f87f9098a 0x140fc800d0092 0x211c010800105a6)) (q (w 0x7e42128037084a 0xde0048847000a 0x74408f86db00a1 0x129420882c500fe) (w 0xe8423d88770726 0x2234423803708e2 0x239400480010092 0x2c201bc00d084a)))) (q (q (q (w 0x124446803706ca 0x1f201bc8e50002 0x15c02389b916d6 0x1092022c1d1098e) (w 0x2322017c037005e 0x2c41a688770246 0x14024888d005e 0x11e21280370002)) (q (w 0x9f436981fb0ce1 0xac63d82c1044a 0x93c09a88c901e2 0xb6c19d8b4f00c6) (w 0xd343fc88770726 0x8401780b1008a 0x10943068015008e 0x2274024888d0b4e))) (q (q (w 0x25e437f89250faa 0x1aec3c886e70f0a 0x430a80050012 0x1d0c6314009806e) (w 0x2409540159422 0x98c11b82b28013 0x22015c2c9045e 0x146a004c0050af6)) (q (w 0x34c212402f8456 0x192c0048877161a 0xc44bc86ff0002 0x336201bc847124a) (w 0xe94046856f0056 0x9bc0b0806d027a 0x3042bf81cb02ce 0x10943fc89190082))))))) (q (q (q (q (q (q (w 0x1e444ae8037053a 0x40028bf10f0a 0x224423800d0012 0xde0048007111a) (w 0x1c44685c311c9 0x140798009006e 0x15bc01740378002 0xcc420f8007179a)) (q (w 0x15c004800503a2 0xbc2bd8644805f 0x4002812b006e 0xde0048300805f) (w 0xfa022c2cb05d1 0x240178001034a 0xba023c7f9007f 0xfc3f3800105b2))) (q (q (w 0xd9c2e2403f808e 0xfc023c22d0012 0x40d2801e807f 0x55200fc009005e) (w 0xbc0008325034a 0xfc024c00906ce 0x294464403f808e 0xd9c017800107fe)) (q (w 0x4201fc03f0012 0xac66c80750b7e 0x6dc0e383e5011a 0xd9c179800f007e) (w 0xb2c0178001034a 0x11040c4400f8012 0x32448784d10f0a 0x1f5400788770726)))) (q (q (q (w 0x224423802f0002 0x8400285a30012 0x338a007c8e510be 0x4017802b98a6) (w 0x4441958832807f 0x3e003800e809b 0x3a028c5a30009 0x2252007c0470092)) (q (w 0x2144000802f0066 0x3b44334033801e 0x1fb4671877303aa 0x10240178001003e) (w 0x24019804b1072 0x11c0028571001e 0x223a007c00f113a 0x14400fc00100be))) (q (q (w 0xfc00f4033801e 0x10da01fc033001e 0x40178009009e 0xc403d8012808f) (w 0x1e443c5892512ea 0xbc0008a3b0f0a 0xfc20d804700a6 0x7c01780010066)) (q (w 0xc0441b4031801e 0xc1a01fc00f0012 0x40188047846a 0xc6007802f0012) (w 0xba024c5a10785 0xd2025c2ff0026 0x7c01780010056 0xfe01f8033001e))))) (q (q (q (q (w 0x2401882ff0091 0xac20d403f807e 0xbc0198001003e 0x6c1f6402b801e) (w 0xc400482310056 0x12a00dc17b001e 0x28ec20d878b12ea 0xcc01f801b0006)) (q (w 0xc40078001003e 0xbc0048001008e 0xc0441c401b801e 0x21f400480350006) (w 0x400786450036 0x12bc3958ca2803f 0x214400983130ee6 0xdc41c810d05a6))) (q (q (w 0x102443e805f003e 0x3c32286010036 0x3e0178001000a 0x2400380890c89) (w 0x12b460a40138002 0x2f3400e88ad1192 0xb2c017829d05e6 0x400386450012)) (q (w 0x30fc64388c88037 0x10403f87f90036 0x1e3c4bc895d0e96 0x136c63487850f22) (w 0x1914007802f0c2a 0x6e0028001000e 0x32c46484b10991 0x192c017800f0342)))) (q (q (q (w 0x40038013108e 0xd243448022803f 0x2f346c78cd904be 0xbcc0ff801f0ff2) (w 0x6c00788e50596 0x2414e8013108e 0x6e00080070c8a 0x1400d842d187d)) (q (w 0x7e000802f000e 0x2400e805d0089 0x2600080070c8a 0x54256814717d1) (w 0x1d2c19d8009115a 0x321c3ce879b0e0a 0x1fc3fc88c909fa 0xb4c322802f003e))) (q (q (w 0x6c61f83930c42 0x4c4238005001e 0x217a000c001000e 0x60108001000e) (w 0x600080070019 0xcac01d40058a8e 0x23bc000400786ce 0x2004c36706d2)) (q (w 0x17a42b3400d8aca 0x181c00485ab001a 0x1c31481528013 0x8144a640078002) (w 0x87c1a1801104ca 0x29240138835022a 0x1dd449780071a86 0x54a003c00106ee)))))) (q (q (q (q (q (w 0x92007c36706d2 0x350c0138835022a 0x184c3ba892f001e 0x24003800d0fbe) (w 0x1e081804d0c0e 0x18041d3834f0acd 0x145c00040098002 0x18043098775125e)) (q (w 0x240008c8b0bd2 0x104c0c285d28013 0x16043ba883b125e 0x3e000883306ee) (w 0x25d41bb8c8b10a5 0x16ac0c284bb0f16 0x4007832b0426 0x45401e8182801f))) (q (q (w 0x1cac497890f106a 0xd3c30987730eea 0x5e441983a70c8e 0x5e402140138002) (w 0x155c20c811a802b 0x464582150037 0x3c0098015003b 0x162003c0070012)) (q (w 0xcac4d482fb005a 0x1c4238a49042a 0x1132003c0010206 0x3e00e800116f6) (w 0x211a004c2750012 0x1c0048645001e 0x2600d8000800f 0x1c009c1c511c9)))) (q (q (q (w 0x561088000800f 0xfba00dc5530001 0x7600080391492 0xcac02c822b0edd) (w 0x322c0008a49042a 0x9d400385e30002 0x3e20d800e803f 0x3a010cc8b0001)) (q (w 0x1c13a801f087e 0x3e0838000800f 0x10640004007800e 0x8e1028000803f) (w 0x2012c5570001 0x292400040278b66 0xb641f80008057 0x2017c9650001))) (q (q (w 0x36fc00040319352 0xd65e880008067 0x200bc0170001 0x124c0004037933e) (w 0x1600280be8073 0x92000c6ad0001 0x5400bc017006a 0x16ac3ef8568802b)) (q (w 0x143b3403b8062 0x9a400f84d90b06 0x1e4400d895d004a 0x28ec0f881f70f0a) (w 0x185402a85ab0872 0x217c16987f90faa 0x1600380150076 0x7e30a82d30871))))) (q (q (q (q (w 0x1f9c2d5806f0ad1 0x7c42f403b803e 0x1c00281ef0076 0x42002c013002a) (w 0x160442940078046 0x5600e80048027 0x5c00a80310011 0x2401580068013)) (q (w 0x119400840078c4e 0x6c01380348013 0x560028011804a 0x8c27a802b1365) (w 0x5c2ce8ce2802f 0xaac62a401783de 0x20cc00c885319c6 0x139427a81ef002e))) (q (q (w 0x5600280150066 0x45c43f839308c1 0x160441d88a50006 0x315430940178066) (w 0x20cc00c88530556 0x180400881ef002e 0x5e01982c50bd2 0xe2400587730a19)) (q (w 0x160421388a510fe 0xcc2f4802b0012 0x1400a8017058a 0x2600280330026) (w 0x2e01c802f0035 0x712002c009000a 0xb401b4009800e 0x4200ac1530042)))) (q (q (w 0xa2008c01509ea 0xaac429887f0c9a 0x4a001c0030196 0x257400680031232) (w 0x4402a86130efe 0x2001c28f11ee 0x14004800303ce 0x400588e48003)) (q (w 0x600e800f000e 0x400684d30aea 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h52 h56 h58 h64 h73 h84 h105 h107 h109 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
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
  have good : Claims4 f s2402541 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3963,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z891 84),Z1657,(R u57 Z3000 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4068,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1121,(R u56 Z2025 56),Z3331⟩,⟨(R (R Z545 u73 73) u107 107),Z1358,Z2392,Z3591⟩,⟨(R u71 Z736 71),Z1556,(R u56 (R u52 Z2664 52) 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,Z915,Z1765,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z344 7),Z4101,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1149 7),(R Z2191 u41 41),Z3395⟩,⟨Z581,Z1421,(R Z2460 u64 64),Z3665⟩,⟨Z771,Z1579,Z2762,Z3896⟩⟩,⟨⟨⟨Z159,(R Z4026 u107 107),Z159,Z159⟩,(R (R u84 Z1018 84) u116 116),(R u37 Z1875 37),Z3211⟩,⟨⟨Z440,Z4131,Z440,Z440⟩,(R u56 Z1198 56),(R u106 Z2260 106),Z3446⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1487,(R u57 Z2503 57),Z3757⟩,⟨Z795,Z1598,(R Z2800 u120 120),Z3916⟩⟩,⟨⟨⟨Z263,Z4048,Z263,Z263⟩,Z1060,(R u101 Z1936 101),Z3294⟩,⟨⟨(R u106 Z484 106),Z4160,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u57 Z1253 57),(R u106 Z2366 106),Z3528⟩,⟨Z701,Z1537,(R u52 Z2604 52),Z3828⟩,⟨(R u1 Z821 1),Z1636,(R u56 (R u52 Z2860 52) 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z897,(R u37 (R u1 Z1678 1) 37),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z328 71),Z4073,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1126,(R u56 Z2031 56),Z3341⟩,⟨Z559,(R Z1365 u28 28),Z2418,Z3613⟩,⟨(R u71 Z745 71),Z1560,(R u37 Z2716 37),Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z945 84),(R (R Z1817 u97 97) u107 107),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4108,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1169 71),(R Z2196 u41 41),Z3424⟩,⟨Z595,(R u84 Z1428 84),Z2471,Z3691⟩,⟨Z775,Z1583,(R u56 Z2767 56),Z3902⟩⟩,⟨⟨⟨Z180,Z4032,Z180,Z180⟩,(R (R u84 Z1022 84) u116 116),(R u37 (R Z1888 u5 5) 37),(R Z3234 u64 64)⟩,⟨⟨Z451,(R (R Z4144 u107 107) u124 124),Z451,Z451⟩,(R u84 Z1213 84),(R u37 Z2278 37),Z3458⟩,⟨Z657,(R (R Z1498 u89 89) u125 125),(R u52 Z2545 52),Z3761⟩,⟨Z799,Z1605,(R u56 Z2808 56),Z3925⟩⟩,⟨⟨⟨Z284,Z4053,Z284,Z284⟩,(R Z1073 u69 69),(R u101 Z1940 101),(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z493,Z4167,Z493,Z493⟩,(R (R Z1312 u28 28) u58 58),Z2370,Z3563⟩,⟨Z705,Z1541,(R (R Z2643 u113 113) u116 116),Z3835⟩,⟨(R u65 Z843 65),Z1641,(R u56 Z2869 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3975,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u84 Z903 84),Z1750,(R u57 Z3015 57)⟩,⟨⟨(R u7 Z335 7),Z4078,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1135 7),(R Z2060 u120 120),Z3372⟩,⟨(R Z570 u28 28),Z1373,Z2436,Z3617⟩,⟨(R u71 Z751 71),Z1565,(R u101 Z2742 101),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4016,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z952 84),Z1848,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4113,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),Z2230,Z3430⟩,⟨Z599,(R u84 Z1437 84),Z2483,Z3724⟩,⟨Z779,Z1588,Z2773,Z3906⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4036,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1032,(R u37 Z1907 37),Z3246⟩,⟨⟨(R Z462 u42 42),Z4148,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u84 Z1225 84),Z2332,Z3491⟩,⟨(R Z675 u30 30),Z1529,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3773⟩,⟨Z803,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2817,Z3929⟩⟩,⟨⟨⟨Z290,Z4058,Z290,Z290⟩,Z1083,(R u37 (R u7 Z1971 7) 37),Z3319⟩,⟨Z503,Z1326,(R u106 Z2374 106),Z3569⟩,⟨(R u7 Z714 7),Z1545,(R u52 Z2649 52),Z3854⟩,⟨Z869,Z1647,(R (R u56 Z2883 56) u64 64),(R Z3952 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3999,(R u1 Z38 1),(R u1 Z38 1)⟩,Z907,(R u106 Z1755 106),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z340 7),Z4091,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1143 7),(R u106 (R u105 Z2150 105) 106),Z3385⟩,⟨Z574,(R (R Z1390 u89 89) u123 123),Z2448,Z3635⟩,⟨Z764,Z1571,(R u56 Z2755 56),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4020,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z998 84),(R Z1868 u116 116),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z389 1),Z4123,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u56 Z1186 56),Z2240,Z3437⟩,⟨(R Z621 u5 5),(R Z1469 u30 30),Z2487,Z3749⟩,⟨Z788,Z1592,Z2796,Z3910⟩⟩,⟨⟨⟨Z189,Z4043,Z189,Z189⟩,Z1051,(R u37 Z1913 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z480,(R Z4155 u124 124),Z480,Z480⟩,(R u57 Z1245 57),Z2344,Z3519⟩,⟨Z687,Z1533,(R (R Z2592 u113 113) u122 122),Z3780⟩,⟨Z809,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2847,Z3935⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4063,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1100 u30 30),(R u101 (R u71 Z1997 71) 101),Z3325⟩,⟨Z515,(R (R Z1337 u89 89) u122 122),Z2383,Z3575⟩,⟨(R u7 Z722 7),Z1551,(R u52 Z2655 52),Z3861⟩,⟨Z882,Z1653,(R u57 Z2923 57),(R Z3957 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3964,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z892 84),Z1658,(R u57 Z3001 57)⟩,⟨⟨(R u71 Z320 71),Z4069,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1123,(R u56 Z2028 56),Z3333⟩,⟨Z546,(R Z1362 u28 28),Z2404,Z3593⟩,⟨(R u71 Z739 71),Z1557,Z2700,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4005,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,Z1773,(R u57 Z3123 57)⟩,⟨⟨Z360,Z4103,Z360,Z360⟩,(R u71 Z1163 71),(R Z2193 u41 41),Z3397⟩,⟨Z583,(R u84 Z1422 84),(R Z2461 u64 64),Z3666⟩,⟨Z772,Z1580,(R u56 Z2764 56),Z3897⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4028,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u84 Z1019 84) u116 116),(R u37 Z1879 37),Z3226⟩,⟨⟨Z441,(R Z4140 u107 107),Z441,Z441⟩,(R u56 Z1202 56),(R u106 Z2262 106),Z3449⟩,⟨Z652,(R (R Z1495 u89 89) u125 125),(R u57 Z2506 57),Z3758⟩,⟨Z796,Z1600,(R Z2802 u120 120),Z3919⟩⟩,⟨⟨⟨Z264,Z4049,Z264,Z264⟩,Z1064,(R u101 Z1937 101),Z3300⟩,⟨⟨(R u106 Z485 106),Z4161,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1288,(R u106 Z2367 106),Z3530⟩,⟨Z702,Z1538,Z2613,Z3829⟩,⟨(R u1 Z823 1),Z1637,(R u56 Z2863 56),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3969,(R u65 Z19 65),(R u65 Z19 65)⟩,Z899,Z1712,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z331 71),Z4074,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1128,Z2033,Z3351⟩,⟨Z561,(R Z1366 u28 28),(R (R Z2430 u107 107) u109 109),Z3614⟩,⟨(R u71 Z746 71),Z1562,Z2722,Z3876⟩⟩,⟨⟨⟨Z87,Z4011,Z87,Z87⟩,(R u84 Z947 84),Z1818,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4109,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2223,Z3425⟩,⟨Z596,(R u84 Z1431 84),Z2479,Z3716⟩,⟨Z776,Z1584,(R u56 Z2768 56),Z3903⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4033,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1023,(R u101 Z1892 101),(R Z3235 u64 64)⟩,⟨⟨Z452,(R Z4145 u107 107),Z452,Z452⟩,(R u84 Z1219 84),(R u37 Z2285 37),Z3469⟩,⟨Z659,(R (R Z1499 u89 89) u125 125),Z2548,Z3762⟩,⟨Z800,Z1606,(R u56 Z2811 56),Z3926⟩⟩,⟨⟨⟨Z285,Z4054,Z285,Z285⟩,(R Z1075 u69 69),(R u101 Z1941 101),(R (R Z3315 u120 120) u124 124)⟩,⟨Z497,(R (R Z1313 u30 30) u58 58),Z2371,Z3564⟩,⟨(R u7 Z707 7),Z1542,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3837⟩,⟨(R u65 Z849 65),Z1642,(R u56 (R u52 Z2872 52) 56),Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3977 u124 124),Z35,Z35⟩,(R u84 Z904 84),(R u106 Z1752 106),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4079,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1137 7),(R Z2061 u120 120),Z3373⟩,⟨(R Z571 u28 28),Z1384,Z2439,Z3618⟩,⟨Z758,Z1566,(R (R Z2748 u113 113) u125 125),Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4017,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,Z1857,Z3199⟩,⟨⟨(R u71 Z369 71),(R Z4116 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1177,Z2231,Z3432⟩,⟨Z602,(R Z1443 u124 124),Z2484,Z3743⟩,⟨Z780,Z1589,Z2784,Z3907⟩⟩,⟨⟨⟨Z185,Z4038,Z185,Z185⟩,Z1041,(R u37 Z1908 37),Z3247⟩,⟨⟨Z477,(R Z4150 u124 124),Z477,Z477⟩,(R u57 Z1239 57),Z2333,Z3500⟩,⟨(R Z676 u30 30),Z1530,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3774⟩,⟨Z804,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2824,Z3930⟩⟩,⟨⟨⟨Z291,Z4059,Z291,Z291⟩,Z1088,(R u37 (R u7 Z1973 7) 37),Z3321⟩,⟨Z509,Z1331,Z2375,Z3570⟩,⟨(R u7 Z716 7),Z1546,(R u52 Z2650 52),Z3858⟩,⟨Z871,Z1648,(R u57 Z2919 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4000,(R u1 Z41 1),(R u1 Z41 1)⟩,Z908,(R u106 Z1756 106),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z341 7),Z4093,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1145 7),(R u106 (R u105 Z2152 105) 106),Z3386⟩,⟨Z575,(R (R Z1391 u89 89) u123 123),Z2453,Z3644⟩,⟨Z768,Z1572,(R u56 Z2757 56),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4022,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1001 84),(R Z1869 u116 116),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z392 1),(R Z4126 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u56 Z1191 56),Z2241,Z3439⟩,⟨(R Z625 u5 5),(R Z1470 u30 30),(R u57 Z2490 57),Z3754⟩,⟨Z790,Z1594,Z2797,Z3911⟩⟩,⟨⟨⟨Z247,Z4044,Z247,Z247⟩,Z1054,(R u37 Z1914 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u106 Z481 106),Z4156,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u57 Z1248 57),Z2345,Z3521⟩,⟨Z690,Z1534,(R (R Z2593 u116 116) u122 122),Z3801⟩,⟨Z811,Z1633,Z2850,Z3936⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4064,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1101 u30 30),(R u101 (R u71 Z1999 71) 101),Z3326⟩,⟨Z519,(R (R Z1338 u89 89) u122 122),Z2385,Z3578⟩,⟨(R u7 Z723 7),Z1553,(R u56 (R u52 Z2658 52) 56),Z3862⟩,⟨Z883,Z1654,(R u57 Z2925 57),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3965,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z894 84),(R u37 (R u1 Z1666 1) 37),(R u57 Z3002 57)⟩,⟨⟨(R u71 Z321 71),(R Z4071 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1124,Z2029,Z3337⟩,⟨Z547,(R Z1363 u28 28),Z2406,Z3596⟩,⟨(R u71 Z740 71),Z1558,(R u37 Z2703 37),Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z940 u20 20),Z1788,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z361 71),(R Z4106 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1165 71),(R Z2194 u41 41),Z3412⟩,⟨Z593,(R u84 Z1425 84),Z2468,Z3668⟩,⟨Z773,Z1581,(R u56 Z2765 56),Z3898⟩⟩,⟨⟨⟨Z178,Z4029,Z178,Z178⟩,(R (R u84 Z1020 84) u116 116),(R u37 Z1880 37),(R Z3232 u64 64)⟩,⟨⟨Z443,(R Z4141 u107 107),Z443,Z443⟩,(R u84 Z1209 84),(R u106 Z2264 106),Z3452⟩,⟨Z653,(R (R Z1496 u89 89) u125 125),Z2511,Z3759⟩,⟨Z797,Z1603,(R Z2803 u120 120),(R Z3923 u107 107)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4050,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1067,(R u101 Z1938 101),Z3306⟩,⟨⟨(R u106 Z486 106),(R Z4165 u124 124),(R u106 Z486 106),(R u106 Z486 106)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u106 Z2368 106),Z3531⟩,⟨Z703,Z1539,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3830⟩,⟨(R u1 Z830 1),Z1638,(R u56 (R u52 Z2865 52) 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3972 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z901 84),(R Z1734 u42 42),(R u57 Z3012 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4076 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1129,Z2048,Z3353⟩,⟨(R Z567 u28 28),Z1367,(R (R Z2434 u107 107) u109 109),Z3615⟩,⟨(R u71 Z748 71),Z1563,(R u101 Z2729 101),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4012,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z948 84),(R u52 Z1824 52),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4111 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),Z2228,Z3427⟩,⟨Z597,Z1432,Z2480,Z3719⟩,⟨Z777,Z1585,Z2770,Z3904⟩⟩,⟨⟨⟨Z182,Z4034,Z182,Z182⟩,Z1025,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R Z3236 u64 64)⟩,⟨⟨Z454,(R Z4146 u107 107),Z454,Z454⟩,(R u84 Z1220 84),(R u37 Z2291 37),Z3488⟩,⟨Z670,Z1527,(R u52 Z2554 52),Z3763⟩,⟨Z801,Z1614,(R u56 Z2813 56),Z3927⟩⟩,⟨⟨⟨Z287,Z4055,Z287,Z287⟩,Z1076,Z1957,(R (R Z3316 u120 120) u124 124)⟩,⟨Z499,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u106 Z2372 106),Z3566⟩,⟨(R u7 Z710 7),Z1543,(R (R Z2646 u113 113) u123 123),Z3840⟩,⟨(R (R Z859 u89 89) u113 113),Z1644,(R u56 Z2875 56),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3978,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z905 84),(R u106 Z1753 106),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z337 7),(R Z4087 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1139 7),(R u106 (R u105 Z2145 105) 106),Z3382⟩,⟨(R Z572 u28 28),(R Z1388 u89 89),Z2442,Z3619⟩,⟨Z759,Z1568,Z2753,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4018,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,Z1866,Z3200⟩,⟨⟨(R u71 Z370 71),Z4120,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,Z2232,Z3433⟩,⟨Z605,Z1447,Z2485,Z3745⟩,⟨Z785,Z1590,Z2786,Z3908⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4039,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1046 u5 5),(R u37 Z1909 37),Z3257⟩,⟨⟨Z478,Z4152,Z478,Z478⟩,(R u57 Z1242 57),Z2339,Z3501⟩,⟨(R Z678 u30 30),Z1531,(R (R Z2590 u113 113) u116 116),Z3776⟩,⟨Z805,(R (R Z1630 u30 30) u64 64),Z2843,(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z293,Z4060,Z293,Z293⟩,Z1089,(R u37 (R u7 Z1974 7) 37),Z3322⟩,⟨Z512,(R Z1335 u89 89),(R Z2379 u109 109),Z3572⟩,⟨(R u7 Z719 7),Z1547,(R u56 (R u52 Z2652 52) 56),Z3859⟩,⟨Z873,Z1651,(R u57 Z2920 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4001,(R u1 Z42 1),(R u1 Z42 1)⟩,Z909,(R u106 Z1758 106),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z342 7),(R Z4097 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1146 7),(R (R u106 Z2169 106) u122 122),Z3388⟩,⟨Z577,(R Z1392 u123 123),(R Z2456 u64 64),Z3645⟩,⟨Z769,Z1574,Z2758,Z3886⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R u84 Z1004 84),(R Z1870 u116 116),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),(R Z4127 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1196,Z2242,Z3443⟩,⟨Z628,(R Z1471 u30 30),(R u57 Z2493 57),Z3755⟩,⟨Z791,Z1595,Z2798,Z3913⟩⟩,⟨⟨⟨Z261,Z4045,Z261,Z261⟩,Z1056,(R u101 Z1932 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u106 Z482 106),Z4157,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u57 Z1250 57),Z2349,Z3524⟩,⟨Z699,Z1535,Z2594,Z3823⟩,⟨(R u1 Z814 1),Z1634,(R Z2855 u120 120),Z3937⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4065,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1102 u30 30),(R u101 (R u71 Z2000 71) 101),Z3327⟩,⟨Z525,(R (R Z1339 u89 89) u122 122),Z2388,Z3579⟩,⟨(R u7 Z725 7),Z1554,(R u56 (R u52 Z2659 52) 56),Z3863⟩,⟨Z884,Z1655,(R u57 Z2927 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3966,(R u1 Z17 1),(R u1 Z17 1)⟩,Z895,(R u37 (R u1 Z1672 1) 37),(R u57 Z3003 57)⟩,⟨⟨(R u71 Z327 71),Z4072,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1125,(R u56 Z2030 56),Z3339⟩,⟨Z553,(R Z1364 u28 28),Z2408,Z3610⟩,⟨(R u71 Z742 71),Z1559,(R u37 Z2710 37),Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4009 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z944 84),(R (R Z1813 u97 97) u107 107),Z3158⟩,⟨⟨(R u71 Z362 71),Z4107,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),Z2195,Z3415⟩,⟨Z594,Z1426,Z2470,Z3670⟩,⟨Z774,Z1582,(R u56 Z2766 56),Z3901⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4031 u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1021 84) u116 116),(R u37 Z1883 37),(R Z3233 u64 64)⟩,⟨⟨Z446,(R Z4142 u107 107),Z446,Z446⟩,Z1210,Z2267,Z3456⟩,⟨Z656,(R Z1497 u125 125),Z2541,Z3760⟩,⟨Z798,Z1604,Z2806,(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4051,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1072 u69 69),(R u101 Z1939 101),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R Z487 u73 73),(R Z4166 u124 124),(R Z487 u73 73),(R Z487 u73 73)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2369,Z3534⟩,⟨Z704,Z1540,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3833⟩,⟨(R u65 Z840 65),Z1639,(R u56 (R u52 Z2866 52) 56),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z902 84),(R u106 Z1749 106),(R u57 Z3013 57)⟩,⟨⟨Z334,Z4077,Z334,Z334⟩,(R u7 Z1132 7),Z2055,Z3359⟩,⟨(R Z569 u28 28),Z1372,Z2435,Z3616⟩,⟨(R u71 Z749 71),Z1564,(R u101 Z2736 101),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4014 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z950 84),Z1845,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z367 71),Z4112,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),Z2229,Z3428⟩,⟨Z598,(R u84 Z1434 84),Z2482,Z3722⟩,⟨Z778,Z1586,Z2771,Z3905⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4035,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1028,Z1905,Z3245⟩,⟨⟨Z457,Z4147,Z457,Z457⟩,Z1222,Z2329,Z3489⟩,⟨(R Z673 u30 30),Z1528,(R Z2566 u58 58),Z3764⟩,⟨Z802,(R (R Z1627 u28 28) u30 30),(R u56 Z2815 56),Z3928⟩⟩,⟨⟨⟨Z289,(R Z4057 u107 107),Z289,Z289⟩,Z1080,(R u37 (R u7 Z1962 7) 37),Z3317⟩,⟨Z500,Z1325,(R u106 Z2373 106),Z3568⟩,⟨(R u7 Z713 7),Z1544,(R u56 (R u52 Z2648 52) 56),Z3841⟩,⟨Z864,Z1646,(R u56 (R u52 Z2878 52) 56),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3979,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z906 84),Z1754,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1141 7),(R u106 (R u105 Z2148 105) 106),Z3384⟩,⟨Z573,(R (R Z1389 u89 89) u123 123),Z2444,Z3620⟩,⟨Z761,Z1569,(R u56 Z2754 56),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4019,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R Z1867 u116 116),Z3204⟩,⟨⟨Z386,Z4122,Z386,Z386⟩,Z1184,Z2233,Z3434⟩,⟨Z609,(R Z1468 u30 30),Z2486,Z3746⟩,⟨Z787,Z1591,Z2788,Z3909⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4042 u107 107),(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1049 u5 5),(R u37 Z1910 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u106 Z479 106),Z4153,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u57 Z1244 57),Z2343,Z3505⟩,⟨Z680,Z1532,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3778⟩,⟨Z808,(R (R Z1631 u28 28) u64 64),Z2845,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4062 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1098 u30 30),(R u101 (R u71 Z1988 71) 101),Z3324⟩,⟨Z514,(R (R Z1336 u89 89) u122 122),Z2382,Z3574⟩,⟨(R u7 Z720 7),Z1548,(R u56 (R u52 Z2653 52) 56),Z3860⟩,⟨Z881,Z1652,(R u57 Z2922 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,(R Z1761 u97 97),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z343 7),Z4099,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1148 7),Z2177,Z3390⟩,⟨Z579,(R (R Z1393 u89 89) u123 123),(R Z2458 u64 64),Z3663⟩,⟨Z770,Z1577,Z2760,Z3895⟩⟩,⟨⟨⟨Z156,Z4024,Z156,Z156⟩,(R u84 Z1017 84),(R u37 Z1873 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z401 1),Z4130,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u56 Z1197 56),Z2243,Z3445⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R Z1472 u30 30),(R u57 Z2497 57),Z3756⟩,⟨Z794,Z1597,Z2799,Z3915⟩⟩,⟨⟨⟨Z262,(R Z4047 u124 124),Z262,Z262⟩,Z1058,(R u101 Z1934 101),Z3293⟩,⟨⟨Z483,(R Z4159 u124 124),Z483,Z483⟩,(R u57 Z1251 57),(R Z2351 u42 42),Z3525⟩,⟨Z700,Z1536,(R u52 Z2601 52),Z3827⟩,⟨(R u1 Z817 1),Z1635,(R Z2856 u120 120),Z3938⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4067,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1111,Z2011,Z3328⟩,⟨(R (R Z541 u73 73) u107 107),Z1341,Z2389,Z3589⟩,⟨(R u71 Z733 71),Z1555,(R u52 Z2661 52),Z3864⟩,⟨(R Z887 u20 20),Z1656,(R (R u57 (R Z2929 u41 41) 57) u58 58),Z3962⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
