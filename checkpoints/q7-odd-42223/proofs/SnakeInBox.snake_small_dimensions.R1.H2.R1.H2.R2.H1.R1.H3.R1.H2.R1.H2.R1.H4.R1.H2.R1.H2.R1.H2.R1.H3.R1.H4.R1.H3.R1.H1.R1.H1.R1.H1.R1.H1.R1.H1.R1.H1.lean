import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1662489 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326235) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 106115691372719) (lf 123710025162911)) (node (node (lf 11678236816) (lf 100065759117336) (lf 11678236816) (lf 11678236816)) (lf 127005875364007) (lf 14362935495) (lf 61029942616135)) (node (node (lf 6641530511650192507012) (lf 126456320278586) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243499) (lf 5839167571) (lf 1067481769849749676)) (node (lf 981886983952621714) (lf 30239925518358) (lf 14967087323) (lf 68727664902236))) (node (node (node (lf 9463472261) (lf 3244337) (lf 9463472261) (lf 9463472261)) (lf 11476967587) (lf 4362584112) (lf 141302345490649)) (node (node (lf 14027071633) (lf 116558702215196) (lf 14027071633) (lf 14027071633)) (lf 828759099600830600) (lf 128107668906183) (lf 9076870068535266164902)) (node (node (lf 87421443301523) (lf 138551887888456) (lf 87421443301523) (lf 87421443301523)) (lf 1450033) (lf 50583239802948) (lf 1007699)) (node (lf 990879889489084556) (lf 106115288719541) (lf 53332555767885) (lf 69826371108926))) (node (node (node (lf 84122371432581) (lf 3162443) (lf 84122371432581) (lf 84122371432581)) (lf 10773132750418740527108) (lf 1153027619828400288) (lf 6913024035)) (node (node (lf 15944596496403) (lf 125355869110316) (lf 15944596496403) (lf 15944596496403)) (lf 129205167022243) (lf 1925325) (lf 7315742763)) (node (node (lf 17593863946248) (lf 139653010145376) (lf 17593863946248) (lf 17593863946248)) (lf 3557187603) (lf 52232641470487) (lf 1126035161941164210)) (node (lf 10671579287) (lf 4501284809600976371738) (lf 121510733455517) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (lf 125906229436549) (lf 117111478853765) (lf 486445941139456036)) (node (node (lf 86321931657363) (lf 139650057355316) (lf 86321931657363) (lf 86321931657363)) (lf 97318390292645) (lf 13758931085) (lf 68726792478765)) (node (lf 7969822190145161576584) (lf 3557179428) (lf 119311441764553) (lf 8255266875)) (node (lf 35736342700049) (lf 35738356211743) (lf 9298167940976408625308) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 140200686117023) (lf 140202699579551)) (node (node (lf 3288473609) (lf 116558433779736) (lf 3288473609) (lf 3288473609)) (lf 11208532105) (lf 44535120453701) (lf 495453140528414790)) (node (node (lf 1237015) (lf 109964048269376) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 5839151123) (lf 69826438324327)) (node (lf 414348759850500116) (lf 105015642841239) (lf 14967070931) (lf 1153060609606910172))) (node (node (node (lf 10000375941) (lf 3211583) (lf 10000375941) (lf 10000375941)) (lf 12013854883) (lf 106115691389105) (lf 123709890896033)) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (lf 1044936280432230536) (lf 119310502109321) (lf 57731273498697)) (node (node (lf 118208171548823) (lf 126458065109076) (lf 118208171548823) (lf 118208171548823)) (lf 11879702701) (lf 121510599237843) (lf 679987)) (node (lf 2214846487) (lf 106115288719513) (lf 53332555702301) (lf 9445881521099197104318))) (node (node (node (lf 13490004101) (lf 3293515) (lf 13490004101) (lf 13490004101)) (lf 15369281699) (lf 55531042054213) (lf 15772459235)) (node (node (lf 46732801122323) (lf 139649520484396) (lf 46732801122323) (lf 46732801122323)) (lf 1053944578930204834) (lf 5436448837) (lf 16040960235)) (node (node (lf 119307280507029) (lf 139653278580836) (lf 119307280507029) (lf 119307280507029)) (lf 3959840803) (lf 51682885648406) (lf 16577781975)) (node (lf 14966579351) (lf 855786745484361882) (lf 123709890928797) (lf 3260675))) (node (node (node (lf 112711552835717) (lf 3244397) (lf 112711552835717) (lf 112711552835717)) (lf 56628540137507) (lf 125907840311429) (lf 130307766132963)) (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (lf 130303739125901) (lf 8707854109071898083468) (lf 68726792233005)) (node (lf 10404369013426501148690) (lf 3557064724) (lf 123709622493385) (lf 16980599003)) (node (lf 87045020344130017658339344) (lf 34638576148511) (lf 69825498701911) (lf 3326223)))) (node (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (lf 1335331) (lf 140200551866543) (lf 1843297)) (node (node (lf 5436219409) (lf 1245208) (lf 5436219409) (lf 5436219409)) (lf 15637815463) (lf 57729259970569) (lf 495452590436827174)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 16040468655) (lf 14295916691) (lf 1648386740300103726)) (node (lf 121506840682651) (lf 135802505322647) (lf 9224371956933029675162) (lf 140754468831452))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 141300197695665) (lf 9445746397716005191840)) (node (node (lf 10134659219) (lf 98967589650476) (lf 10134659219) (lf 10134659219)) (lf 58826892337187) (lf 7969930299079227113608) (lf 15638257893)) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (lf 11879686289) (lf 121510599237829) (lf 2023635)) (node (lf 6375596059) (lf 12416622745) (lf 68725718556701) (lf 141304359002305))) (node (node (node (lf 13490135177) (lf 3342673) (lf 13490135177) (lf 13490135177)) (lf 11611185285) (lf 55531042021381) (lf 15772442787)) (node (node (lf 46730922074117) (lf 109963242962996) (lf 46730922074117) (lf 46730922074117)) (lf 59926672416811) (lf 6241755205) (lf 16040943843)) (node (node (lf 119307280507017) (lf 2080894) (lf 119307280507017) (lf 119307280507017)) (lf 12148170899) (lf 122609976631447) (lf 2056315)) (node (lf 35736342749213) (lf 1126002723126591642) (lf 139103053717709) (lf 3350935))) (node (node (node (lf 918828892453732493) (lf 3309935) (lf 918828892453732493) (lf 918828892453732493)) (lf 1324114369164197927) (lf 1026932878649892996) (lf 130307766132933)) (node (node (lf 117108525703317) (lf 138550679928886) (lf 117108525703317) (lf 117108525703317)) (lf 1062946280693907596) (lf 53331750363153) (lf 130307900350637)) (node (lf 102814874558611) (lf 828761849185206420) (lf 1008925627905638600) (lf 17114816699)) (node (lf 123705863954589) (lf 69823216672815) (lf 69825364418591) (lf 3326229)))) (node (node (node (node (lf 2483134469) (lf 3309867) (lf 2483134469) (lf 2483134469)) (lf 6644080675) (lf 9371810785588751483038) (lf 53332622934048)) (node (node (lf 10805715081) (lf 100066027552796) (lf 10805715081) (lf 10805715081)) (lf 15637815461) (lf 468414498119122952) (lf 9076870068535266394310)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (lf 12819226791) (lf 1744981) (lf 131407344877742)) (node (lf 121506840682637) (lf 9076653869361651925142) (lf 53332555816989) (lf 69826438225983))) (node (node (node (lf 40133852209157) (lf 3211591) (lf 40133852209157) (lf 40133852209157)) (lf 29140078338053) (lf 1153027620231119024) (lf 6913040483)) (node (node (lf 12013723795) (lf 109962706092076) (lf 12013723795) (lf 12013723795)) (lf 102815948431523) (lf 8560262142083443753096) (lf 1925227)) (node (node (lf 18143619768341) (lf 138552827412566) (lf 18143619768341) (lf 18143619768341)) (lf 1466419) (lf 972894631594852500) (lf 2056371)) (node (lf 10805829787) (lf 67624193450011) (lf 123709890978005) (lf 141304291885248))) (node (node (node (lf 9887797112474236461060) (lf 3277149) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15369281669) (lf 117111747322053) (lf 59930430971941)) (node (node (lf 46732801187861) (lf 125356405981236) (lf 46732801187861) (lf 46732801187861)) (lf 216197523944275980) (lf 14832771277) (lf 9224444023324234498218)) (node (lf 6789122479188201341064) (lf 12550824099) (lf 9076770979996205891734) (lf 8389615675)) (node (lf 53328528777241) (lf 35738356244527) (lf 9298167940976811344076) (lf 3326217))) (node (node (node (lf 148437157003280) (lf 3219847) (lf 148437157003280) (lf 148437157003280)) (lf 12282355879) (lf 179226167279687) (lf 1044961022799544484)) (node (node (lf 99516339626117) (lf 116560715481146) (lf 99516339626117) (lf 99516339626117)) (lf 3288719403) (lf 123159329734856) (lf 130307497500845)) (node (lf 120409073901723) (lf 34638307680279) (lf 6376104027) (lf 68727732019293)) (node (lf 88521223381137) (lf 106115691405495) (lf 123710025195735) (lf 3326231))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 286725) (lf 286725)) (lf 123708011454621) (lf 106115691372703) (lf 140202833862815)) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (lf 1035927981531652258) (lf 15436677319) (lf 61029808365639)) (node (node (lf 7822122132367603810436) (lf 1523770) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449468971) (lf 6107603027) (lf 1135037413930401964)) (node (lf 1286173) (lf 34088551759894) (lf 14832853203) (lf 8389492828))) (node (node (node (lf 10000343173) (lf 3260721) (lf 10000343173) (lf 10000343173)) (lf 12013838499) (lf 4362584096) (lf 123710025179297)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1044936280432230564) (lf 119310502125705) (lf 9076870067985174806694)) (node (node (lf 100615582834835) (lf 117661971955796) (lf 100615582834835) (lf 100615582834835)) (lf 35737416622125) (lf 50583239802900) (lf 1007667)) (node (lf 990878240020267148) (lf 12416639157) (lf 68725987057749) (lf 9445881521099734106334))) (node (node (node (lf 9731907717) (lf 3195211) (lf 9731907717) (lf 9731907717)) (lf 10773348923200854310916) (lf 1613893) (lf 7181459491)) (node (node (lf 29138736029715) (lf 126455380754476) (lf 29138736029715) (lf 29138736029715)) (lf 837765199746654370) (lf 1925339) (lf 7449960547)) (node (node (lf 17593863929864) (lf 126459138850916) (lf 17593863929864) (lf 17593863929864)) (lf 3959873587) (lf 47834326425623) (lf 17114783975)) (node (lf 12819095707) (lf 105015911276699) (lf 139103053766813) (lf 3195139))) (node (node (node (lf 112710479126669) (lf 3342687) (lf 112710479126669) (lf 112710479126669)) (lf 8412526040113556504708) (lf 125907571875973) (lf 468429893160960036)) (node (node (lf 99516071190675) (lf 102266795671606) (lf 99516071190675) (lf 99516071190675)) (lf 130304007577771) (lf 15906611405) (lf 68726792429645)) (node (lf 7969822190145161560200) (lf 3557179412) (lf 119311441764505) (lf 8255135803)) (node (lf 53328528744465) (lf 69823350956087) (lf 1826911) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 105015911309487) (lf 1008928926708973726)) (node (node (lf 5435957257) (lf 117657945423896) (lf 5435957257) (lf 5435957257)) (lf 15637733541) (lf 40136939708425) (lf 495453140528414758)) (node (node (lf 30238247673875) (lf 116561118134336) (lf 30238247673875) (lf 30238247673875)) (lf 11879702699) (lf 12470404365078758055954) (lf 69826438324271)) (node (lf 414348759850500108) (lf 100617327796375) (lf 14967070875) (lf 140754468946156))) (node (node (node (lf 11074117765) (lf 3244351) (lf 11074117765) (lf 11074117765)) (lf 15235080355) (lf 141300197744825) (lf 141302345474209)) (node (node (lf 5570207763) (lf 1277980) (lf 5570207763) (lf 5570207763)) (lf 1044936280432214152) (lf 128107668971721) (lf 7047274569)) (node (node (lf 118209782161559) (lf 1736788) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783085) (lf 119311307530437) (lf 67076786634802)) (node (lf 4228128799) (lf 12416639129) (lf 68725987057693) (lf 9445881518900173848766))) (node (node (node (lf 10268844169) (lf 3342667) (lf 10268844169) (lf 10268844169)) (lf 99517413499043) (lf 46734143692805) (lf 15369789603)) (node (node (lf 29139004497941) (lf 100067638165556) (lf 29139004497941) (lf 29139004497941)) (lf 1053944579064422562) (lf 6241787981) (lf 15906726115)) (node (node (lf 88520954929289) (lf 1884262) (lf 88520954929289) (lf 88520954929289)) (lf 12282405043) (lf 47834259308566) (lf 16577781943)) (node (lf 14966841503) (lf 1126004372998078634) (lf 139103322218701) (lf 3285391))) (node (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (lf 56628540203047) (lf 125908377182341) (lf 128108474425541)) (node (node (lf 117110136283283) (lf 123157516910646) (lf 117110136283283) (lf 117110136283283)) (lf 130303739076749) (lf 1712209) (lf 13429720636300764741676)) (node (lf 87421711769747) (lf 99517816152213) (lf 123709622493337) (lf 16980598971)) (node (lf 87046200935750735069642768) (lf 69823216705591) (lf 53332690001951) (lf 3178773)))) (node (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (lf 2617548835) (lf 140200551866527) (lf 53332690051105)) (node (node (lf 9731940489) (lf 138548666662936) (lf 9731940489) (lf 9731940489)) (lf 12416508041) (lf 57729796874249) (lf 131407277777123)) (node (node (lf 47832447000599) (lf 1572928) (lf 47832447000599) (lf 47832447000599)) (lf 11745452199) (lf 14698602707) (lf 140203773485287)) (node (lf 121506572230805) (lf 135801968320663) (lf 1810525) (lf 2089087))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (lf 29140078338083) (lf 141300197695649) (lf 9445746397716005126304)) (node (node (lf 10403094675) (lf 100067101294636) (lf 10403094675) (lf 10403094675)) (lf 10994736874783114616866) (lf 8560226109437932765320) (lf 15638257865)) (node (node (lf 963857191877664914) (lf 125358687682646) (lf 963857191877664914) (lf 963857191877664914)) (lf 106114751766673) (lf 121510330671253) (lf 2023603)) (node (lf 4228112407) (lf 12953526425) (lf 68725718491165) (lf 141304358772929))) (node (node (node (lf 900803498022609028) (lf 3277139) (lf 900803498022609028) (lf 900803498022609028)) (lf 15369347237) (lf 11953868503918762827780) (lf 1053968771944571042)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 59926403964965) (lf 7315497029) (lf 16846282987)) (node (lf 119309428007061) (lf 12550856883) (lf 9076798002144061571270) (lf 8523849851)) (node (lf 35736342749209) (lf 9224227823600260169882) (lf 121510330736797) (lf 3178761))) (node (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745419427) (lf 1026937276964839556) (lf 130307497435301)) (node (node (lf 99516071190661) (lf 139650191573046) (lf 99516071190661) (lf 99516071190661)) (lf 1062944631225090188) (lf 1513254010118275088) (lf 139104127639725)) (node (lf 120407060603027) (lf 99517749035156) (lf 1008925627905540248) (lf 16846250171)) (node (lf 106113677910169) (lf 69823216672799) (lf 12913153249393756520478) (lf 3211543)))) (node (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 9371810785588483047582) (lf 53332622835744)) (node (node (lf 11879456905) (lf 102265050841116) (lf 11879456905) (lf 11879456905)) (lf 15637880997) (lf 468418346611163144) (lf 9076870068535266394278)) (node (node (lf 10256632915856673923090) (lf 125357748158536) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040452263) (lf 51132995624981) (lf 139654017663150)) (node (lf 121506572181645) (lf 9076626847213796245654) (lf 68725718605909) (lf 69827176546398))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 40133852274697) (lf 40133852274697)) (lf 55528894341157) (lf 1153027620231119008) (lf 7181475939)) (node (node (lf 14161240211) (lf 116559775957036) (lf 14161240211) (lf 14161240211)) (lf 129205167038635) (lf 745549) (lf 7449976939)) (node (node (lf 18143619751945) (lf 125359358771296) (lf 18143619751945) (lf 18143619751945)) (lf 3691421747) (lf 990909030104334484) (lf 1859795)) (node (lf 10805829783) (lf 549473243359494186) (lf 139103322218715) (lf 141304291655872))) (node (node (node (lf 9887797121270329483268) (lf 3162463) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 99517413499013) (lf 125907840344261) (lf 57731139018789)) (node (node (lf 46732801122309) (lf 126455917625396) (lf 46732801122309) (lf 46732801122309)) (lf 486415151055323172) (lf 15906513101) (lf 1941613)) (node (lf 7969714099905612644488) (lf 12550824083) (lf 9076798002144061472918) (lf 8523833451)) (node (lf 35736342732817) (lf 35738356244511) (lf 8265136760400524181660) (lf 3178765))) (node (node (node (lf 1302673) (lf 85772107743256) (lf 1302673) (lf 1302673)) (lf 15503581351) (lf 179227241021511) (lf 1062975421309026468)) (node (node (lf 117108525670533) (lf 117660227125306) (lf 117108525670533) (lf 117108525670533)) (lf 3288719399) (lf 114912656949392) (lf 139104127393965)) (node (lf 120409073868947) (lf 34638307581975) (lf 6241869907) (lf 68727664902236)) (node (lf 106113677893785) (lf 106115691405487) (lf 140202833862875) (lf 3195163))))) (node (node (node (node (node (lf 141839281831940) (lf 3277089) (lf 141839281831940) (lf 141839281831940)) (lf 106113677861009) (lf 140200686117047) (lf 140202699612375)) (node (node (lf 3288473613) (lf 105563317338136) (lf 3288473613) (lf 3288473613)) (lf 11879637157) (lf 15436792007) (lf 61029808365607)) (node (node (lf 7822230218758660702340) (lf 138550948364346) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228243495) (lf 5704933395) (lf 1135037413527748780)) (node (lf 51129505521685) (lf 135802505339063) (lf 16846135515) (lf 141304224768237))) (node (node (node (lf 11074084997) (lf 3309873) (lf 11074084997) (lf 11074084997)) (lf 15235063971) (lf 35738289045536) (lf 141302345474265)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 1044931881714614408) (lf 128107132035269) (lf 1908841)) (node (node (lf 118207768879251) (lf 123159530176596) (lf 118207768879251) (lf 118207768879251)) (lf 35737416605713) (lf 46734747664404) (lf 811091)) (node (lf 990879889489035404) (lf 101717107974297) (lf 53332555767837) (lf 9445881521099734106302))) (node (node (node (lf 10268778629) (lf 3244363) (lf 10268778629) (lf 10268778629)) (lf 11611185315) (lf 46734412161093) (lf 13060772241828668530722)) (node (node (lf 46730922074131) (lf 1409068) (lf 46730922074131) (lf 46730922074131)) (lf 1053937981860438178) (lf 15705260236) (lf 7449960491)) (node (node (lf 88520954929301) (lf 1867876) (lf 88520954929301) (lf 88520954929301)) (lf 3691405347) (lf 52232641372183) (lf 17114783959)) (node (lf 14966579355) (lf 105015911211163) (lf 123709890928845) (lf 3227907))) (node (node (node (lf 95118293049477) (lf 3309923) (lf 95118293049477) (lf 95118293049477)) (lf 1368103) (lf 125908377247941) (lf 486444291670442020)) (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (lf 95119232770189) (lf 14832738445) (lf 68726792429613)) (node (lf 1269787) (lf 29140413874196) (lf 123709622509721) (lf 17114833147)) (node (lf 53330676293657) (lf 69823350956079) (lf 53332690034775) (lf 3260687)))) (node (node (node (node (lf 10872832132) (lf 3211559) (lf 10872832132) (lf 10872832132)) (lf 8265006124671624773776) (lf 105015911309471) (lf 1144037465621479582)) (node (node (lf 3288604689) (lf 123155503644696) (lf 3288604689) (lf 3288604689)) (lf 12416589991) (lf 44535120453641) (lf 468430992672604198)) (node (node (lf 47830433718291) (lf 117660629778496) (lf 47830433718291) (lf 47830433718291)) (lf 11879702695) (lf 14430150867) (lf 69826438291503)) (node (lf 88521223397525) (lf 105015642742935) (lf 14698569883) (lf 140754468946140))) (node (node (node (lf 13221601413) (lf 3277119) (lf 13221601413) (lf 13221601413)) (lf 15235113123) (lf 141300197744817) (lf 141302345441489)) (node (node (lf 1812127763) (lf 138548935098396) (lf 1812127763) (lf 1812127763)) (lf 1400875) (lf 128107668906121) (lf 7047258185)) (node (node (lf 100615985488019) (lf 138552693194836) (lf 100615985488019) (lf 100615985488019)) (lf 12953460911) (lf 121510330785941) (lf 2056439)) (node (lf 6375612447) (lf 12953526453) (lf 68725718556749) (lf 9408965512754617893054))) (node (node (node (lf 110511187435657) (lf 3178833) (lf 110511187435657) (lf 110511187435657)) (lf 125906229436579) (lf 55530236715013) (lf 15772475619)) (node (node (lf 46731190542357) (lf 102266661453876) (lf 46731190542357) (lf 46731190542357)) (lf 1417261) (lf 7315529805) (lf 16846266603)) (node (node (lf 101715631349911) (lf 138553901154406) (lf 101715631349911) (lf 101715631349911)) (lf 12550840499) (lf 51682885550102) (lf 16577650871)) (node (lf 1318945) (lf 1126004372998078618) (lf 123709890863261) (lf 3293443))) (node (node (node (lf 918820095555379332) (lf 3244399) (lf 918820095555379332) (lf 918820095555379332)) (lf 1324087980348203042) (lf 1026937276964864197) (lf 130307497681093)) (node (node (lf 86321931657349) (lf 125356540198966) (lf 86321931657349) (lf 86321931657349)) (lf 792728653582860428) (lf 53331750395977) (lf 13429788191944845393964)) (node (lf 102815008792731) (lf 101167217918116) (lf 119311307448473) (lf 17114816747)) (node (lf 88521357631641) (lf 69823216705583) (lf 69825498701855) (lf 3195157)))) (node (node (node (node (lf 2483101701) (lf 3244331) (lf 2483101701) (lf 2483101701)) (lf 2885984291) (lf 140200551833775) (lf 53332689952801)) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (lf 12416589989) (lf 468418346611163204) (lf 131407143526567)) (node (node (lf 30238650327059) (lf 138551351017536) (lf 30238650327059) (lf 30238650327059)) (lf 12819226795) (lf 14430134419) (lf 140203773452463)) (node (lf 121506572230797) (lf 7010591510958326464662) (lf 53332555817045) (lf 69827243663455))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357404707) (lf 141300197630113) (lf 9445746396616225063072)) (node (node (lf 14161191059) (lf 102266124582956) (lf 14161191059) (lf 14161191059)) (lf 10994736881380318609451) (lf 8560262138234951729288) (lf 15638241481)) (node (node (lf 963870386419851410) (lf 126458199326806) (lf 963870386419851410) (lf 963870386419851410)) (lf 12953460881) (lf 990910679573217476) (lf 2056419)) (node (lf 6375596055) (lf 864792845495992472) (lf 105180088500219139439820828) (lf 141304224555201))) (node (node (node (lf 1155085) (lf 3178845) (lf 1155085) (lf 1155085)) (lf 12148056197) (lf 11953940561512800755716) (lf 1876069)) (node (node (lf 29139004465157) (lf 117659824472116) (lf 29139004465157) (lf 29139004465157)) (lf 26941055082509) (lf 7315628109) (lf 16040943787)) (node (lf 119307817394313) (lf 12282388643) (lf 8191327264458147414166) (lf 8389615723)) (node (lf 53330676293663) (lf 1564735) (lf 139103053717661) (lf 3211529))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (lf 12282290339) (lf 1630279) (lf 1062977070778040516)) (node (node (lf 117108257235077) (lf 105565599039546) (lf 117108257235077) (lf 117108257235077)) (lf 1062946280693858444) (lf 1513262256791060496) (lf 139104127590605)) (node (lf 120409073885339) (lf 101167217803412) (lf 1008925627771322520) (lf 16846119099)) (node (lf 123705863954585) (lf 96111964126363120197550110) (lf 12913288357932669026334) (lf 3227927)))) (node (node (node (node (lf 4630683653) (lf 3178801) (lf 4630683653) (lf 4630683653)) (lf 3615787041520735256611) (lf 1581121) (lf 53332488618016)) (node (node (lf 14026940553) (lf 105563585773596) (lf 14026940553) (lf 14026940553)) (lf 12416589961) (lf 468418346611146760) (lf 8781695141208057757862)) (node (node (lf 10256777031044749778962) (lf 126457259802696) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040583343) (lf 46734814781461) (lf 139654017630382)) (node (lf 720662262378037388) (lf 9076653869361651826838) (lf 51133398294557) (lf 69827176546366))) (node (node (node (lf 1188963496839159812) (lf 3260743) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 55528357404677) (lf 1153027620231053472) (lf 6778806307)) (node (node (lf 7748434236364146507923) (lf 117659287601196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816082649251) (lf 181426532859980) (lf 7315742819)) (node (node (lf 144128933447761928) (lf 1835104) (lf 144128933447761928) (lf 144128933447761928)) (lf 3959857203) (lf 990910679573102740) (lf 1859763)) (node (lf 12819112095) (lf 549473243359494170) (lf 123709890977949) (lf 141304157438144))) (node (node (node (lf 86321394720901) (lf 3211615) (lf 86321394720901) (lf 86321394720901)) (lf 125906229502117) (lf 112713432342661) (lf 59930162274341)) (node (node (lf 83417800140907063963435012) (lf 1474612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 486415151055323148) (lf 14832738501) (lf 68726792478821)) (node (lf 7969822190145161576596) (lf 6863008549520194945170) (lf 9076798001593970114710) (lf 8523833435)) (node (lf 53328528777233) (lf 69823350956091) (lf 9298167940976811344028) (lf 3326221))) (node (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (lf 15503646887) (lf 179227241136199) (lf 1062977070777794724)) (node (node (lf 117110136348821) (lf 123157785346106) (lf 117110136348821) (lf 117110136348821)) (lf 4228259887) (lf 123159329734800) (lf 1135037413930598604)) (node (lf 981871590655615122) (lf 34088551858214) (lf 6241869851) (lf 8389607532)) (node (lf 123705863938201) (lf 106115691405471) (lf 123710025195679) (lf 3244315))))) (node (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 140200686117039) (lf 140202699612319)) (node (node (lf 2214731785) (lf 109961363914776) (lf 2214731785) (lf 2214731785)) (lf 12416508069) (lf 1646665) (lf 61029808136231)) (node (node (lf 7822230220957683957892) (lf 139650460008506) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468967) (lf 6107619411) (lf 1957999)) (node (lf 144131132739452940) (lf 105015642841255) (lf 14832853147) (lf 141304224653533))) (node (node (node (lf 13221568645) (lf 3326257) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 4362469408) (lf 141302345474257)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 1044936279761125512) (lf 128107668906181) (lf 7047274597)) (node (node (lf 100615985504407) (lf 125358553464916) (lf 100615985504407) (lf 100615985504407)) (lf 1369121227842879504) (lf 50583239688212) (lf 811059)) (node (lf 2214846491) (lf 12953526455) (lf 68725987057741) (lf 9445881521099733975230))) (node (node (node (lf 110511187370117) (lf 3260747) (lf 110511187370117) (lf 110511187370117)) (lf 12148056227) (lf 55530505183301) (lf 15504023779)) (node (node (lf 29139004465171) (lf 138550008840236) (lf 29139004465171) (lf 29139004465171)) (lf 1053944579064430763) (lf 1679437) (lf 7181459499)) (node (node (lf 84122774184073) (lf 138553766936676) (lf 84122774184073) (lf 84122774184073)) (lf 3691405331) (lf 51682885648454) (lf 17114783927)) (node (lf 12819095703) (lf 102816351084699) (lf 139103322218709) (lf 3252619))) (node (node (node (lf 112710479093893) (lf 3178861) (lf 112710479093893) (lf 112710479093893)) (lf 30239724199971) (lf 117111747289221) (lf 486445941139210276)) (node (node (lf 99516339626131) (lf 116560447045686) (lf 99516339626131) (lf 99516339626131)) (lf 130303739125925) (lf 15906480269) (lf 59930162339885)) (node (lf 10404368998033204142098) (lf 29140413874196) (lf 119311441666201) (lf 16980599019)) (node (lf 53330676293649) (lf 69823350956063) (lf 69825498701915) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (lf 8265006124671624741008) (lf 140200551866551) (lf 1144036915530088606)) (node (node (lf 5436088337) (lf 125354526933016) (lf 5436088337) (lf 5436088337)) (lf 11879637129) (lf 44535120437257) (lf 495453140528185382)) (node (node (lf 30238650343447) (lf 125357211287616) (lf 30238650343447) (lf 30238650343447)) (lf 12819243183) (lf 14698586323) (lf 1648378493627318318)) (node (lf 88521223397517) (lf 135802505322663) (lf 16846119067) (lf 139105000063196))) (node (node (node (lf 11074183301) (lf 3309887) (lf 11074183301) (lf 11074183301)) (lf 8338730055520019054755) (lf 141300197744801) (lf 8302034753247350751392)) (node (node (lf 3422740499) (lf 139648446742556) (lf 3422740499) (lf 3422740499)) (lf 32438613270563) (lf 8560262142083443769540) (lf 128108608659657)) (node (node (lf 118209782145171) (lf 139652204838996) (lf 118209782145171) (lf 118209782145171)) (lf 12953460909) (lf 117112149942421) (lf 2023651)) (node (lf 2080595991) (lf 106115288703129) (lf 51132995575837) (lf 141304359002337))) (node (node (node (lf 13490069641) (lf 3244369) (lf 13490069641) (lf 13490069641)) (lf 12148121765) (lf 55531042086981) (lf 15504007331)) (node (node (lf 29138736029701) (lf 105565196386356) (lf 29138736029701) (lf 29138736029701)) (lf 26941055131685) (lf 5436448781) (lf 15906726059)) (node (node (lf 119307817394327) (lf 2064508) (lf 119307817394327) (lf 119307817394327)) (lf 12148170915) (lf 122610110882003) (lf 1144050110474928310)) (node (lf 18144022470681) (lf 1126004372998013082) (lf 139103322218653) (lf 3326211))) (node (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (lf 1324114368627269666) (lf 954875284611965060) (lf 125909316706469)) (node (node (lf 99516339658901) (lf 1490998) (lf 99516339658901) (lf 99516339658901)) (lf 1062946280693907620) (lf 53331750395921) (lf 139104127639781)) (node (lf 120407194837147) (lf 101167217918100) (lf 123709622395033) (lf 17114816731)) (node (lf 106113677910173) (lf 69823216705567) (lf 69825364451415) (lf 3227925)))) (node (node (node (node (lf 4630585349) (lf 3260715) (lf 4630585349) (lf 4630585349)) (lf 3422855203) (lf 140200551833759) (lf 53332622934096)) (node (node (lf 11879456909) (lf 98966515908636) (lf 11879456909) (lf 11879456909)) (lf 11879620745) (lf 360328107062231048) (lf 131407143297191)) (node (node (lf 47832446984211) (lf 116561655005256) (lf 47832446984211) (lf 47832446984211)) (lf 16040452267) (lf 981902380739747986) (lf 139654017663206)) (node (lf 121506840682645) (lf 9076653869361651925158) (lf 68725987057755) (lf 69827243663423))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (lf 55528894275619) (lf 869299194036617376) (lf 1859683)) (node (node (lf 10403111059) (lf 105564659515436) (lf 10403111059) (lf 10403111059)) (lf 102816082665643) (lf 8560262142083443769480) (lf 128108541542600)) (node (node (lf 1253401) (lf 1753174) (lf 1253401) (lf 1253401)) (lf 864788446912544912) (lf 990910679573217428) (lf 2056403)) (node (lf 6375858207) (lf 1531963) (lf 105181121531399715726917660) (lf 141304291885280))) (node (node (node (lf 42334217805837) (lf 3244381) (lf 42334217805837) (lf 42334217805837)) (lf 15369412773) (lf 11953940565911115702276) (lf 59930162520101)) (node (node (lf 46731190509573) (lf 123157382692916) (lf 46731190509573) (lf 46731190509573)) (lf 59926672416805) (lf 14027432133) (lf 15772442795)) (node (lf 119309428072601) (lf 12282388627) (lf 9076798002144061571222) (lf 8389615707)) (node (lf 35736342732825) (lf 35738356244535) (lf 139103053652125) (lf 3227913))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (lf 15503515811) (lf 56630687899719) (lf 1062977070778040484)) (node (node (lf 117110136316053) (lf 109963645616186) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 123709085524113) (lf 139104127590573)) (node (lf 102815008776339) (lf 1499191) (lf 1794139) (lf 2072701)) (node (lf 123708011454623) (lf 96114251522628260181950494) (lf 12913288357382577635358) (lf 3277079)))) (node (node (node (node (lf 4630814725) (lf 3211569) (lf 4630814725) (lf 4630814725)) (lf 11208532131) (lf 35738356162593) (lf 141302345490653)) (node (node (lf 11879587985) (lf 109961632350236) (lf 11879587985) (lf 11879587985)) (lf 15637815433) (lf 119310502125765) (lf 9076843046387410583718)) (node (node (lf 10256777044239291965458) (lf 1638472) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8781505959783715651750) (lf 51132995510293) (lf 1007715)) (node (lf 990879889489084564) (lf 9076653868811560468630) (lf 68725718605853) (lf 69827176415294))) (node (node (node (lf 1188989885118226436) (lf 3342663) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 55528894275589) (lf 9445602264933327044768) (lf 7181492323)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (lf 129205167055019) (lf 1794253) (lf 8255283307)) (node (node (lf 17593863946260) (lf 138553498501216) (lf 17593863946260) (lf 17593863946260)) (lf 3557187619) (lf 1761367) (lf 1728691)) (node (lf 14966595743) (lf 549471593488007194) (lf 139103053766869) (lf 3162371))) (node (node (node (lf 95117487743109) (lf 3277151) (lf 95117487743109) (lf 95117487743109)) (lf 125905692565637) (lf 125908377215173) (lf 486445941139456068)) (node (node (lf 83418980732527781374738436) (lf 138550545711156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 486413501586505740) (lf 15906480325) (lf 59930565189677)) (node (lf 7969822186296669536392) (lf 1482805) (lf 123709622509781) (lf 8523833403)) (node (lf 53330676293661) (lf 35738356211759) (lf 9298154428528259072156) (lf 3162383))) (node (node (node (lf 1433759) (lf 98966247473176) (lf 1433759) (lf 1433759)) (lf 127005875298467) (lf 127008023060679) (lf 1892455)) (node (node (lf 117110136283269) (lf 125356808634426) (lf 117110136283269) (lf 117110136283269)) (lf 7449485359) (lf 1728595) (lf 1135037413930598572)) (node (lf 981886983952629915) (lf 34088551858198) (lf 6376087579) (lf 8389607516)) (node (lf 106113677893777) (lf 140200686117051) (lf 140202833862871) (lf 3277083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3cc4a9c2470019 0x1a9c4a5495581c6 0x117c29a4957928a 0x16642f2861892b3) (w 0x1524394837e92b7 0x4642f583e112bb 0x25862eb84c492bf 0x88400649638b86)) (q (w 0x91c12a800c92cb 0x25a6101843c92cf 0x25ae10081f10101 0xdb24b6c3c505e1) (w 0x21dc40e496f849e 0x25c603c83270fbe 0x1d643be4973811a 0x143e887ce92eb))) (q (q (w 0x25e6190842092ef 0x21124bdc6db0ef9 0x1425e87c510ea 0x25fe2dd878c92fb) (w 0x13124c0c0bf06e5 0xd924c1c5bb0b96 0x174426249858676 0xcec1b149878b7e)) (q (w 0x262e19082a49313 0x1f124c6c33d06c1 0x263e00287c78f8e 0x1e43e188790fc1) (w 0x77c2114991800a 0xbd24cac3d51327 0x95c1b8499780c2 0x266e0f284229333)))) (q (q (q (w 0xbd417882210595 0x267e19e8362933b 0xeec3be82d10841 0x1e0636d87809343) (w 0x268e0fb820b0101 0xd824d2c2270505 0x16ac30c49a78476 0x1e43e887e89353)) (q (w 0x1dea4d5c83f0fd3 0x164c3c149ad8b26 0x26c607e8372935f 0xfc3ef88770fa5) (w 0x16c429149b380f2 0x1caa4dbc501136b 0x81c04049b989fe 0x26f61a6836c9377))) (q (q (w 0x14da4dfc5b10efd 0x154a4e0c0e50a22 0x16f426249c38a1a 0x17543c749c58b9a) (w 0x27261ab800c938f 0x98612682610019 0x324e5c1d7084d 0x273e1a889cd869e)) (q (w 0x274632386b10d35 0x18624e9c76b0e81 0x275e2d289d583be 0x27661a880eb06dd) (w 0x1e2a4edc50d0ab1 0x17543c649dd8eca 0x27862e4853693bf 0x14ae39d852b0cf1))))) (q (q (q (q (w 0xe5c1cd81c70265 0x1f8443c884293c7 0x1e7a4f2c079097a 0x7140be49e787d6) (w 0x2046437881093d3 0x205e3ff886f102d 0x324f5c5110179 0x1cec29a49ed81ca)) (q (w 0x198a4f7c45f0cea 0x233a4f8c6390d4e 0x149a4f9c3b10766 0x3940af49f58b4a) (w 0x1bdc3c549f78ada 0x2314197891293f3 0x27f6071836e93f7 0x21e43fd49ff86a2))) (q (q (w 0x155a500c7f30ff7 0x14042924a038e8a 0x192c4f68538940b 0x143c29b4a078e76) (w 0x282e1a7836c9413 0xf32506c3b106d9 0x91c1b64a0f87fe 0x284e19680809423)) (q (w 0x285619682790551 0x20250bc4010729 0x286e1878a19837a 0x287613a83550729) (w 0x1ccc1ce4a1f801a 0x285e50b84011443 0xff40404a2384f2 0x289e1a5836c944b)))) (q (q (q (w 0x1e92514c33b06f9 0xf32515c4050e8e 0x27ec1554a2d8ed6 0x9d41aa839a945f) (w 0x28ce22f86789463 0xe6451ac72d0799 0x1a5e34b87ac946f 0x1dfa51cc7210efd)) (q (w 0x1b943be4a3b8eb2 0x1d242ac4a3d8ea6 0x21bc41e4a3f88fe 0x290613e82a6907b) (w 0x290e36d85930f11 0x19d2522c6f70ced 0x9241534a478c8e 0x292e18a80809493))) (q (q (w 0x29361ad83590019 0x293e2b781fd02c1 0x202528c2b905dd 0x9d41cd4a5384f2) (w 0x295e1fc839894ab 0x2966154821f0555 0x296e20384090101 0x1da42624a5d8876)) (q (w 0x39c4b34a5f8ece 0x298e1b7836d14c3 0x14da532c0e706dd 0x102c1ca4a678e76) (w 0x103c1cc4a6984f2 0x29b6194808094d7 0xf341e881bd1495 0x1e7a537c1b91497)))))) (q (q (q (q (q (w 0xfec5124a718bd2 0x12f43e8884a944b 0x103451b47d18ff2 0x14da3fcc35302da) (w 0x28de07885d50a1a 0xa82539c2b907a1 0x5b40404a75848a 0x29e61aa89c894ef)) (q (w 0x29ee2ff87450f4d 0x104c0404a7d8f5e 0x93c4de4a7f8822 0x2a0e3a383989503) (w 0xf2a542c6b31221 0x210c25e4a878816 0x27763d889dc9513 0x1e3a545c74d0731))) (q (q (w 0x117c33a4a8d8e6a 0x2a4615b8a76951f 0xf32543c2b7150d 0x204549c16d081a) (w 0x1c8c3bf4a95950e 0x2a66384879a952f 0xdfa54dc3290541 0xcbc53a4a9d87d6)) (q (w 0x2a7e391879e94eb 0x1492550c75f0775 0x34c551c3630e52 0x12640458494954b) (w 0x2aa62808548954f 0x2aae0e2858b0c19 0x2ab635d86c30cbd 0x2abe04480870849)))) (q (q (q (w 0x1c6c18e83170795 0xcf41b34ab18d92 0x2ad63a9877c9567 0x2ade1e6858b0f59) (w 0x2ae624286b30901 0x264255dc8790f85 0xdf408b826b04d2 0x18e43304abd86fe)) (q (w 0x1f0442084bc957f 0x27c18880808f83 0x2b0e1d9843e9583 0x19d2562c0f50a71) (w 0x92433b4ac78c92 0x2b2e0e684229593 0x154a566c1270101 0xb0a567c5f90a26))) (q (q (w 0x9dc13d83ff04a6 0x1a6c3d286d90cee 0x1d9432387130dde 0x96423586788587) (w 0x117c357867895a3 0x143c29d4ad38c8e 0x1efc43b87ea95ab 0x2023f5c00501be)) (q (w 0x2b660df8ad7813e 0x20b256dc259054d 0xfdc416c7e510de 0xcd45614add80f2) (w 0x161c0be4ac3840a 0x138c36784c495bf 0xd4c1fc83cc95c3 0x2b96069836895c7))))) (q (q (q (q (w 0x1df256ac5bf15a9 0xa8a573c6610e3e 0x4ac1cd4ae98d62 0x26ee0fa89ba95d7) (w 0x19e426f802708dd 0x2b4412c82a70cee 0x191c3588ac895db 0x2bbe15d82f29593)) (q (w 0x19e2578c109027d 0x7040c04af388c6 0x2bde03582f495eb 0x1f2e25e87cb108d) (w 0x9d41cb484790b2 0x2bee0a582a095f3 0x109a57ec4e70349 0x1d944a84aff839a))) (q (q (w 0x4ac1d583989603 0x2c1606c899e9607 0x692583c0d30a49 0x1ac433b4b0980d6) (w 0x2c360fd81a49617 0xe62587c3d5072d 0x11242934b118256 0x2c562248a049627)) (q (w 0x2c5e33187250a49 0x2c6606c85a51625 0x4fa57ac0b715e9 0x4ac2ac4b1b83ca) (w 0x2c7e31c865e963b 0x108a590c5010a41 0x211425e4b2383ae 0x2c96097839a908b)))) (q (q (q (w 0xdca593c4e10cf5 0xeb41b64b2984ba 0x1ce4596c2571657 0x2cc62808522965f) (w 0xe5a599c1df084d 0x9941be4b3584fa 0x2ce61d1836c966f 0x2f259dc6fb15ed)) (q (w 0x21dc3ef4b3d824a 0x2cfe2798079109a 0x27c25a0c1c50301 0x3f41b74b438476) (w 0x2d1e11d898c968b 0xd8a5a4c0f706dd 0x18e43444b4b817e 0x1f863f08078969b))) (q (q (w 0x4fa5a7c33d1695 0x76430e4b518226 0xccc195808096a7 0x2d5e23b868c96ab) (w 0x278a5acc11306fd 0x1dd426249e384ea 0x1ca42914b5b8ee6 0x19ea5afc36516bb)) (q (w 0x149c3bd84430db6 0x2c7e2248b1e96c3 0x2d8e087810b1321 0x148a5b2c33b06c1) (w 0x2d865b08b678e42 0x25f25b4c5a30a45 0xdb25b5c63f0c82 0x3840064b6d8e66))))))) (q (q (q (q (q (q (w 0x288a5b8c0ed16df 0x34c0a14b7395e2 0x1d5c3aa897c96eb 0x2de63b98ae296ef) (w 0xdc25bdc0bf0285 0x108a5bec3950512 0xc6450c4b7f87ae 0x126a50cc39b0732)) (q (w 0x16fc2c84b8189e2 0x14342b085369707 0x2e1e0658362970b 0x14d25c4c5d50a6d) (w 0xcec1c04b8b8e62 0x2e3e36d8782971b 0x12f25c8c34d06e5 0xeb41ba4b939096))) (q (q (w 0x2e5e2d5877e972b 0x14342b94b998eb2 0x2e6e2ea853b0a7a 0x3645cecb5d06c5) (w 0x2e8605e800c973f 0x15642ad85130c19 0x288e1d38a229747 0x1e343c5858315c1)) (q (w 0x193c3a04ae18e6e 0x21d43eb4ba58e86 0x2e9e084854a8faf 0x2ea613e80510551) (w 0x20d25d5c2fb06f9 0x1efc002483590ea 0x7e40d24bad90ee 0x1d4c3cf4baf80c2)))) (q (q (q (w 0x141c2f285469763 0x2ed602782a89767 0x8ba5dbc171033d 0xae41764bb98572) (w 0xaec2624bbb848a 0x2efe12c8676977b 0x155a5e0c6d50589 0xd8a5e1c1090bc6)) (q (w 0x4242ab4bc5952e 0x2f263a9877e978f 0x177256dc04915b5 0xd822eec5e1097e) (w 0x130c2ec45e1952e 0x2f3637289449797 0x17825e7c5010a95 0x1c8429045e18b26))) (q (q (w 0x110c5e9c77f17a3 0x1ba40648b7697ab 0x8e43bf8783178a 0x17862c985e10466) (w 0xd8a5bbc6490ced 0xecc2204bd781b2 0x2f6e06c8b3097b3 0x1ea63d5872d0f51)) (q (w 0x29723d5c04b0145 0xcd42204a5d866a 0x2f7e095816097bb 0x105e20a84170101) (w 0x1b4c1cb827d0e31 0x1d1c3d487a70e72 0x284e19a8a1297c3 0x2f8e20184010101))))) (q (q (q (q (w 0x12be26e84d9095d 0x160e2c185810aa5 0x41a5f2c1c70101 0x8242ee4be7805e) (w 0x9e41cb4be983f6 0xe5c0938a5297d7 0x164c5e44bed8732 0x2fc6092855697df)) (q (w 0x1476392851d0cc5 0x1e0c5e9865d06c1 0x29341e84bf38676 0xbca5fac065032a) (w 0x13125fbc06504a2 0xccc53b4bf98ee6 0xaec4b483cf0656 0x3644c4496987fe))) (q (q (w 0x2ff64e2889a97f7 0x21ea5ffc3ff0879 0x1842ef4c0181a6 0x6722efc0a309ca) (w 0x17a447d4c0380c2 0xf32602c8fd120e 0x2932603c5850b0e 0x301c0ce8c0980ca)) (q (w 0x2a441784c0b8b0e 0x302c2ec84e5033a 0x2fcc47f4c0d8bba 0x138c2ec4bf391c6) (w 0x17746058c0d181f 0x1c843c082f4981b 0x66c5af85230462 0xf220cdc593017e)))) (q (q (q (w 0xadc1e4c3cf0e72 0x30340c881ef0102 0x19f447f43cf8bba 0x110c3bd86db0cba) (w 0x148c29382310e42 0x220c47180d3130a 0x164c51d819b079e 0x1e063bb85190bba)) (q (w 0x2692608c23116bd 0x296453a82ed0d66 0x3b400683b3048a 0x17642c3819d01c2) (w 0x13403080a309b2 0x17745f4807d0666 0x2f624d2c7770a32 0x14645f48a5b0f6e))) (q (q (w 0x269619789a50eee 0x1e23f2c86f0fc9 0xecc21b482d905a 0x14644d28be91827) (w 0x244c19789130eee 0x26724d2c5e1118a 0x176426084e312da 0x1840cd819d0b0e)) (q (w 0x177403e81ff0666 0x240a4cec7770a32 0x26745128c159476 0x13642ec4c178b26) (w 0x66c0ce80a30b0e 0x7fc1998061009e 0x30663bb85190bba 0x1e0460686b517e5)))))) (q (q (q (q (q (w 0x1ddc28c85dd0336 0x305c60c85931476 0xf3c4814781865e 0x164c51d87770a32) (w 0x1e040cb8c19182e 0xcbc3bb85190bba 0x178448989a5118a 0x2696084815c8f03)) (q (w 0x156a5f9ca251205 0xbc2606c74908fe 0x1dec1e486db032a 0x25444e287530576) (w 0x1cc42ad4c178b26 0x28ec44d45558aaa 0x1ecc5ff455b973e 0x13dc02785de97ff))) (q (q (w 0x293412882ec8bbf 0x1dcc1e483cb032a 0x177c51289c50576 0x1ddc60a85bd0406) (w 0x2f120cac5930a32 0xaec4e245df81a6 0x204512816d0792 0x65260cc3330656)) (q (w 0x2e7c4554195865e 0x23142c981951837 0x6562f089130f02 0x1e06030896d0339) (w 0x30763ef88771005 0x28920f4c07903d2 0x9440064c1f933a 0x2eec2718af71843)))) (q (q (q (w 0x302c0ce85d902e2 0x307c1e781ff00c2 0x1ddc28c85dd0336 0x302e489832f1226) (w 0x122630b84890a8d 0x305260ecc1d00f1 0x302e6058c158b26 0xf3e0ff8197079d)) (q (w 0x302e2f08c0b1189 0x252228ec51d0a41 0x148422489c50de2 0x1b6c3bd87210ea6) (w 0x1e045124c1f8b26 0x1dcc5fa82f08f03 0x305a611c9c50576 0x14645f48c1f0f02))) (q (q (w 0x2fa45ff819b0eee 0x1e0619787770a32 0x17be2f885ef13c9 0x164c5cf87811155) (w 0x18944d2837e8f03 0xecc21b844107aa 0x1ddc28c8be90336 0x164c3c0855b0676)) (q (w 0x247c4898c0b065e 0x22120cdc8ef032a 0x156e0cd85930bbe 0x1dcc60f87b312d1) (w 0x189619789c51846 0x1dcc5fa8c1105d9 0x34c60c89c50576 0x18962c98625110e))))) (q (q (q (q (w 0x112447f864916c1 0x34c5af85270462 0x164c51d888317fa 0x177c44347818306) (w 0x306c2c986250f02 0x66c0ca8c0b0ab6 0x1ccc1e541958b26 0x156e02581588337)) (q (w 0x6562f081951189 0x1b24367819b0f49 0xe9c21b419b8ee6 0x14641fc83cf0c4b) (w 0x2f8a1e7c32f0eee 0x34c09f4781933a 0x288c0848a3b1106 0x2fa40ff81ef0102))) (q (q (w 0x1ddc1d38437039a 0xf3c3c085930a32 0x244c19781951226 0x1dcc15d83ca879f) (w 0x58a4b4c3530f03 0xfe460a499d80a2 0x27161018625134b 0x27125b0c12b0aa9)) (q (w 0x6541e78913065e 0x2716007898e879f 0x22725fac5931475 0x2ff61e78593173e) (w 0x18ae21b862b0871 0x1e9c13c8739072d 0xe9c3154c0b97c2 0x26943bb85190bba)))) (q (q (q (w 0x16142c087a68bbb 0x18ae39c87a68b0b 0x26963a681310731 0xf3c5fe832f0bb9) (w 0x28ec45a43cf832a 0x29e41ca45dd87f2 0x49c0ac8045051e 0xea419a832d0102)) (q (w 0x2fa41d4843a97fb 0x164c2ee85190eee 0x30562ef887c9823 0x10da608c5931822) (w 0x14645f48c178752 0x2fa62c985dd0eee 0x7fc0f78b730101 0x34c1d38437039a))) (q (q (w 0x164c2ee8be910fa 0x3b40938a1e96e7 0xcb45fe808101c2 0x10d42c985dd066a) (w 0x30546088b730862 0x164c5ce44318b26 0x22dc218889501b2 0x6562f08195079e)) (q (w 0xf3e411886f1009 0xf160d083c505d9 0x1c3c421887910d5 0x13dc3174431897a) (w 0x143e387fc8bbb 0x6bc06d85e182ce 0x267c1b08215015a 0xcec1bf83bb077a)))))))) (q (q (q (q (q (q (q (w 0x168c51d47c78eb2 0x208e3b983ca900b 0x210e0d08a9105d9 0xf241e5817517f1) (w 0x21ae03282e9149a 0xefa548c2b90795 0x12f41f486c702ce 0x1d642cd85ad0f8e)) (q (w 0x1ff43e788311096 0x86400287c510ea 0x32406d833b06c2 0x28ec28d872b133e) (w 0x1b1e3ac833b06c6 0x29340b887750799 0xaec032800d098a 0xbbc57b82f50572))) (q (q (w 0x8c26d80a28f8b 0x5c43678105098a 0x6940d082ed02ea 0x1ac43547c79086) (w 0x210e2d88b9e8f9f 0x1baa34bc697073d 0x12f4420887710ce 0x1efc43b88068dd7)) (q (w 0x4123dfc0050486 0x6940d0802f02e2 0xf1603083c51083 0x2f12425c99f11e9) (w 0x1f1a433c0d30b62 0xe623e2c7c50f9e 0x1d4c3bd47c7825e 0x21ae39386608f9f)))) (q (q (q (w 0x29b25b9c64b045d 0x27c50d4a6d8662 0x2fa65dd800c9437 0x2fa25afc5a316bd) (w 0x1845d780e101da 0x18443db4be9944a 0x2ff64cf89028f6f 0x240c19e87590779)) (q (w 0x304605f819f02ca 0xf546088be917f9 0x2fa6489819517d2 0x240a608c5a30ef5) (w 0x2fa460946c78d8e 0xf145124be99226 0x305616582ec878b 0xb9400681710791))) (q (q (w 0x1f144208251048a 0x65428c835f078a 0x30521e2cbe91226 0x414261800904a2) (w 0x6840d280b30302 0x1f0c002410580c2 0x1f1608988fa8f87 0x1b1e1e281830d8d)) (q (w 0x238c420c0d3133d 0x2fa41e286c71102 0x100c0828be28d8f 0x20b41fa41058802) (w 0xf14082862487eb 0x244c0ca851906be 0x1eb2082c6c717d2 0x22aa1e2c7470ee2))))) (q (q (q (q (w 0x1fca082c1051086 0x1e2312c0051576 0x1f963fb86c78fca 0x20b628081130a91) (w 0x2aee3a4847f0d31 0x23da5f4c5ff0c61 0x2f0260ac9010d56 0x103c1e24bc1862e)) (q (w 0x28561d38a14878b 0x29a254ec3431539 0xd4c5434a6986a6 0x2afe3538abe950f) (w 0x2e0a577c6f315dd 0x1dd455b4b838a1e 0x2a561a98a94956f 0x2fb2161c7430585))) (q (q (w 0x1f240024bed8756 0x163e680048f93 0x1e23e6c7e300f1 0x1f9c03c47df8fbe) (w 0x12f642484bc80f3 0x1912285c8530a15 0x21dc42d464590ca 0x1f7e43b87de8fc7)) (q (w 0x1f0a3f3c8790fd9 0x21e454447c390f2 0x20ee43a883a8fdb 0x1fd23f7c8750fdd) (w 0x21d440747f590ea 0x20264378808901f 0x123e4c86f0f91 0x218403c400590c2)))) (q (q (q (w 0x12f643084bc80f3 0x1f723ecc8310fb1 0x20c43f847dd9062 0x200641888008fe3) (w 0x209a40dc8311035 0x1da45c148279062 0xb0e35882c29063 0x201c42286e30485)) (q (w 0x32424cbad131e 0x1cbc350485382f6 0xd6c1e8469d8d3a 0x1a863ba800d10a6) (w 0x14ea42dc33b06fd 0x158c09a48618e7e 0x14e2432c16302b2 0xd641e8486f8e6e))) (q (q (w 0x161c3ba86a110eb 0x16cc3aa88448d43 0x21de3c1877d0b3e 0x2894040816d0791) (w 0x4840bb80bc90f3 0x28d20bbc35b0a22 0xccc43c4a358e66 0x1dc4507432b8656)) (q (w 0x2e0e02180a29513 0x103c60cc7710795 0x214c1e64c1f86a6 0x137c29d4c238eea) (w 0x5e45714c2589c6 0xd044c74c278eea 0x1dd45714c29867e 0x39459e4c2b82ea)))))) (q (q (q (q (q (w 0x30b63248740967b 0x15542ab87490905 0x30c63ba8590985f 0x1312619c5110a69) (w 0xbd261ac2b91046 0x30de23580330dfa 0xfe4609c32f1825 0x30ee02580809873)) (q (w 0x48c0bb815914d2 0xcc41504c3d81ca 0x49c20580810096 0x8bc397839b072e) (w 0xd4c15c824504ea 0x218e3f48862987f 0x6b42bc85f3011a 0x2ec421184210efe))) (q (q (w 0xa4c0ae4c418ea6 0x9941c0810902b6 0x310e39b85368527 0x31160e080b70269) (w 0x311e3a187130d31 0x1e9a4d5c9ab08f9 0x1bec2624c498bc6 0x1e443b387691897)) (q (w 0x1cec2a94c4d8f1a 0x59c500811c989f 0x8c41b64a01815a 0x1440c82b298a3) (w 0x299262ac6c518a7 0x3e40d24a6586a2 0x1e4438870e98af 0x59c40b82b298b3)))) (q (q (q (w 0x316e0698362902f 0x279262ec5050a45 0x1a3262fc5e70bda 0x20ec23d4c618c72) (w 0x13b462f4c638f9a 0x16845c94c6589e2 0x31a64bb8c678b2a 0x1a6434f831b0e35)) (q (w 0x1c6e3af8a708d33 0x31ae06685a50a45 0x31b60f281d71149 0x29c2637c6c90e31) (w 0x1312638c75f07ba 0x1f32639c6f50dde 0x47a63ac3e507ce 0x75c4554c778bda))) (q (q (w 0x31ee1ee8b2298f3 0x31f63b386ef0f1d 0x148a63fc3ef0f3d 0x10da640c5030b2a) (w 0xb3c5504c8387aa 0x32161ee879e859f 0x19ea643c6db0f11 0x17b463f4a8d951a)) (q (w 0x6b43cf4c7f8ebe 0x189408f4c898356 0x32362f4811e9917 0x323e28185790a45) (w 0x1e3a648c85d0be5 0x1ec44674c938dee 0x1ec44a84c9591c2 0x108a64cc913192f))))) (q (q (q (q (w 0x24f264dc1d307b6 0x1f0c4064c9d8f6a 0x148c26885b6993f 0x217c2f98501140a) (w 0x323c3ef86c710aa 0x1f2c42c85b690ab 0x148c268852490b3 0x328e26985269943)) (q (w 0x149a652c6f71289 0x24f2653c4cb0992 0x32ae4a88ca98f5e 0x32b61a583a106dd) (w 0x39c657c0f90019 0x2166650885881cf 0x4fa647cc8f0a46 0xe841b64cb18366))) (q (q (w 0x30a44224cb38696 0xfcc1f887e0996b 0x32e60f28426996f 0x131265dc1090731) (w 0x32fe4a28cbd8dea 0x1e7a660c7670ed2 0x10141cb4cc38bc6 0x33163a3834b0742)) (q (w 0x108a1f4c3e906fd 0x19401a4cc783a6 0x1d8c6508b929993 0x19ea3b1c7210ec2) (w 0x7843e64ccb8c96 0x333e4cb8be2999b 0x2292668c3510019 0x10145414cd381ce)))) (q (q (q (w 0x16d642385b49507 0x1e72423c70b0f39 0x333c21b4cd587d6 0x335e12e836c999f) (w 0xdd41a8834f195d 0x18f44c74cd986da 0x43c1f44cdb908a 0xbfc21843e98686)) (q (w 0x69e0d383bc99bb 0x108a66fc759137d 0x18620d3c3db034e 0x14920dac1a9036a) (w 0x16c45e44ce18a0a 0x33961f5871a99c7 0x1dfa673ccaf1131 0x20045c94ce98b36))) (q (q (w 0xeec1de86c102ce 0x33ae2f4879a9003 0x14e2676c3e30f3d 0x33be22f86790e76) (w 0x33c61a283470f85 0x436088810d1321 0x25f2088c2c1045d 0xe6a679c5070a12)) (q (w 0x2b3267ac34b074a 0x2f8c1cb83990502 0x1c8c3ce4cf78752 0x33ee109868a99f3) (w 0x11e467ec83b1089 0x295e1a98a5699ff 0xdfa081c02f0205 0xb12680c33b07c6))))))) (q (q (q (q (q (q (w 0x5c41e64d03844e 0xd645484d0586b6 0x341e11f83649523 0x1e92681c3131a05) (w 0x108a18dc3190636 0x342e1f08d0983aa 0x3436471875911e1 0x30ba687c2571729)) (q (w 0x1a7a688c1090bc6 0x76409f4d138c8e 0x345e3b389869a2b 0x27b268cc6f3130d) (w 0x7fc5ee4d1b81ea 0x3476203871897bb 0x1a22626cc4d1169 0xcec62d4d1f88ee))) (q (q (w 0x15243908a709a43 0x2d6439485489a47 0x11845624d258226 0x34a62df85369a4f) (w 0x3d429c802702bd 0x34b632687409a57 0xdba697c7250d11 0xdc24d4d3181de)) (q (w 0x34d63ae89e49a67 0xdf269bc44d1851 0x14042a34d39953e 0x34d63ad8d349a77) (w 0x34f63ef87db00b1 0x2e8c39f81cb1349 0x11ba5d1c5550ab2 0x192c33c86770dea)))) (q (q (q (w 0x35065aa84389a7f 0x197a315c62b0731 0x17ac56e4d438886 0x1fd408d4d458bd2) (w 0x3526053811a9a8f 0xb2a6a5c1d91351 0x19417a82ed0d9e 0xbc15342cb84a2)) (q (w 0xf9c4f24d4d8046 0x354636e88449a9f 0x7fc0f78be31a81 0x6ec0df862a9a83) (w 0x354e43583608c57 0x1f0c61480c306c5 0x30a26aac7e10f9a 0x355e1b48361019e))) (q (q (w 0x27926acc5930a6d 0x5622f2c5eb0bca 0x79c21345eb839a 0xf7c0f389e49ab7) (w 0x357621084271a16 0x21126afc1cd086d 0x1dfc3be84d50b2e 0x358e3ab877e9ac3)) (q (w 0x3c40ae4d658b2e 0x3443e14d6783f6 0x3f44f04d69818a 0x165c2d387ec93c3) (w 0x35b623b854c9ad7 0x2da26b7c70913c9 0x336251cc5a31472 0x1ba41934a6194c2))))) (q (q (q (q (w 0x1e0c3aa875713ca 0x35c63ef881d0efe 0x35ce3aa86e10ef9 0x169c5c98d75864e) (w 0x1f7c40e8d710b2e 0x35c61ef83e10fd2 0x16426bbc2331aa9 0x21c30d459182de)) (q (w 0x34743d14d798116 0x2b0268ec5810b0a 0x1d1c21d84390c56 0x7ec5ec462b880a) (w 0x674272806e9583 0x7bc0404bd9833e 0x36458a4d7b83fe 0x35fe11d83269afb))) (q (q (w 0x198a6c0c237131d 0xd8a6c1c3610e4e 0x30a43e18d85818e 0x2a8a6c3c237047e) (w 0x362e06c8d898892 0x9f43a583ab072d 0x363e022800c9b1b 0x364617f82fb0d15)) (q (w 0x1f326c9c3df0f99 0x6dc3e64d95901e 0xbf430e86190122 0x366626984529b2f) (w 0x366e0b181bb02bd 0x36761d5812702c1 0x29026cfc08915b9 0x16945cf4a418756)))) (q (q (q (w 0x2eb441984529b43 0x33de3a58cf69b47 0x1b941b087230ef9 0x16cc6a84da58476) (w 0x2a5c4c7877d0b3e 0x31c06a8723067e 0x358a6a8c36906c2 0x32c5e24d638b3e)) (q (w 0x31c4244da78b56 0x36a65e28237047e 0x4ac3a6856313b5 0x36ae09189f693b7) (w 0x2f8c04081270739 0xe761d98335065a 0x186266dc63b19b5 0x269a6d6c5990bce))) (q (q (w 0x1c9432f4daf8676 0x8ec6a94db18a4a 0x1b743be4db38dca 0x2d9c3bd4db58eaa) (w 0x9361268a0a9b6f 0x8ba505c4e7164d 0x2b5a18cc3150632 0x1c7c3cd4ad78372)) (q (w 0x2c9e23b85e90d12 0xf321caca210729 0x128c2404a21869a 0x964124800c9b73) (w 0x2c961ab8b249b77 0x22225cbc753172d 0xa9a6dec0d90196 0x326dfc2a30136)))))) (q (q (q (q (q (w 0x8c0b04dc186aa 0xaf41174dc382ba 0xd5413f839a9b8b 0x17ec3b787a684ff) (w 0x33c01c81428bf7 0x3c42b6853c8073 0x1a6c25086a29b8f 0x372e0e081329b93)) (q (w 0xeec10a82f91321 0x1e9a6e6c1e7083e 0x20452d843f037e 0x373e2f6879e837f) (w 0x10e26e8ccb70fc2 0xc541624dd387f2 0x14dc075800c9bab 0x376623f84b49baf))) (q (q (w 0x1a726edcd7b086d 0x164c3c64ddd8e0e 0x28863b58a209bbf 0x28426f0c3d50f3d) (w 0x27644b34a11869e 0x379626d84fc9bc7 0x379e02482590555 0x37a61f2870d0f39)) (q (w 0x21e40e08b790589 0x376c19783350102 0xe641cb827904ea 0x372a43cc35307f2) (w 0x8cc4c74b79816e 0x37ae13e839a9b97 0x37b602484630965 0x3ec6f7c73b0a75)))) (q (q (q (w 0xd5457c4df195a2 0x278e1aa89e29be7 0xaa2368c6d10e81 0xe5a6fac2a3004a) (w 0xcda6fbc279082a 0x11c219bc2a31b7e 0x36fe29c853709ba 0x37e62e985c10989)) (q (w 0x2b442358df10c92 0x37ee3a9879a9be3 0x37f61cd81c7072d 0x17a453887210a8d) (w 0x111c226897c9bff 0x38066da8d60888f 0x2d5e354863916ad 0x186a701c1710345))) (q (q (w 0x79c30e4e0589e2 0x4bc2ae4e0789e2 0x11c429d4e098a2a 0x278e00589e29c17) (w 0xa0a630c6a918c1 0xaac33c830d0c8e 0x240118d4d0062 0x10ec1968d7a861b)) (q (w 0x10c1554e0d8872 0x175c3c84e0f866a 0xc4058800c9c23 0xe5a709c5350a6e) (w 0x38561a982790816 0x385e5f189a50101 0xe2e39f838b0ab9 0x344a70cc6ef0f15))))) (q (q (q (q (w 0x19244c34d138d62 0x386e235867b151a 0x3ec70ec0e90019 0x2b1e35a8ac69c3f) (w 0x1ad456d4e2188be 0x17a42f38cfe95b7 0x388e3a68b7899ff 0x38961fc8353072d)) (q (w 0x344a713c6f705e9 0x19f2714c27d0e96 0x1ad42318ded1bca 0x37b639786769bcb) (w 0xb12697cd2f0a95 0x37541e84e2b87f6 0x2c00384c31846 0xb120bdc17b06b6))) (q (q (w 0x308e1fd83d10442 0x37560e585890c19 0x28c274819102f9 0x9417082e7079a) (w 0x9602f80070066 0x37a274c4d709f5 0x8fc33144fb8036 0x1c843be444d889a)) (q (w 0x38be0898d149c5b 0xf42718c45f0a71 0x9541b84e338576 0x11243314e3581e6) (w 0x57271bc6390d52 0x79c3e64e39839a 0x38ee210842707b2 0x67c03281710019)))) (q (q (q (w 0x25941e54e3d834a 0x38fe39687331a0a 0x311a0bbc0e502ed 0x32944624c478c9a) (w 0x390e3798c4a9c83 0x2c92704c74d1c11 0x1ec5374b258e9a 0x391672188c494df)) (q (w 0x44259ec5151679 0x1d3458e411186b2 0x37de3a38df6963b 0x2c7a6f3c6b51bcd) (w 0x1ccc1c546a98d52 0x5ee3ba817a8717 0x2e1a161c7b10585 0x1d5c6744b1f867a))) (q (q (w 0x2b6e56d8aec970f 0x30fa576c3591869 0x241654c358756 0x30fe0048d3e8597) (w 0x384a43cc3a710f1 0x9646f24ce98e76 0x30f61d58c3c9a7f 0x30da68ec4c31a39)) (q (w 0x13043824c37805a 0x168c5e446ff8dfe 0x44632881108e0b 0x30da68ec76f1a39) (w 0x3344da4c3788ce 0x156e1d9855a936b 0x30c26f2c73b0ce9 0x5d40d14c3182ea))))))))) (q (q (q (q (q (q (q (q (w 0x193c1228bb89c27 0x30740f54bb986b2 0x391e2d38782983b 0x2f925f8c51517e1) (w 0x110421d830f0136 0x39262e1878c97cb 0x1740d24e4b8ed2 0x208a727c1ff1c9b)) (q (w 0x9541ba48238d9e 0x394e0ba83cc9ca3 0xadc1764e558eea 0x21d63b988749caf) (w 0x39661fd82bf0795 0x396e3cf83090f35 0xda272ec06505e9 0x11246d84e5f8476))) (q (q (w 0x21d2730c6ad1b63 0x8e46144e638582 0xd84169877c9ccb 0x1a22169c33d077e) (w 0x2c043c64e6799fe 0xfec1e44e698b9e 0x30661ff8c189cd7 0x148a736c0c518b9)) (q (w 0x1ad42374e6f81a6 0x1cec287867b0cee 0x1dd45268a729ce3 0x1da43c74a7382ea) (w 0x3546144e738dee 0x39de1a6836e9ceb 0xdf25e5c4c11795 0x2540374e7987d6)))) (q (q (q (w 0x1e3273dc19f0346 0x14e273ec78b09c6 0x1b6273fc46101f6 0x106c18c831d05d6) (w 0x21d43b981c3152a 0x13145128a7f0ca2 0x29cc1ac806b00c2 0x2d62175c2b90012)) (q (w 0x1dac4ef43198676 0x1b6c11886608ca3 0x3a0e5368bba9d03 0x9dc5dc4e8582da) (w 0x1ac1758aec9773 0x692175c00914e6 0x9141794aed8ba6 0x253a743c2b905d6))) (q (q (w 0x245398e871c86 0x3a2606487c29d0f 0xdf25e1cbc30f3d 0x138c0d04e8b8e4e) (w 0x3a3e05f8db69d1b 0x21d2748c0ef06e9 0xae417584c51d0a 0xf2243ac00914e6)) (q (w 0x29ce15c82eb1d0a 0x3a0c179816d1d19 0x29cc5dd8a1b048a 0xae643a82b905d6) (w 0xbae5ee8a251c19 0x2842179c31d0e39 0x170c2624875875a 0x2eee1a18e7894e7))))) (q (q (q (q (w 0xdf25eec23b157d 0x108273cc33b07c6 0x1b6c55a4e8387ae 0x3a3619289e49d0b) (w 0xe02749c3251ae1 0xe8c5404e95814e 0x3a6627f853a9d2f 0x32b274dc4490ccd)) (q (w 0x2762081ccb30206 0x270a74ec3cd0856 0x11343f54e9f8ac6 0x150e2a1868c9d43) (w 0xf4272ec2511cb9 0x79c3f44ea385ca 0x1f0440e83269d4b 0x313e62786a29d4f))) (q (q (w 0x356a12ec25d1721 0x3aa663a8d5b864a 0x108421180a91b99 0xf743af83bd0036) (w 0xcf463f898d133e 0x3ab604889e49d57 0x264a757c0d31635 0xf5c4c94eb187c6)) (q (w 0x3ad61278b909d67 0x2c4275bc76b0f15 0xe941b74b118e9a 0x48c1cd4eb98696) (w 0xd2c1d283709d77 0x3afe084854c9d7b 0xdd2760c5790efd 0xd345a24ec381e6)))) (q (q (q (w 0x3b162f489d6968b 0x1e3a763c5110019 0x35a442a4ec98ed6 0x39d673a83689d97) (w 0x10da766c5e91551 0x3b461d48ecf83f6 0x388e1cb8e230729 0xf325a4c3af1691)) (q (w 0xb429d4c239846 0x3b5603281a29da7 0x151a76bc2131321 0x202c1204ed988ee) (w 0xcbc0824241800a 0x3b7624586889db7 0x3b7e06180cf12ed 0x20fa770c1fb1825))) (q (q (w 0x4241ca4ee392ee 0xcc2384ee584ca 0x1d341a98b029dcf 0x12ce22184b29607) (w 0x2c1a774c34b1659 0xd4c1cd4eeb8892 0x3bbe1ee84229ddb 0x37e64968df91159)) (q (w 0x3bc630c84cb0c35 0x1e42779c45f0a79 0x39044a74ef58f76 0x3be6231800c9def) (w 0x3bee2de85131861 0x25da77ec56112b1 0x10bc1cc4eff8186 0xc429b4f018866)))))) (q (q (q (q (q (w 0x8dc4244f038a6a 0x2ba66dd8ae89e0b 0x3c1e33284430a79 0x3c2607d84670a79) (w 0x6740d285870301 0x12422e8dd89e17 0x3bf62868efc9bb3 0x29ea6bbc2391aed)) (q (w 0x110c24e4f0d87aa 0x9941ea83949e1f 0x3c4e17e8d549e23 0x1e8a78ac0bf027d) (w 0x173c4504f178b02 0x2c044ef4f19924a 0x18ae3158a2a9e37 0x28ae3b883530e81))) (q (q (w 0x253a78ec4610a79 0xd4c5354f1f8f5e 0x3c262e98f0894d7 0x19f2790c4610019) (w 0x1d0237cc4650df2 0x1ec44ef4f238c96 0x3c9e23284c49e4b 0x1312794c4f30c2d)) (q (w 0xd4c1cf4f2b8b7e 0x1ab448f4f2d881e 0x29e43a04f2f928a 0x3cc6358864715a2) (w 0x127e29b849f0a75 0x29e2799c76d1859 0x6926fac27d1bea 0x1bbc33d4f359af6)))) (q (q (q (w 0x1a8c55c869a9e6f 0x2ae65d78a948d47 0x2ebe13284751bb9 0xa8266ec6bb19b9) (w 0x370c0af8a1b005e 0x1ac456d4ddd808a 0x353450d815895b7 0x9f41ca839b1bea)) (q (w 0x58a6fac0450756 0x1340404f3983f2 0x37360ea8dcc9e77 0x3c9a026c04d1e71) (w 0x1f41064f3d985a 0x96402e80349e7f 0x292613a8a489e83 0x2ae27a1c41717d9))) (q (q (w 0x1dbc7934ab98ee2 0x3d1e38a86a29e8b 0x2027a4c0a90fd5 0x14540064f4b83f2) (w 0x3d3e6c087cc9e9b 0x5740b181291875 0x28de2b18a369877 0x3322522c2531489)) (q (w 0x3d460228cc981da 0x2027a9c3d50845 0x17627aac20503e6 0x1dc46824f5789ba) (w 0x1dbc30287ac9eb3 0x9f41ce82a88edf 0x3d760308f0a9eb7 0x2b127afc27d0739))))) (q (q (q (q (w 0x9f41ca4ac588d6 0x29e41cd4f618756 0x37d61d5827d1bea 0xea47aa8281142d) (w 0x1040fc815a8503 0x18c0d24a1781da 0x29e27b1c5d700c7 0x3d9609585631b86)) (q (w 0x29e26e6c0a91b99 0x2b6e39e827d15b6 0x4ac2b18d2b0019 0x1264553803c9a57) (w 0x3d9e0b880bc954f 0x29e452aca550019 0x3da64fb815f01ea 0x327b5c2370f85))) (q (q (w 0x3ae0758f6d81fe 0x3822696c7671a59 0x145409780bd1556 0x3dc60fc8a189edf) (w 0x175c2364f7382ae 0x327bac1a5006a 0x53c7b84f7781da 0x396c218879a9ee3)) (q (w 0x24cc76288a69ef3 0x3dee61287009d8b 0x18627bec9d71159 0x112c2904f7f83aa) (w 0x112428e8b129f03 0x175c03381a48a3b 0x9fe3a5827e9f07 0x22d27c2c60d0ab9)))) (q (q (q (w 0x327c3c8bd18e2 0x31c44824f8980ca 0x1eec3c64f8b9272 0x3e3e1ee89929f1b) (w 0x3e464518c711135 0x22b273ace7506c1 0x3e566d08f938e0a 0x33f27cbc3410235)) (q (w 0x1d6c3ae847b0992 0x29c46ff8b210c2e 0x1bec77a4f998bd2 0x3e762f48d3a9f37) (w 0x352408d80af06c5 0x3e7e1f38d08815f 0x165c2d386bb0861 0x3bc42ca87ec9f43))) (q (q (w 0xd046c24fa38c32 0x7440ed87cc9b0b 0x7760ee8e049f4b 0x2fc7d3cd8f02b1) (w 0xce42118363039a 0x3d841cd827f07aa 0x9f43a5812b164a 0xce4587427f8756)) (q (w 0x8c419083610842 0x1443598a410552 0x3ea61d5827d0e96 0x29c448c8ea11265) (w 0x1c8c393833f0682 0xa84118836106d2 0xf5479784210642 0xd4c776839702a2))))))) (q (q (q (q (q (q (w 0x120468983ab026e 0x3a863a5827d1f52 0xef411b801b1e91 0x1d7c1ee898d133e) (w 0x3d2647d8933067a 0x1c1c1cb873d0d45 0x1d2c538879b07aa 0x1faa7d5c5e904fa)) (q (w 0x11342a48237014e 0x1c7c390836306c2 0x23dc3568fab0e46 0x3d242f48c7111fe) (w 0x120428c8d131d42 0x1d2c09b827f0ae2 0x9fe7d483ab04fa 0x31c40848eed1199))) (q (q (w 0x240a750c5e91552 0x108c1ea839706a6 0xeac13f81df1dde 0x9fe4a8874b04fa) (w 0x23727a4cc7111a9 0x9fe489893d04fe 0x23fa5edc5a517b5 0x28f44998fad98e2)) (q (w 0x327c3cf8b1f0e 0x22827d7c0e301e6 0x3ec621181df1f26 0x3ece49c8ecd1259) (w 0x3af27dac25b0019 0x1d2c13e8cf50292 0x9f467a812312ce 0x67a0a4c74b04fe)))) (q (q (q (w 0x89c1e5427f8b86 0x300c0404227873e 0xc4c1e54c0382e2 0x1b1a75ec40b072a) (w 0x1e84211870d03ce 0xc942134fb79f3e 0x1fd47548fb69f73 0x3ede7cf80af0fee)) (q (w 0x1b1c65087f71a91 0x1cb47c64d499a6a 0x228c6d089229f77 0x11dc44f4fbd91aa) (w 0x7b40ce4fbf9152 0x33ac341872a9f83 0x1fb43f980ae9f87 0x3f1e3968a949f8b))) (q (q (w 0x24b26a3cd4718e9 0x7a27e4c8a1172e 0x16944564fcb811e 0x3f3e30984229f9b) (w 0x3e9a7e8c4771f39 0xe6c7b88f6f04ea 0x3f4e095874d0756 0x3e9e30c81cd1f4d)) (q (w 0x2404642c75f1909 0x9e47a983949fab 0x7340fc81ed0102 0x341d5804502b2) (w 0x3f4c1ab83551faf 0x14642b8812b0906 0x37043a68a549fb3 0x3f6452ac0e101da))))) (q (q (q (q (w 0x14642b8812b0756 0x236c6d088a89b83 0x2b2e56581589fb3 0x120c7b7800d008a) (w 0xe6c13a83d50292 0x15c4095874d0732 0x2b2a7edc3ab0a32 0x3444d804507ba)) (q (w 0x15742f18fa70b4a 0x1cfc1ab835506a6 0x1d3424183ab1fb6 0x370428c85710256) (w 0x330c2ae4fdb8292 0x3e32661c4ff0e42 0x267c44d8fdd8ed6 0x148c2c985a5112e))) (q (q (w 0xf54661c4831986 0x15c4095874d0732 0x37041d58fdb017e 0x226a7efc5190292) (w 0x330c1ee88cd1b42 0x3f6c05f8fdf06a6 0x4ac3a681491b82 0x562661c5190ae2)) (q (w 0x3a9a6e0cf7116e2 0x3edc3ad875d0e1a 0x1e7c3d084251de2 0x3a9e2f488970a92) (w 0x3ef42f489d71155 0xeac1cd82751b82 0x37062b380510a32 0x3dc63cf875f1205)))) (q (q (q (w 0x24da529ca530729 0x3dc67b88fdb8bd2 0x7b45298fdf87aa 0x159c1d58fe183f2) (w 0x3ddc0ac4fe386a6 0xd5c02883ab1fc6 0x275c7c84fe386aa 0xd4c7f18fbd0bd2)) (q (w 0x330c2b385191b82 0x3dc453480809b83 0x159c1d581f903da 0x164c7c64fe39986) (w 0x1e7c39085231fcb 0x64c7dd4fe78e5a 0x1cb4399838f079a 0x159c7ed8fe68327))) (q (q (w 0x3f8c0ac80bf1b82 0x3f8e1d58cc300a2 0x294c0fc819302b1 0x64e1d583950ff2) (w 0x148c30c80bf0bd5 0x30142808fbb0b26 0xf541ee819311f6 0x1442b383ab1fc6)) (q (w 0x10920c9cdc11986 0x16947538fe38122 0x14042f486190c36 0x1e843868d489d4f) (w 0x7540f385490f3e 0x352628085e91d4e 0x17a430c85931f75 0x1522753c5191f7a)))))) (q (q (q (q (q (w 0xd8c3fa83410236 0x56444b80bf18ea 0x3a9c0e681e703be 0x17a42808d4907ce) (w 0x4dc0c98fbd1fb2 0x14641d5814906ee 0x370466180510ace 0x352655489368327)) (q (w 0x352223cc4790d1d 0x3b3449a4d499fb6 0x13147c1800c9b83 0xf2c0ba82bd057e) (w 0x208c2624ecd879a 0x35227edc78b1cfa 0x64c2b38fe78212 0x2ec47be41939986))) (q (q (w 0x237c5b88f949987 0x9d40258bb102b2 0x3bb4206808107aa 0x1d341d58a691606) (w 0x2e5c44d4f7d8256 0x295466183dd120a 0x186252ac12b0756 0x7347b98bb11f9a)) (q (w 0xd4c5818f7d07aa 0x3dba661c12b0e9a 0x3f5c4564f6f86ae 0x3dbc7d385a30b4a) (w 0x5242418cc314aa 0x1d340958a310326 0x29561d585190ae2 0x2f22661c0ed1fa5)))) (q (q (q (w 0x3ec27b7c8df0b4a 0xe6400683d51986 0x178c2ae8e090e7e 0x1d340958a3114aa) (w 0xeac0a484830ae2 0x253a52ac1930a32 0x330e50e83d51762 0x5647b9c1ed1e95)) (q (w 0x29a46618b711efb 0x2872661c0510756 0x3e9e1d58b711fbe 0x330c7d38fe102b1) (w 0x330e02885670756 0x3dbe7c98da11edd 0x2aa27d3c7051271 0x17a46618fcd8212))) (q (q (w 0x29542b38f6f1f4e 0x321447c41938326 0x28c45b88fd306a6 0x29561d5874d0ac6) (w 0x321602581f902b1 0x330e3b587bb13bd 0x305424cc4770931 0x1d7c22188f711f6)) (q (w 0xf54398879f0a76 0x1140068a1d1462 0x37fa7ebc3ab006e 0x23ec1ea8fdf88ee) (w 0x7b47778a5311ee 0x32147eb8159039a 0x23327ebc3ab01e2 0x3f7c47d4f499e92))))) (q (q (q (q (w 0xf543cf875f11ee 0xd5c4f5816b14a6 0x17546428cc31fae 0xeac52a857101e2) (w 0x27ae0a484830326 0x108c47c83d51605 0x158c45081df1dde 0x2042068a1e9faf)) (q (w 0xeac53480450096 0x27c27efc3ab1596 0x24cc2788d851e9e 0x13ca7a7c9191146) (w 0x2134352803d0932 0x27c3ef82ab0fa6 0x29bc106409f8106 0x11ac0198f4f013e))) (q (q (w 0x3bc42c9853b0886 0x5640e686190c36 0x1cc4006800f008a 0xf9c1f28a1d0732) (w 0xeac09b8fdf07aa 0x353a04fc76b06a6 0x37fc5d981dd1de2 0x77c59387090e1a)) (q (w 0x225c46a84770d56 0x1c245c94d4f91a2 0x34d43f48dad0f36 0x35b27a7cef11146) (w 0x21443fa84f30236 0xf947a787e918ea 0x186c778842307ce 0x5dc0e680810106)))) (q (q (q (w 0xddc09b80a5187a 0x30f654f83628237 0x30f450fc3d5143d 0x46c04f80bf01ea) (w 0x27e6a783ab14d2 0x30542788d6f164d 0x186c77888f711f6 0x77c6d683dd07ca)) (q (w 0x27c7c889931f3e 0x5244f58fd70ae2 0x27e0a4894b0326 0x28c439f8b711fa5) (w 0x27ae1d5874d0aba 0xef47778dcd0841 0x6c19e83dd0ebe 0x330c7558c04964f))) (q (q (w 0x120c4f5857111aa 0x27c2f485e30292 0x18742d48b6a9adf 0x18fc1b18c6501aa) (w 0xe54132868b0e4e 0x108c1ea83e50f32 0x228c35581df1b0a 0x3f5c49a88d51232)) (q (w 0x37362f485e70756 0x64c0a4809f1ade 0x34d454c89e4813f 0x24aa54cc3e50122) (w 0x64c04f8d6f8ada 0x1d7c2a488fa813f 0x35b447d4fd38e42 0x3f4c3cf83dd11ee)))))))) (q (q (q (q (q (q (q (w 0x3aac46a4fd39faa 0x30167e98c050bd2 0x3e7c21183e51e9d 0x246445181df03ba) (w 0x186c7788eac9fc3 0x77c1f38709084e 0x3efc3cf879b1bd2 0x15242a687210a0e)) (q (w 0x372c1934fe99fc2 0xd8c1b0882501aa 0x1ca41f28c7500f2 0x15247cf842303ba) (w 0x22a40ef8d85084e 0x3fa446d891d126a 0x3432089c49b97 0xa8413282750d16))) (q (q (w 0x22f24e2ce750462 0x20c1928081150e 0x108c3cc89c518ea 0x77c6c28b330642) (w 0x235448c88a30d56 0x330c6e585e9126a 0x35bc2b88c050ed6 0x4ac091812702a2)) (q (w 0xeac0a4809f0212 0x178c52a409f8326 0x294a4f5cfd713d6 0x29561d58c850ff2) (w 0x29a452a840d0101 0x330e1d580f1190a 0x13542cb87090fa1 0x2ad45e48dfb015e)))) (q (q (q (w 0x3f547a48f8b1f3e 0x24463a47d19fa6 0x5640e6861b084e 0xf5450e800d008a) (w 0x24827c5c3ab1fbe 0x151c38484771ac2 0xd8c391872919d6 0x2bc3fa8f8b017e)) (q (w 0x353c08d8f9f1fc2 0xeac5348377026e 0x25345cb88a8815f 0x1f446618dcb015e) (w 0x2952057c377026e 0x3bbc21188fb07aa 0x24e40788bc90c26 0x15c405785e91b9a))) (q (q (w 0x64c0a4848313d6 0x79c702411b813e 0x169c2cb870913ca 0x2f246fd8de91f3e) (w 0x27ae49c89190ea6 0xd841b187ef09f5 0x1e6c49087091ac2 0x1ca4390850908ee)) (q (w 0x13ee4f585490a9a 0x37ec55a8e5b1f41 0x13ec4a687531792 0x23446b688d489f7) (w 0x372c0c184fb11b6 0x317c4128d7489f7 0x22f23f7c5ed00f2 0x20c1928bed1f8e))))) (q (q (q (q (w 0x108c6f483d50fde 0x135430988a3084e 0x1d4c3be8bc9172e 0x13ec2f48939126a) (w 0x4240958c0506a6 0x4dc04f8d6f0236 0x263a04fc1930292 0x7b4040411b8472)) (q (w 0x1140768f7c8293 0x27e04f89128327 0x1c943cf8f110d19 0x3eba3f7c5470e42) (w 0x27ae1d58eb91422 0x27a52ac9d71f25 0x259c1ba409f93d6 0x35be5e489389987))) (q (q (w 0x35d63e1880d04d9 0x34fa0a4cc850291 0x307269fc4631e82 0x108c210808d0646) (w 0x27e04f893c9b9b 0x249a702c2790541 0x3cfc20c4eb99d8a 0x3f444694419837a)) (q (w 0x247a762c8d511a2 0x29b41504eef88ee 0x27c4a84f11848a 0x1424053854a813f) (w 0x2c9e593899e8a97 0x23fa5adcb5b1495 0x3f8c30d4b27964e 0x3d0638289149e7f)))) (q (q (q (w 0x22b27bec70511bd 0x3e2e5d8842303be 0x186a7d0c4610069 0x79c2138fc78122) (w 0x37ec7cf870913ca 0x2f242d385971bd2 0x2a627e9c7530bd2 0x108c30d8ef112b6)) (q (w 0x77c2f484271f3e 0x57404c8a1892b7 0x2a663a6812b02be 0x2a5474380410019) (w 0x3af404c80809faf 0x3f7e1a9815f02ba 0x274a7f1c04714f1 0x1434776800d0456))) (q (q (w 0x3fa61a9874d0256 0x2a640af8fe30905 0x3f8e3a6812b1746 0x3ce27e0c16d1f81) (w 0xf3279cca951fae 0x3aac44d4dd59baa 0xf7447c4fd7912e 0x14042448b209fd7)) (q (w 0x3fbe4c98fd69fdb 0x25327eccfd91251 0x145a7f8c9290e0a 0x6cc2a44ff38b1a) (w 0x17546218f8c9feb 0xab41174ff781e2 0x3fee15c800c9ff3 0x151a5d1c12b1745)))))) (q (q (q (q (q (w 0x3afc3f74ffd89fe 0x22847df8f9c8fdf 0x1d9c3b489609d7f 0x31ca4b0c9f90f22) (w 0x23ea4fcc78b0b86 0x3edc6024fff9d56 0x3ffc2f48c71116a 0x3d247ff85e91faa)) (q (w 0x1dac4fc878c9e93 0x4dc3dd83771e92 0x27c1d584831746 0x1bdc3dd896093f3) (w 0x1fba4fcc9f912c3 0x40063558f4988ee 0x250c48d90038bd2 0x120c5d189f91266))) (q (q (w 0x3f8a48dc3ab013e 0x3840af49f996e2 0x121469f50058246 0x292400689f901da) (w 0xeac02890050d6a 0x3f8c5188f7693f3 0x249a69fc3ab0256 0x7e407881611fce)) (q (w 0x1dac5498081009a 0x3aac47f83531c2a 0x40144fc88d91a7e 0xeac04f891b00a2) (w 0xe644ca8ebe809b 0x246e2f48dcb0212 0x3e447f78da11fd5 0x3f64762891b06a6)))) (q (q (q (w 0x271463a491b9f7a 0xe64041804b0246 0xd4c1ea879917da 0x3aac47d84231fc2) (w 0x2ccc0ef8d850642 0x246449a88a30d56 0x3efa4e2c3ab11aa 0xe641ea8dff1326)) (q (w 0x3b162f48dcb0212 0x327c8c3ab06a6 0x1cfc1ab8355158a 0x246e1d5891b1d8a) (w 0x353e2f48d4f11b5 0x27147c8891b1f59 0xeac04f84831746 0x19bc05a87409237))) (q (q (w 0x379c15584b9020e 0x2c0c50c8a1b0142 0x4ac0b083530ed6 0x41e35a83ab00a2) (w 0x9e42ab8ad91bcd 0xe641ca873f14f2 0xeac028812b02c2 0x379c4fb8fe88cdf)) (q (w 0x19bc20c8a1b020e 0xeac028812b02c2 0x14344fb8d2a820f 0x3684493466f8256) (w 0x41c453866f11b2 0x27c0958fe31462 0x2862083c0510756 0x29e409181610142))))) (q (q (q (q (w 0x12dc25a8463001a 0x1441d586b51492 0x229c4ad89329bcf 0x12146f38ec59286) (w 0x27c026891b020e 0x112411d8b16809b 0x24d449188bd0d56 0x17a469141079232)) (q (w 0x346f983d5020e 0x2fc07681091ff6 0x7e4802816302c2 0x1dac54980810096) (w 0x41e1d583531c2a 0x3f5447b8c151e91 0x41c7ff85e918e2 0x17a43f741078756))) (q (q (w 0x234446a86a708ee 0xeac083891b91b6 0x24d45a188bc820f 0x41c04f8ff69687) (w 0x13404f84831746 0xf7448141078756 0x41c4e28f911fde 0xeac04f84831746)) (q (w 0x7e47f38160820f 0x38543b58a930102 0x1444918fff06a6 0x2aa449549c58756) (w 0x7e40b08c158212 0x38543b58a930102 0x348e1d5805106a6 0x379e5188f7702bd)))) (q (q (q (w 0x348c47c8aa90212 0x40144e285e918e2 0x324e2c3ab00a2 0x9e40848d238326) (w 0x17a47508aa904ea 0x40144e288d511a6 0x34fc7fb83ab00a2 0x1441d5809f200a)) (q (w 0x10641ca49c5820e 0x1a9c34644199dda 0x2e8c23a8fd90c72 0x9940268a310cde) (w 0x41c02881610832 0xeac4e2812b013e 0x3a860e68f528cdf 0xd4c08481610732))) (q (q (w 0x256c4508fd71552 0x3bb67de85e91fb2 0x20c34587991e9d 0xf541cb8bed04ca) (w 0x23ec2118d9106a6 0x3e7c75581df1666 0x22aa7a4c3ab1146 0x18e47a48f4f92b6)) (q (w 0x48c7904f498d4e 0x13ac6f983990962 0xd4c211861b07aa 0x3aac2f481df1206) (w 0xeac7a489351152 0x19bc776848500a2 0x1340838051138a 0x13646e809f0756))))))) (q (q (q (q (q (q (w 0x131437787bb0f15 0x41e7c685c30bae 0x3af47a5466f9266 0x1cb43998a9302c2) (w 0x153423b8916938b 0x27c4e24ebd9552 0x65c7c64eed8756 0x3af4084815f02c2)) (q (w 0xeac04f866f0bd2 0x3b327a4c74d0e5a 0x102c09181470296 0xeac549808114d2) (w 0x102e025872d0e66 0x31c447c8fd111ed 0x1d347a4840b1ffe 0x17a47f28fec9d9b))) (q (q (w 0x3b344948935123a 0x3b36026874d0e5a 0x23525c4c0f11711 0x3b3446d88d12006) (w 0x1cc45c4874d0756 0x32766c09f009a 0x1ad46398bbf1492 0x2aa451a892702ea)) (q (w 0x1cbc77681090722 0x27c1d58051200a 0x291445a4f498bd2 0x23fc55486b51f6e) (w 0xddc09b8f4911f2 0x3d2663885e90e5e 0x1ad425a8a491df1 0x19ba4a1c9431df3)))) (q (q (q (w 0x2e243a6872d1e92 0x2362337c09f0e62 0x40144a1866f1df2 0xeac04f8ecd00a2) (w 0x19be026874d090a 0x2d0c15c8b711e71 0x248c2058449200a 0x1ddc04f89191ffe)) (q (w 0x1d341d5891b0e5a 0x23dc2058eec9233 0x31c43f7810908ee 0x1a9c48c85e91d7a) (w 0x2fc7ef440b8756 0x240450281090ff2 0x247475584491b82 0x27c2058929126a))) (q (q (w 0x1d341d5891b0e5a 0x1fe63a689368817 0x17a40288c151dd9 0x246605f8b309203) (w 0x3eec084859302be 0x31c448088f91552 0xeac04f87f90bd2 0x2e24337840b00a2)) (q (w 0x102e0268731013e 0x3ef47ec895b1d7d 0x3a9c4ad88a08cdf 0x340918161039a) (w 0x1ad425a8a4908c6 0x3f6475c866f00a2 0x12141d5809f1f7a 0x118e205804d0e9a))))) (q (q (q (q (w 0xeac0af8a1d13d9 0x3412482a08cdf 0xeac33781230726 0x32337c731158a) (w 0xeac50e8a5302ee 0x2041248dc49203 0x48c0938393001a 0xf54337804b1202)) (q (w 0x2ccc47d84230642 0x228c5628eab03be 0x1cc4399872f1266 0x1aac3f7466f8e9a) (w 0x17a44ad889f1f7e 0x108a337c3ab0cde 0x372c6c28f9f1a8e 0x22a42f481dd03be))) (q (q (w 0x4dc3378935123a 0x23520eec74d06ee 0x7763a681dd1a9e 0x19be22f86b50969) (w 0x118c0ee80511d8a 0x1343a68485013e 0x14433741dd8816 0x1cbe3fc804c88c7)) (q (w 0x1f7c73a881d1afd 0x108c04883e518ea 0x77c30d8f9f084e 0x1fe62f48f4f1152) (w 0x110c3dd8c870cbd 0x186427585930962 0x1a9c0ef80510c36 0x236c44b8d4f0c72)))) (q (q (q (w 0x27c39785e90ff2 0x1343a684850e5a 0x34fa026c1dd0816 0x7761d58fe301c2) (w 0x249c46c8da1114d 0x28c46ee800c8817 0xeac0958b251ec2 0x2722397c27d0e96)) (q (w 0x3d84518839b1bba 0x1c842a481090ff3 0xeac49b85e91f56 0x134397827d0e96) (w 0x10640ae404d813e 0xd8c2a480bf0212 0x9f47d587230e42 0x27c1d5874b0e5e))) (q (q (w 0xd4c58744198bd2 0x22a675588fb0846 0xeac45188d503be 0x290246dc27d0e96) (w 0x3eaa480c6b11b76 0x246e2f485490e42 0x24a61d590051bcd 0x24d64fb80f50019)) (q (w 0x3f22026c04d1225 0x2e5c46f49439f2a 0x250e4a188df912e 0x28c42418051126a) (w 0x4ac7f18ba303ba 0x7761d5809f0e9a 0x57a49acfa71245 0x1c1448b495b96e2)))))) (q (q (q (q (q (w 0x3f4c7d949179242 0x14449481091393 0xeac7f89001122e 0x2862494c9350bd2) (w 0x574642804514f2 0x292607883ab02be 0x3c441948c210541 0x385460289f91f0e)) (q (w 0x58c0fc808104f2 0x48c08480f10756 0x30124fcca49024e 0x12c02880811c2a) (w 0x2924084812713f2 0x7741d5809f1252 0x27147b84929809a 0x27c4ad8a1d07aa))) (q (q (w 0x1340ee89290756 0x3704800891692b7 0x245e49a85e909f6 0x256c08489c91fe1) (w 0x256e02681dd126a 0x10340ae8a1d16e1 0x424534808103da 0x12c02887d1122e)) (q (w 0x4dc49a85e912b6 0x7741d5809f06ee 0x3c447c3440d809a 0x30143378e7f001a) (w 0xe441c98191146a 0x57c6cd81630212 0x14dc24283ab200a 0x35ba1c8c73101e2)))) (q (q (q (w 0x442337c0af0bd2 0xe4c602800d0492 0x3c9c33781090246 0xe4402280511b7e) (w 0x14dc29c85930b82 0x24a4398840d01e2 0xe4602681dd013e 0xe4e49c8b971145)) (q (w 0x3d40728a1f1f15 0x2cfa206c3ab02be 0x83430d8ef10106 0xd8c05f8163039a) (w 0x372c2a484870e52 0xeac2068109024e 0x3e2c1f283e71286 0x8361c985e911be))) (q (q (w 0x144057810909f5 0x4dc1c985e9041a 0x7741c889431ede 0x1fe2057c04d013e) (w 0x77613e874b0756 0x24d40ee81091235 0x1c1c35141dd8756 0x164c3098a671bf6)) (q (w 0x24e446a8bc91152 0x42448d827d0e96 0x1d2c1d580f11492 0x106446f41dd83ba) (w 0x2bc39781dd11b6 0x24f4489804d013e 0x38c091815e809b 0x77612b836c815f))))) (q (q (q (q (w 0x2bc1a5896706d9 0x27e04f83ab009a 0x3dc1b88e3512a5 0xe46508800c841b) (w 0xeac4fe80450756 0x13604f804d0696 0x91c12b8ec71b7d 0x14402280f706e2)) (q (w 0x27c057820c813f 0x332204fc34b0756 0x48c00640af84be 0x1360268950841b) (w 0x35cc3bf8d6b0fc1 0x6c10987ea8727 0x106611d8d82881b 0x13ee6df80330a71))) (q (q (w 0x238a337c5151ecd 0x23c2397c3e307ba 0x1fe647387d18e0a 0x22a639587970d15) (w 0x236e46084491171 0x14141bf80a70a45 0x3d5a46fc7c319e2 0x6940ce80350b0e)) (q (w 0x1d6c62c458780ca 0x3dd248bcced0f42 0x16843f6491b80ca 0x1d6c3ae8f991072) (w 0x20e67ce8a7108f6 0x2f40ce87371d45 0x203c137492982e2 0x3a2c422879d060e)))) (q (q (q (w 0x165438f863b0c7a 0x199c28e866309aa 0x2347e349438892 0x256e1a689d292a7) (w 0x47213fc17504fd 0x1f3446f87f50002 0x670381b50fc2 0x19ba0dec1bd0835)) (q (w 0x3b8c23d441b86b6 0xd6c092866e91bf 0x18647e586168cdf 0x24567ee8914938b) (w 0x31a24a1c9f11285 0x11c231dc63d0c76 0x3c9c29d49c9805a 0x27f639b876913f3))) (q (q (w 0x3a9250fcbd10f39 0x2e5c4784a4983aa 0x19be070866e94cf 0x3752534c0ed1da9) (w 0x303451f8aab0e7e 0x178c3838c4e9557 0x9943918a9f0f3a 0x2c3e3a4838306fe)) (q (w 0xdfc67887291f01 0x670380010fc2 0x2c3a59fc25b06e5 0x2f1c1bf4b0f8212) (w 0x111a5a1c3390e7e 0x21ac3ce86630d76 0x1c8c3938345068e 0x13245248b929713)))))))))) (q (q (q (q (q (w 0x164c30b86190a42 0x1d741be8f8d060e 0x1e843a887210eb6 0x29261f1879f153e) (w 0x2e8e3ad87951ccd 0x29425e3c3250849 0x2444b8424b8496 0xbfc67c837c94a3)) (q (w 0x17b45288bd185f6 0x164c2d18914980b 0x97c57784c4922b 0x324c2e185d700ca) (w 0x5d4262425f8ed6 0x5c471984c4981b 0x1ac5394c1586b6 0xadc0de819d033e))) (q (q (w 0x5c468283d10576 0x6f63b580e106b6 0x28a47ce8baf0f41 0x30860e1817c975f) (w 0x1cac73c826b1a69 0x32462e4c4f8676 0x1404282811c98b3 0x2f247e78cec98bb)) (q (w 0x2c3a634c75307c6 0x1fa2587ca3f08fe 0x1c3c218887309de 0x186c183868709df) (w 0xdf44af85470f42 0x1c8c390875b0eba 0x21ce2f483e319da 0x193c638c35913a5)))) (q (q (q (w 0xf2c61083d0990f 0x3326688879e9843 0x26225e1cbc310b5 0x1a842ec4cf9817e) (w 0x6740cf806b05ca 0x30a41198360833b 0x2e7406d8e890bb3 0x184c69a879e8d43)) (q (w 0x1f343f086a10b42 0x10842118323064a 0x356c3f046a19f3e 0x29944b34d118f86) (w 0x351e071800c9a7f 0x395a6a7c04d11dd 0x55c0a48d5b8652 0x3b0c4e74d6b829e))) (q (q (w 0x35be1d8896f049e 0x41a4a1c6ad1285 0x225475588b50ed6 0x262a083c8b71b42) (w 0x8c473c842104ca 0x252a4c5c3e316ca 0x8cc3124d9b8d62 0x3246808b65023a)) (q (w 0x108c1b181d501b6 0x1a82312c3e30676 0x245447a4dc187c6 0x1fdc08e8c7f036a) (w 0x36c06482330f92 0x14fc09b836306c2 0x372e22489429b8b 0x375619d8dc510b5))))) (q (q (w 0x192479b80871e1d 0x13c426286ab0c3a 0x1f342e185d704de 0x144c78f8d1026) (w 0x3241188233122a 0xd841c0889d01b6 0xcec6e28da106c6 0x23d43b583f107e6)) (w 0x43cdd507d6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1081711380330687267982085951659188108015157272),(2,222653386473476),(18,22838394147670992534588661047346903572227323732101),(28,328791912003870725),(38,1144037463540818073),(49,8117490718327281189009),(60,222654191878160),(67,1557204807516076536368016586114348043415526594100817469485),(79,972894629782790297),(87,69218235075823471862808709),(115,99516675235989),(117,117110136389781),(129,64080189707046046227693714),(130,53199119357137852752724021),(131,345768926272266631251887154970074387226668),(134,26295833830209098598187012),(136,1058448727910678691),(141,14646953510047129550866),(164,55617007894376454898761876),(187,959369535638675603),(189,120409074008211),(201,6789185531782209126533),(202,995364242830393397),(205,9445881513952169935035),(206,343041848540521826656499617527838088003716),(211,549474892626935839),(218,53332488216599),(222,5152358495022741933637719016284307),(223,5192928283521803565765178365952144),(238,125906430894258),(244,19344510362924130330935312),(262,824247802519543940),(275,619044375591201458901015093398),(288,1918659562392644632580),(293,8707705475438841536675),(294,125906430894243),(302,1031427131153162388),(303,9335083928427649278085),(304,125906229436562),(319,9335038892430503157908),(320,8523265057398015074454),(329,65288156192370657375739954),(348,102815948365981),(353,9408979017505716347073),(357,6862981524623493144709),(359,38385682434769485375578149),(361,4612235490021077262362),(373,1153027620029792413),(377,139654017630399),(390,70126146975196649108971653),(396,391847256133115929),(397,9445881521099733590183),(405,7121285482900595490973),(411,70124781916130797092651172),(453,8191322751510859112615),(456,101167217655940),(457,37783433305385602482683920),(458,855785096552431766),(462,9076667379610375471257),(482,1148548761762881719),(484,104466155389082),(487,2498849),(500,32439284260889),(506,19345137664825822487494672),(517,8412670159699074383969),(518,25388881224593543000137746),(523,140200551833744),(524,468429891147571245),(525,7932942211147155800211),(536,4095654622005155168302),(547,32040260867454665727688722),(550,3837377684774920298501),(561,8449581680389965529241),(572,98531513050719485707223078),(580,29319919527919614859747397),(588,3837386685926861209608),(591,8117526774615044055188),(599,8560284664479895593158),(601,8560226109437932273733),(606,222658218901580),(628,114912388489360),(631,274854729019146898384798203934),(637,68916741670855888258506900),(645,14757800630218742456338),(654,3837377681477190885412),(661,8560320693827207323812),(673,31435871780660140518457367),(677,47833453600787),(682,999917878962077846),(685,7121163872514973270161),(705,9076793500193768792262),(706,9445881518899032973502),(707,41875225651914936720597174290861850757),(712,75566055071195379098968221),(730,32040076413534074370097180),(748,1787958192144408580),(750,68010268698602296885641361),(751,563000536660877337),(752,27202085455049552476389380),(754,32040113316027771239383056),(757,6789090952341407989793),(759,38387305910397901178519568),(765,9445881518899301408958),(786,2576106206026424868585905129365528),(789,9445881521096176894135),(797,30529029837496278002581508),(802,14905446649199623692322),(808,1153060607123480733),(823,968376734759198867),(843,42374213577181429352155366463240552598),(844,76775866397583089350754502),(846,1071984270166769830),(848,38386973823956482565513261),(849,9076870067985174937766),(852,486445391383535689),(867,220455168622608),(872,9224480053770520772786),(885,4021867644610805334060),(892,8560320691627646886052),(895,138554371768492),(898,69827377766485),(909,572010484828979259),(919,837769594772398143),(945,1837536273637007380),(951,9408947493956786774206),(960,1058450378587521197),(980,1153061708313116862),(981,7674638256168789745804),(987,141304291885153),(991,3689546993468761587716),(992,213862125879372),(993,216056316706820),(994,7896044164967907401751),(995,74356870862036485904154771),(996,220454363217924),(997,220459195646028),(998,217706389553168),(999,69827377856604),(1000,9297978738107294064694),(1003,3252489),(1004,3350793),(1006,3350797),(1007,213858098855952),(1008,215507366297616),(1009,3187039),(1010,153384959328272),(1011,3219733),(1012,224853215133712),(1013,25388696716618210033680388),(1014,216061149134924),(1015,455617247499208736162250940486),(1016,3350805),(1018,3252503),(1020,9298113876334698307638),(1021,3219739),(1024,20272937941218944043462400363630657554),(1026,68725986992187),(1028,3285285),(1031,3252519),(1032,3285287),(1035,17614096474918247351157474233877225490),(1037,3350827),(1041,1067482317055287474),(1043,3350833),(1046,423386199433338905),(1048,1139532766214004890),(1050,3252549),(1052,38387158345452511361040446),(1053,3252551),(1054,3285319),(1056,46733204037657),(1057,68725181423645),(1058,217710416576588),(1059,572024230066503727),(1060,2535571103424877847793002120101892),(1061,864793387331919892),(1065,986391133604241540),(1066,2515256504055474295104290727034896),(1068,2515281263158786803707249154031636),(1069,34088551882774),(1072,990909029164671124),(1073,192967377928208),(1074,4320608862524291282464005604655240),(1075,562996686222499865),(1077,486445941139071012),(1079,1130522268021588116),(1081,4685909891719199383584),(1082,12953493667),(1083,217711691792413),(1084,1107991623756079261),(1108,314468205850267247214774861862),(1133,8412616112100734443564),(1135,3763460089244863840260),(1152,8523427186984063484040),(1162,628941246887263549649880522816),(1163,2576118587843931478344164735959056),(1164,81919790997589),(1165,344403642622235659409274094260094856396933),(1172,3793251354828977809195298146386067),(1178,9298122900026627465302),(1185,2576116112871285191604279001407524),(1193,53332622581777),(1194,99516876529813),(1195,15436906601),(1196,8449599696438547857609),(1197,9335160511064274591925),(1198,423386197889835030),(1199,436896996973273119),(1200,76776124629477722483433629),(1201,139103926198429),(1202,94019318333572),(1203,12148056210),(1204,1058450378587562157),(1205,123706736386205),(1206,71333670855769177309012108),(1207,101167217918125),(1208,220701673461628944),(1209,220701673461653534),(1210,8389492795),(1211,224852409729028),(1212,11878801470),(1213,15905824890),(1214,3911115109376611991556),(1215,1153060609606820059),(1216,99517749035029),(1217,139103926231261),(1218,30240126828564),(1219,139103926198485),(1220,3691421716),(1221,8559901809573905227829),(1222,3959857188),(1223,218255339962372),(1224,1697253593662491852804),(1225,53330676531229),(1226,105009870544925),(1227,8707655931444088512657),(1228,1031425481885761684),(1229,53330676531225),(1230,7969898764533436194964),(1231,3959857172),(1232,37783433161279211439538221),(1233,123708011561121),(1234,7932955736791659724959),(1235,55528894382125),(1236,563003286043754525),(1237,3763523139640452431888),(1238,121504424476780),(1239,14832083052),(1240,959366238378950813),(1241,2656538328690782707716),(1242,562996688168656921),(1243,562997787881611284),(1244,116006664814642),(1245,123706736386201),(1246,102816686710948),(1247,68727664713757),(1248,990910679572750483),(1249,9076798002144061595846),(1250,240188780772613882345525837848),(1251,1139548160517644445),(1252,1026932878649893005),(1253,35737349365785),(1254,99517815996548),(1255,12148170884),(1256,1108016365720871078),(1257,9335160511064274591922),(1258,436900847075991581),(1259,436900846606229533),(1260,117110337872019),(1261,968391031162069145),(1262,140204713017537),(1263,1153060609606721693),(1264,8302007727800892956829),(1265,9076761955752708694168),(1266,3911115109377417396240),(1267,572024229194063927),(1268,1004422574141300882),(1269,12282405017),(1270,959355791340642436),(1271,71335183677958597983772873),(1272,56631627382820),(1273,101715093749812),(1274,436895897662758932),(1275,64382716314343088936083592),(1276,70730610047153344779796628),(1277,11878793260),(1278,76473819410118519146848404),(1279,101167217713299),(1280,27204003916433218269806615),(1281,9408839395470833500310),(1282,47834460618772),(1283,69219378967641615043338372),(1284,990912329042010260),(1285,1031448573240443021),(1286,99517749035161),(1287,9408965483614136844442),(1288,12349513891),(1289,12953460894),(1290,1044941228704391304),(1291,7969700589106730508421),(1292,74355727132375418508853392),(1293,12819243169),(1294,855785096552407190),(1295,4685968441264476553278),(1296,1139515171880214682),(1297,106115154436246),(1298,106115691405456),(1299,101167352160420),(1300,34088551882790),(1301,9408947487359112798391),(1302,1139515171880190106),(1303,8560118002701748928556),(1304,1107986675685154966),(1305,8560320698775009566884),(1306,135802438246554),(1307,1139528917520195737),(1308,68725986992148),(1309,8389361723),(1310,69827377799213),(1311,8523368657784919367830),(1312,8560329682331475583112),(1313,1153060609605869661),(1314,1139538264443338925),(1315,1062977070912282820),(1316,42208120870455973562414893742502191159),(1317,9224214307852434751632),(1318,12550824068),(1319,68009493773189175684808840),(1320,364818510939258910),(1321,7010591510956984156304),(1322,76168082591883120685523009),(1323,9076667381809868628118),(1324,1044936280432205960),(1325,140200686117008),(1326,9445881489759491465376),(1327,16980598988),(1328,101167217746069),(1329,101167217918109),(1330,101167217746067),(1331,9297978738107293810717),(1332,8117346601489736605829),(1333,9408947465916891193494),(1334,11879686302),(1335,1126002723126517919),(1336,572024229395619902),(1337,1139539363417915549),(1338,7121271969902220304520),(1339,842268798367260816),(1340,12282388612),(1341,9445881521098324631742),(1342,9408979025751650787518),(1343,140200551866512),(1344,102816686710957),(1345,9408708773487305965718),(1346,1049449226981654592),(1347,1126002723462176941),(1348,1148524020402372762),(1349,7932955736791659724950),(1350,9335115476717939490980),(1351,8707908163813708046537),(1352,1126004372998037667),(1353,9224214310602354712733),(1354,9224214310602019152016),(1355,8389361715),(1356,65289927187904619238072468),(1357,6789190044178802049160),(1358,69822948237334),(1359,69825297104947),(1360,571991241496346666),(1361,46733808017428),(1362,46733808017433),(1363,79792941346134117385961476),(1364,51682885672982),(1365,5152351079170898174805638609592470),(1366,499958389490360388),(1367,35738288791561),(1368,9372072020758840697010),(1369,32439150084116),(1370,8523849836),(1371,77078097870493995576549554),(1372,631415917855529282220636446868),(1373,8781695141208057897161),(1374,255041944517008945423063318532),(1375,59380540940324),(1376,1153027619291373721),(1377,1153027620230865041),(1378,8449581680390569140357),(1379,1062978720045277380),(1380,129757876101283),(1381,55616233081580814252646462),(1382,824254399589310608),(1383,9076811514592278274246),(1384,1044961022799683717),(1385,1040457422299799716),(1386,1139531116543770772),(1387,97318457319579),(1388,122607426191521),(1389,1040457420353495219),(1390,38083487868852574695440400),(1391,995382389537726610),(1392,140754468626603),(1393,1126006022265561242),(1394,46732801245209),(1395,563009334029361188),(1396,8523427187535362965650),(1397,74356870835014338048475289),(1398,7859236301295347466380),(1399,9335110950025413558412),(1400,83015275585556),(1401,8560320698774203957381),(1402,119859250946199),(1403,8707786537483153735837),(1404,9076653869361651925155),(1405,55617081703874596701413527),(1406,8744747595567029526676),(1407,10805059632),(1408,16980598910),(1409,968378386040152217),(1410,46733204037661),(1411,382851052867067929),(1412,8117490725474308169876),(1413,1062976521022226596),(1414,8117436673482216865932),(1415,571993588077150695105126449207),(1416,7932955736791659724953),(1417,454914145604149268),(1418,454911396825079828),(1419,3837377677627759034388),(1420,3726679198787327926301),(1421,436884899660742676),(1422,7969961829224420925593),(1423,32439150026777),(1424,50583374045252),(1425,35738288889881),(1426,968375087236694163),(1427,564556877650668893626264100901),(1428,1031423832416952468),(1429,106115020243108),(1430,125907034874034),(1431,138004078796981),(1432,50583374045204),(1433,53330676416541),(1434,9076838520244976148658),(1435,91813382119474),(1436,100617462104228),(1437,9334975835989278490781),(1438,7933059316282608001171),(1439,815249400699977861),(1440,1004422576154566802),(1441,74357129233564150310354999),(1442,959369537316626589),(1443,55529297059885),(1444,959372835650158745),(1445,9999654962),(1446,495453140528439366),(1447,9999704117),(1448,391843406298685460),(1449,436899746758762521),(1450,106114751766686),(1451,463926292795432998),(1452,391847256133091353),(1453,7527113853071156002960),(1454,50583239548948),(1455,4612122914324044087316),(1456,8191327264457341984921),(1457,16624427273292065200537604),(1458,3691421732),(1459,67626139820052),(1460,563003285440184340),(1461,3800475185030400983044),(1462,135802035544228),(1463,729669461565677700),(1464,89070979195029),(1465,8449410519962276364451),(1466,382835107532316680),(1467,1062978720246833316),(1468,117658147291287),(1469,81915763957768),(1470,470472832268470357780556054665),(1471,35738087776288),(1472,3837359656632313847816),(1473,7674638256168252833925),(1474,990910129817329812),(1475,8389353557),(1476,2576123541720631190937995661697060),(1477,1112510068736827588),(1478,30240126844950),(1479,15905824860),(1480,102816485245076),(1481,224307486343244),(1482,106115020128404),(1483,69827377766429),(1484,68725986779165),(1485,626465367583514641421160349844),(1486,50583239565332),(1487,50583239565341),(1488,63475173300326084369350788),(1489,2576170584349298128054564980097096),(1490,9408965504506401276067),(1491,83018967040070),(1492,70126220838735238399393945),(1493,279253416822579247),(1494,213857293451268),(1495,38552297428847093748070326903423557685),(1496,69827377741886),(1497,53332421566534),(1498,8560194574893215694993),(1499,8117409653533988520083),(1500,127006143783075),(1501,69822948237350),(1502,981896881503576235),(1503,1062977070778040453),(1504,131403183644834),(1505,4990007617582793217391283436707893),(1506,68725651185684),(1507,292768063659704337),(1508,8523849820),(1509,1135036313747824852),(1510,125352715067437),(1511,47834460635158),(1512,571991241227903023),(1513,68725651447876),(1514,108310284697685),(1515,46732801359901),(1516,51989713908682455394680964),(1517,436896998315434013),(1518,486445391383273517),(1519,65289927187904618030112904),(1520,77380661294717442282938542),(1521,106115691372688),(1522,9445602261633181343881),(1523,7822230225905956069522),(1524,77380661308244735987212448),(1525,9076653869361651925167),(1526,9076653868811560362128),(1527,14832099453),(1528,9076798002144061104275),(1529,106115691053114),(1530,14832083003),(1531,1062944631225032837),(1532,138003340689595),(1533,46732935602205),(1534,12482682900),(1535,9408852893623452565664),(1536,5756068744873541599253),(1537,463042169349179571497212215443),(1538,314466089934858444245047844908),(1539,995415926924337330),(1540,842271548220088461),(1541,77380661402821425928536247),(1542,1053954475541373083),(1543,9298226489421435977940),(1544,563017030879158357),(1545,869299193298288793),(1546,75565907425167600715538579),(1547,7121298996998213730457),(1548,1148524020402372778),(1549,85768081678389),(1550,29015916919841163728584720),(1551,140200283398314),(1552,75565907348601459046580370),(1553,619040748924423076706566578330),(1554,1067470223769706644),(1555,986394433817075871),(1556,218256615301124),(1557,986394433817075869),(1558,9224480051571094864050),(1559,8191327264458147430550),(1560,8191345281055680061597),(1561,990910679573102739),(1562,842273747243393177),(1563,76170960671323168414474373),(1564,7121285486199130292377),(1565,65289927187899670227787924),(1566,572008833883742228),(1567,76473118411316372855619747),(1568,38388006891175751274971182),(1569,1130524467246309524),(1570,117659959255191),(1571,1148547113166889158),(1572,9445881521099733712991),(1573,1139541013557887149),(1574,9445872497403776942124),(1575,21103583763935749087836100846900461584),(1576,101167217917989),(1577,32038231518424479794610180),(1578,33549388792942766262992900),(1579,8117382631936224231557),(1580,50583239565331),(1581,46732801359897),(1582,10256772556582583205911),(1583,38387305919409498479771664),(1584,463926291855884326),(1585,3763460089245669244944),(1586,38387305919409498815537198),(1587,1837526928593756245),(1588,572025878662881335),(1589,436895898602283033),(1590,1008892082800304153),(1591,131407546204334),(1592,9335160511064274591907),(1593,139104127590618),(1594,1783495275789672464),(1595,688333048816540436867087261714),(1596,85766269313049),(1597,571992890763616281),(1598,139103993372892),(1599,69825498406943),(1600,53332421550100),(1601,869295894964731967),(1602,6789108968389319229585),(1603,9335160513813053661347),(1604,69827175915551),(1605,25993897523213369436422148),(1606,688333048816540419273290604562),(1607,307041169819196846699693965332),(1608,14462679751585358856222),(1609,1139548160047939757),(1610,9482765963556937007156),(1611,141304224292990),(1612,141304223744064),(1613,35738087579673),(1614,141304224292960),(1615,162180246945796),(1616,46734747738132),(1617,490942942623146004),(1618,139104127131748),(1619,46734680629268),(1620,141304359002208),(1621,141304223744096),(1622,106115154485396),(1623,815240603533222034),(1624,283744370790965268),(1625,106115154485412),(1626,3911115109377887330308),(1627,1765480877145907216),(1628,53330676416537),(1629,9076653869361651925015),(1630,1139541013557977306),(1631,1139541013557887076),(1632,139105067180132),(1633,101167217672338),(1634,1148524020133961894),(1635,35738288906265),(1636,534855084482621865785224052759),(1637,1062975419295498403),(1638,14610114065644726239257),(1639,4787126566934298380170235278000285),(1640,99517816127620),(1641,8264956585624875040796),(1642,572024230267805751),(1643,1031425481885761709),(1644,101167217803421),(1645,3726688208735562776580),(1646,4095668132804037279793),(1647,68725181472797),(1648,46733807747091),(1649,69827377668125),(1650,572010484828954679),(1651,55012803243485373355442204),(1652,8375812720143709257879),(1653,572024230268117079),(1654,572024229194113079),(1655,70126147119328882098208916),(1656,216057726263300),(1657,3911101602428839280644),(1658,9076622342513851834518),(1659,8523265057399155925136),(1660,9999671349),(1661,4058752127208773689379),(1662,179777265418316),(1663,38387305919409498479984711),(1664,571992890495377430),(1665,128654404575399),(1666,1126004372997906579),(1667,454892702778163205),(1668,53330676531231),(1669,53330676473887),(1670,1135009372893569078),(1671,125907034874004),(1672,240180014363235646512740581380),(1673,1108012517295702182),(1674,436865108451442708),(1675,139105067049173),(1676,1139541012685430957),(1677,117108861247637),(1678,77380661402825826055708865),(1679,4058752127208774099017),(1680,46732935602201),(1681,55617007898880054526132370),(1682,423386197889835033),(1683,7969952822025367265413),(1684,9335038908376978964628),(1685,532378599941069271115811201170),(1686,9335160516013486391474),(1687,4058752127208035762198),(1688,828761849185149081),(1689,617050328923709510),(1690,4686026979260921790480),(1691,14647169698224553762867),(1692,572008833883758630),(1693,51682885673030),(1694,22971287808256118655918084),(1695,101167217811613),(1696,77378373727311667429384349),(1697,887268507200036962),(1698,240189082819596848264777154576),(1699,815240603264786564),(1700,963840145755906070),(1701,563003286043729945),(1702,1044936279761002629),(1703,1144037463540572214),(1704,563005482315579421),(1705,486445941139087396),(1706,16019964363487499526471684),(1707,218256615178265),(1708,972894631594459229),(1709,842269349196890252),(1710,32040113293503725050454064),(1711,869299194036617249),(1712,1783494180103602273),(1713,8389353501),(1714,8389402715),(1715,65289853441461269392728214),(1716,1769961385082691605),(1717,4401745925859198169774116278796428),(1718,463922444504735766),(1719,12148121753),(1720,37782510824076075449327632),(1721,8389484589),(1722,1992455546986249207812),(1723,16019964413030944053862416),(1724,53332622319625),(1725,106114550341789),(1726,3726634162791054221341),(1727,91882088771732427979923472),(1728,14647169687227289714692),(1729,468429891147571236),(1730,3557007379),(1731,14648484764707834863645),(1732,454910296507981844),(1733,454910296507981853),(1734,1040435979809603737),(1735,89070710702217),(1736,468430992672432175),(1737,14610114074992051470352),(1738,162181052350480),(1739,14610258206123582955552),(1740,11953981098307493601284),(1741,15638241382),(1742,7969817686545936883848),(1743,311979932621640293555389054985),(1744,53332018634781),(1745,25390246441303525124358148),(1746,68726255165485),(1747,563003283292266521),(1748,20771398479259925646250345901578297373),(1749,64382716314359581811826824),(1750,572010485097168925),(1751,55529028624429),(1752,3984965149813551734804),(1753,563007134804385837),(1754,8389484645),(1755,563009333223923732),(1756,119311374540937),(1757,15369281682),(1758,954846687443263509),(1759,68916741670855888258367620),(1760,38386973823956482095751213),(1761,7969822190145161576581),(1763,8117526769666905841817),(1764,74357719596934553291792550),(1765,314467298934483055615354003492),(1766,29016618026728600356749336),(1767,572024229395415071),(1768,118479416344720865891827728),(1769,9445602263284059660464),(1771,66498890031626628634001540),(1772,70126220906306276716781701),(1773,7121298997547969659037),(1774,65289041744179733653012613),(1775,140754468946013),(1776,105011884277854),(1777,117110337872037),(1778,1062977070777917636),(1780,572024229798092847),(1781,9076838516946374115478),(1782,1112518865903722660),(1783,1022438075987951764),(1784,1044961021926809733),(1785,1107989974287311011),(1786,9076843046384524533910),(1787,1148519072331612335),(1788,9298212976966775767068),(1789,69827377872990),(1790,9076626847213796245663),(1791,572010484829044798),(1792,1783494180103561313),(1793,8117409651884117090444),(1794,6789226074625692434568),(1795,436899746289295377),(1796,999917328065290387),(1797,564567156693471053444235296900),(1798,1153027620231119005),(1799,8560158546095391252613),(1800,1153060608667132061),(1801,8117553783565471350924),(1803,64986884076261718724296848),(1804,1153060609606901989),(1805,9335115476717469466757),(1806,959355791609077892),(1807,117108861280405),(1808,1062978720045375689),(1809,57430765657770610398552216),(1810,9076667381809868628134),(1811,9335083922380335382668),(1812,127008962560183),(1813,70729281750958603316322466),(1814,8389492819),(1815,3579060193705750372372),(1816,8449581680390569533588),(1818,828761849185116293),(1819,463926292661215268),(1820,7969822186296669536289),(1821,14610258191279907536926),(1822,66497819940299978696794260),(1823,9113547359157130338436),(1824,139104126533676),(1825,139104127500461),(1826,139104127500332),(1827,68726725288013),(1828,1153060609606770845),(1829,140754468692125),(1830,8117288054694178070661),(1831,8117436673481881297029),(1832,101167217672325),(1833,9224358429639325401245),(1834,986392784549593245),(1835,6899875013320668119180),(1836,9224430488882630770863),(1837,69827176415279),(1838,1062946280693801093),(1839,55528894341140),(1840,486444290798067732),(1841,129205166956698),(1842,1787958192547143717),(1844,1153060607928541310),(1845,869297544165146778),(1846,50583239335955),(1847,414377900465627161),(1848,71335072952453210844725380),(1849,1139536614571860141),(1850,218256615178269),(1851,102816686710932),(1852,571992890495377446),(1853,66498447125092136012382340),(1854,140754468946125),(1856,1067443828376248418),(1857,35738087776304),(1858,15905841277),(1859,842268249014116476),(1860,14499523677043374071812),(1862,262470491963639807555798409246),(1863,671105071203450965),(1864,828761848245624985),(1865,37782510824076075449327661),(1866,247725469846380563),(1867,102816619602093),(1868,990909029164417107),(1869,3984965149813551734820),(1870,5213198302540543169055996649881747),(1871,9076798001594171441305),(1872,12819112001),(1876,14610393316861317472301),(1877,572010483352559669),(1878,32039854998554295396581406),(1879,3579051192005664382998),(1880,572010483352526877),(1881,436884901942714397),(1882,102816485318804),(1883,140754468831419),(1885,74355727132375418844422291),(1888,68727664795739),(1891,117112149655684),(1892,139104060407995),(1893,534944485780996487009850395247874056331280),(1895,7121298997547969519769),(1896,7121298996998213705881),(1897,8117526774611486810245),(1899,13904085938255664949362692),(1900,463922444504809545),(1901,58337054090500026745225269),(1902,33249297426094276479590409),(1903,1842001386934575125),(1904,869299193298264217),(1906,855785096551391255),(1907,1026932878649893029),(1908,125907034890421),(1909,3726625153942532038681),(1911,109958075703367),(1912,53332622811168),(1913,8449599696438547783828),(1914,9372085529907583221952),(1915,130300450209836),(1917,8302034752697527656605),(1918,1031445275377049801),(1919,15089675361768039424004),(1920,77682560577619534917410966),(1921,990910679573217413),(1922,20771398479259925572296731472255139844),(1923,544758907138806078456575311908),(1924,972894631258988677),(1925,56220954281838906400981132),(1926,9445881521098324631615),(1929,155996465025001866579073433604),(1930,81915763957782),(1931,77380661420849021799080155),(1932,9335047913369357680668),(1933,1153060607123234942),(1934,8117540287063193190533),(1935,141304358772860),(1936,959377234770280594),(1937,9224480048271284650147),(1938,9408979025750845300893),(1939,1053968221517553861),(1940,101553347939368097936900112),(1941,1139539363417989324),(1942,9408947465916823945366),(1943,15302459497),(1944,75566940564456010818404535),(1945,9408947492308190380210),(1946,8117436682828334137484),(1947,9335110973118714773668),(1949,905319193217540233),(1950,619044377030187124733630783666),(1951,3579091724402914754577),(1952,9298023774103567769664),(1953,9408947463717465038992),(1954,9408970009756571443397),(1955,77078097838972648086167718),(1958,118211661283460),(1960,7231902889800170152069),(1961,12818325536),(1962,106114550341785),(1964,1148522371134759059),(1965,609136625549209801691749359752),(1966,460565986559529553624057397393),(1967,9076838521894176432281),(1968,1040435979809398934),(1969,9334975827192111595665),(1970,64987621946024667173355673),(1972,4990007616977998522929362049876104),(1973,14499595734637613301764),(1974,959366237305086098),(1977,95668317429913),(1979,729669461565677714),(1980,38387896255756103330775116),(1981,71637488915331101794599060),(1982,9297969730908039323700),(1983,436900847075991583),(1985,9334975827192111595653),(1986,5152341173534742342002605238239382),(1988,779211806514233485),(1990,9372085537604164616384),(1991,572010483352559645),(1993,9297861644516982431772),(1995,84022336950295508084260887),(1997,76776124606957526195896493),(1998,572010484829167686),(1999,69825498456095),(2000,64382716224268346938425477),(2001,14499618276828831719456),(2002,1783461189653897245),(2004,8523301086194496446517),(2007,99516675203221),(2008,76170148757840258224627774),(2009,76170222797018134007783446),(2010,815246651384152210),(2012,35737148063761),(2013,9372085535954897174720),(2014,7896161325635206914134),(2016,6899798442230055862412),(2017,314473646016451012196487979058),(2018,262470491963590270157846675479),(2020,9298113862041047146580),(2022,83019436843093),(2023,436901396898914366),(2029,77380587633857330576580786),(2030,9372085523310244790459),(2034,9372085537604164386909),(2038,3579091739247999885385),(2041,963886882651070610),(2042,423386199232077855),(2044,8338730053320861573163),(2045,842268248611373188),(2046,116004785676358),(2047,64684394110188565561876533),(2048,55617339782617703566205001),(2049,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1662489,get4 s1662489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1662489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324373859519b5 0x3a6c331851d01b6 0x8ec3568449130a 0x159c4848087121e) (w 0x2ebc3438910810f 0x13c62f48a290f42 0xfc447a89151389 0x3e7435a84f107d6)) (q (w 0x17a4554811917b6 0x13c43438a849223 0x13c62f48a290f42 0x199423d86df19f9) (w 0x165428f8cdb13e2 0x13c41f889c50b42 0x243c11d836501b6 0x2aa408c81171222))) (q (q (w 0x121c2f48bdb1f3a 0x37040438571121a 0x353c19d8137118a 0x8cc11c87ea810f) (w 0x34044c98b65014e 0x242c45d83e306c6 0x353c19d8137010e 0x1094528861c810f)) (q (w 0x3a2413386c703ce 0x6d408e87f30fee 0x36c0648ef50b26 0x34041f1833b06ca) (w 0x20243fb49119cf2 0x36c064811d0486 0x244410983631a16 0xb3419d86550dee)))) (q (q (q (w 0x2e02404ce791a02 0x9a423e87cd155e 0x1fd43e1883d04ce 0x20f608e87f30fee) (w 0x1d6c193882718cd 0x7540da8ced084a 0x20f403b80750bda 0x944152482787c6)) (q (w 0x55c54d8148907b 0x3402282511236 0x227c47b8e87037a 0x202c12149118eee) (w 0x84c41380050d5a 0x3a1c0de800c922b 0x8fc2058b27150b 0x2a6e1af8777001e))) (q (q (w 0x2c9c7438f510019 0x149422184490816 0x245405280c90a0a 0x3404166835f026e) (w 0x3dda48ac2311cf2 0x23dc4888e87037a 0x2a6c48a889f1d56 0x424132880916ca)) (q (w 0x4dc6d08d011cf2 0x353c0438777009a 0x2cea47bc5670a7e 0x55c0a4846d0652) (w 0x20242f48a488293 0x13140ab827e88db 0x2bbc253845d054e 0x341288065006a))))) (q (q (q (q (w 0x3ef47ff8e87037a 0x129e028835f0eee 0x20e44af81e71579 0x36c253891190e6) (w 0xf8c243833b017e 0x2dc248ace7904ca 0x3ef47ff84a71d0e 0x2444253c35f0eee)) (q (w 0x11b448a89851536 0x13409b8e7904ca 0x353c1f1833b010e 0x11b647b8571090e) (w 0x112428e863b0cc5 0x22744b0890f0d5a 0xd9406c80db0192 0x212c3dd8eb68c77))) (q (q (w 0x1bdc4b0889d01b2 0x37443ad8c669097 0x47403b8075036a 0x25dc3e487c30fee) (w 0x24460648ce091ef 0x19448ac9fb05e9 0x6f4354800d0db6 0xfc447a826f1d0e)) (q (w 0x204c42d8a9d0702 0x2274488800511ee 0x112458c8237047e 0x18ec118884b121e) (w 0x4dc29f85671212 0xb3419d8777009a 0x5d422e84c48c77 0x194534803515de)))) (q (q (q (w 0x6f4006825101da 0x271447a85931d0e 0x13c408c83eb07e2 0x2f6c7ce8aa9113a) (w 0x15c448680510bd2 0x13409b846d0c76 0x11b60438d4f0eee 0x19401a81491235)) (q (w 0x9fa0a4c251008a 0x117443984c5039a 0x2bbc0a48567094e 0x944032825f006a) (w 0x6f45b8800d008a 0x42413288a11d0e 0x23e46808e791326 0x11b448583e31d56))) (q (q (w 0x353c3bb804d010e 0x2334337800c810f 0x9fe12b82590492 0x234405f83b106dd) (w 0x3e342c980010a46 0x2332236c1370ed6 0xc1c13f846d141a 0xd1454f879d0bda)) (q (w 0xdfc19c87230e52 0xf8c29f8a9d0706 0xc1c00e8a1e84ff 0x1fdc3f386c701ba) (w 0x376053811d0fe6 0x1e743fb83070d8d 0x374291872118ba 0x109419288b881bb)))))) (q (q (q (q (q (w 0x23da236c1e71c0e 0xd1c2908523003a 0x3741be8729068a 0x11b61f181b508da) (w 0x3bd4253c76918e5 0x9fc23685931f1a 0x9fe29f81370306 0x225a0eec3b103b9)) (q (w 0x3ebc1ba446d9326 0x95c1d884f19422 0x9fe1f1827f08da 0x234446c86ad1711) (w 0x1f9e1d88d308c77 0x2ab42d082d71ab9 0x1ab400084490cbe 0x22c446888d90c76))) (q (q (w 0x17b42f383450e4e 0x1c8c3ce8307153e 0x1f9c1f1838306fe 0xf8c09b837f0672) (w 0x141405385248c77 0x250c11a823d11ee 0x22c446888d90892 0xdd412a89ce9097)) (q (w 0x1f9e07783b10fce 0xf8c09b863b1096 0x351c1b7463b8a7e 0x28442788255139e) (w 0x11b4425c3b109e3 0x159c1f1827f0c76 0xdf213fcd4f010e 0x3e743d08a9f0d0e)))) (q (q (q (w 0x11b61f185e91072 0x23543f389931145 0x15c424383e308da 0x9fe6a7808704fe) (w 0x1fa231dc7771509 0x3194633849d155e 0x84c1838aad0002 0x2eec63f8ced0f3a)) (q (w 0x1ab422483e30ebe 0x246c0a781488003 0x233431d804501da 0x11244a182310002) (w 0x13409b896111b2 0x14fc6a783e304fe 0x62b3808711a2 0x275c2128c050c39))) (q (q (w 0x444b81df0b4a 0xf8c13f82cd010e 0x613f8d6f1a9e 0x121c2368d6f11a9) (w 0x353c04380010ae2 0x13c4467400184fe 0x21c000814993e6 0x442588d28003)) (q (w 0x1a840834001810e 0x8fc413408787c6 0x22e435689111286 0x21c31288c111b6) (w 0x21e1f18e791a02 0x341a083c6b51315 0x2e8c79f427f81b6 0x3284627872b03ce))))) (q (q (q (q (w 0x23dc0648505022a 0x1a9c31c826904fe 0x22d43b58aab1186 0x41c31288c11d56) (w 0x4dc043848700a2 0xf8c73c833b0002 0x14fc6a78d010212 0x36c54d8984810f)) (q (w 0x1094048861c820f 0x99c363811583ce 0x6d408e88f70fee 0xf8c73c8d0118b2) (w 0x1cdc3a88bc2836b 0x6d42c98fbb1f1a 0x4dc0438809020e 0x353c1f18001009a))) (q (q (w 0xc1c48b40878a7e 0x1e840f3847704cf 0x21cc236895f1f3a 0x2cea312c3e30bd2) (w 0x5d421284c50642 0x56c57781a3039a 0x11412880650b26 0x41c5b8800d036a)) (q (w 0x3ef474381bd1012 0x1a843128fff117a 0x340473c8109010e 0x43bb804d026e) (w 0x472043cd4f07c6 0x342c19283230fca 0xbec52841078842 0x6f62f68f7e823b)))) (q (q (q (w 0x3761be80dd06fd 0xf8c2f486251a71 0x109408e861c8bdb 0x6f41be80dd03be) (w 0x237208ec3e3022a 0x36c0da4087810e 0x6d62f6833b06c6 0x6f408a899301b9)) (q (w 0x21a06ec3e30bda 0x84c13740879096 0x6f6356851c822b 0x244a312c6a71699) (w 0xc8472b4087810e 0x7340f684250102 0x19450b815b03db 0x345b8804504a2))) (q (q (w 0x29c1b1463b9d0e 0x19bc31d88bb020e 0x34044c981091142 0x234c19d8eab11f2) (w 0x248c1f18777026e 0x1a1c13341079096 0x79c73c8dff0f42 0x234c42d88730232)) (q (w 0x242c08385e907c6 0x212c6a78001010e 0x5d42e18a688003 0x41e1288586810f) (w 0x2412133c66f1ff5 0x1a84463463b9d56 0x18ea337c3e30e0a 0x41c133463b8e0a))))))) (q (q (q (q (q (q (w 0x41e7c9866f0c76 0x15c4243846d1269 0x9446b5810688db 0x99c02280ed00ca) (w 0x3e4c337846d0c76 0x1f961d88f7c820f 0x1c144908dcb128d 0x3df412b823107c6)) (q (w 0x3df43f280ef06ea 0x2c4c45347e79f26 0x22b444f824d0b46 0x38c07780f3001a) (w 0x3df41278375017e 0x209e1278e909013 0x209a41cc5670fcd 0x20e423648278762))) (q (q (w 0x2452083c7d1020e 0x3d02236c06504a2 0xf8c2114107820e 0x3ac45fd81488fa3) (w 0x32083c10714ce 0x91c12a8149824a 0x22b4077837502be 0x1f9402887051073)) (q (w 0x19be33787e71efa 0x94450b81ed0b0d 0x42402280ed00ca 0x3ec431d8d0104ce) (w 0x1ca408e41ed87c6 0x2fc41c8b690b46 0x93c404837500a2 0xb340f68f7d0762)))) (q (q (q (w 0x14fc3fc81370cde 0x4742f68934823b 0x41c3fc8eb10ff2 0x41e000804d1e82) (w 0x239c4858c691259 0x60268001020e 0x35426782d500b5 0x1f6c0b481890316)) (q (w 0x39d436387df0ffe 0x13630e8d970122 0x1f843e68d871ce9 0x2d94053840c80b7) (w 0xd8c73c8d011326 0x146409b83e30676 0x1312083cd4f0002 0x1da43b3811d984a))) (q (q (w 0x6264ef87910e6e 0xdd2083c10711b9 0x41c1d880f71bc6 0xcc403640018002) (w 0x1bcc15d8aef05de 0x41e4d388b680db 0x19e2000c0011225 0xc1c69a41ed8d62)) (q (w 0xb562878d2884cf 0xaaa206c6491e6d 0x38c1b844cf92f2 0x27fc66145ed86a2) (w 0x6000893c8c77 0x28a417d808d1dad 0x3442337c4210846 0x3d450347e58466))))) (q (q (q (q (w 0x216c053866e8fcf 0x11ac057466f8036 0x3a346ae40af808a 0x27e23ffcd0b1ae6) (w 0x202639b87750ee6 0x1e7a000c00112a1 0x2fda41cc75d0bce 0x131400686f30576)) (q (w 0x1dac2eb85c3182a 0x692439c7771d0e 0x3e3244ecc031f12 0x944cb489f90e6) (w 0xf2c262800d0df6 0x1ddc74389691a0a 0x1dac5498a870102 0x3e6c262402586a6))) (q (q (w 0x1dac4b483cd02ea 0x32346bc48a786a6 0x1f543f9803f00ea 0x3bac58384510f86) (w 0x22de394833f0682 0x122c30d8f9d18ed 0x1fcc4198455091e 0x2c1c00b87c3175a)) (q (w 0x122e394833f0682 0x1a8245cc5931fb9 0x227c43e46a19d52 0x1dac1b08c290d42) (w 0x34c06d8eab1106 0x1a8244fc001173a 0x229a350c233131e 0x2a4c543889d1d42)))) (q (q (q (w 0x1ddc743876b06a6 0x6d4440487390e6 0x227c350887d10e6 0x2fc06980db1106) (w 0x47558b9d18b2 0x22ec6bb8d56836b 0xd4c1e68175004a 0x365c04884eb11ce)) (q (w 0xf541f183e50642 0x266c3b584270c3a 0x6d444488f903ca 0x960008eab1f3e) (w 0x6d66d08c011739 0x109c6d683e50099 0x22840f2899b1b0a 0x3aac01281b51112))) (q (q (w 0x220a012c0011f3e 0x6d60008eab1172 0x3abc1f188b70915 0x7945ba899b18b6) (w 0x6d62d081b50917 0x254c3f98c8d0281 0x33c63a87c30112 0xda46ab833f0682)) (q (w 0x1a861f181e506c2 0x1fce04480151aa9 0x6d47558fdd11f1 0x323a012c0250b26) (w 0x2e720dac7210eb6 0x34c42088fd1172 0x4012888d124a 0x21ce3828892804b)))))) (q (q (q (q (q (w 0x34c24585a11739 0x35cc121448b90e6 0x30a45d68845100e 0x2c1c55a801f0cba) (w 0xd042cd85ad06d2 0xd8c2ef8729067e 0x122c446893f01a6 0x2a4a245c0250002)) (q (w 0xadc5de80810eea 0x22ec1778af7132e 0x1a8436d82d70462 0xd4c7cf899b156a) (w 0x3aac3fc832111f2 0x79463484271f92 0x122c4448925125a 0x1e3a012c001004a))) (q (q (w 0x177e2eb848b8df6 0x176a350c44f0a4d 0xaec17747f9980e 0x399457248078de6) (w 0x39f43fc487d98b6 0x14140b347f98f1a 0x166c65a45058a06 0x229244ecbc506c6)) (q (w 0x35cc44e489f99c6 0x229e6bc8140913b 0x1e3245bcd731d19 0x1f6442848b98ed6) (w 0x329c24784f3007e 0x149c30e81430116 0x1f6637a878e807f 0x2202012c0251225)))) (q (q (q (w 0xdcc1d1833901ba 0x224243fc87f06ea 0x9446e48c38002 0x233e4cd88c2918f) (w 0xf9c468c971084d 0x109a46ac1e507ca 0x79430e88d50122 0xd2c1d1896e91ab)) (q (w 0x230c46a88ce91b7 0x1e343b58c4c91ab 0x1274355847c91ef 0x1eec47b447d892e) (w 0x233c1ee88d50b26 0x1ca4138821c892f 0x123424985210d12 0xac432184f3091e))) (q (q (w 0x13b44d942b198be 0x203c3cc861d0562 0x3440a087e910a2 0x1fd408f8b1b1ad2) (w 0x18642f483e318ea 0xf9c1f287e11cda 0x233c0f28fb903ca 0xdba08fc4971186)) (q (w 0x1cbc158c34b0746 0x460088d3c891b 0x23561a583a314c5 0x1e3c15686db05bd) (w 0x24263b5834d0796 0x2fc0688059091a 0x235444d448d87aa 0x4448489158e5e))))) (q (q (q (q (w 0x1f7c3ed848d0286 0xf540f28cb9064a 0x164c1f283e707ba 0x125c08f85a10b4a) (w 0x4646788c3118e 0x3ed208fc3a31975 0x334c2e18373182a 0x1dac15c8f8d0bbe)) (q (w 0xa92246c34d114a 0x15742ba84a10946 0x125e399873f1686 0x2fc0a18aaf10a9) (w 0x1094190849706e6 0x21645b344258bc6 0x2844669836e892f 0x23aa250c34b0746))) (q (q (w 0xc1c4c844a38fa2 0xe0c39183450f3a 0x344062813906fe 0x328413387a090b3) (w 0x1c8c39081b506fa 0xdf43948c8e836b 0x99e42a83070e16 0x21640da879d0f3e)) (q (w 0xf8c25181e103a6 0x231c3bb84a111d6 0x218a385c0111186 0x2abc3ce85f3060e) (w 0xf8c0878ced06fa 0x1ca428188db11d6 0x164c2918b671662 0x33409f81431f1a)))) (q (q (q (w 0x31ec47e876b03ae 0xdb405989668be7 0x288447583a31cee 0xd3421183d507c6) (w 0x1c2c0eb8c7b11fa 0x4600888c3118e 0x1dea385c5d70fb1 0x266c439477b8dba)) (q (w 0x3405f8e508fb3 0x37cc084812f1636 0xe8c1a5874d0732 0x38fc017836e90b3) (w 0x42452a839916da 0x216449c8fb30bd2 0x23c4482834b0746 0xf8c1ee88730e0a))) (q (q (w 0x447be87d907aa 0x107428c8001004a 0x1b1421847d98f26 0x21ce1d1872e90b3) (w 0x8c44de8a270e5d 0x41d188808e5f 0xe8c47848a5883a 0x3f940f2803e9187)) (q (w 0xdcc05f8143002a 0x22940f288c30ed6 0x1cbc1f18231069a 0x10743c987d90e0a) (w 0x1cbe3ec872f10e6 0x372439c2131775 0x1e7a06ec5230e52 0x3f74441875f1f9e)))))))) (q (q (q (q (q (q (q (w 0xe8c44080dd0b26 0x146401280bf14c2 0x1c14449899310f6 0x10743c980010e5e) (w 0x164c39c8f8c81bb 0x224c06e887f06e6 0x107428c80250002 0x1c143ec82310f26)) (q (w 0x1b0e361843081bb 0x376397899b01b9 0x1e4c20e8519118d 0x7843f040dd81ba) (w 0x23f474b88ea8e0b 0x2e42397c3dd07c6 0x227c12782b919a6 0x9446b88bf19c6))) (q (q (w 0x3743c9841d0a32 0x23417f89708fb3 0x23f464d84210846 0x1cbc3a9879d0fb2) (w 0x235c45f8001111a 0x1e4c20e8519004a 0x78442a47d981ba 0x24c412084250036)) (q (w 0x42c1328213060e 0x1e743cf8b590212 0xd0c54e8bbb07d2 0x23ac24688fd0ebe) (w 0x24fc00888db0be6 0x22fc127872f0fb2 0x9446b8001111a 0x3743c9841d0a32)))) (q (q (q (w 0x109667184a08483 0x24fc00882311379 0x23f447583a3084a 0x9446b83dd07c6) (w 0x3743c9841d0a32 0xc8c0e988b6884b 0x16b42cd84210846 0x1074000888d1792)) (q (w 0x109412080dd0f26 0x17ce6368422891b 0x6d467682670f39 0x23ac25181d303c2) (w 0x26f41b983a3017e 0x8c42f98183069a 0x235c246893f0022 0x22342128519004a))) (q (q (w 0x37420e87930002 0xd0c1678e82836b 0x6d425088fd11d6 0x24fc00885f30306) (w 0x22341208425091a 0x146401288d70002 0x4606e8793083a 0x1a3a012c74b1669)) (q (w 0x400435584770f32 0x11dc3cc8d2e81bb 0x3b620dad0010d56 0x1e5434442418a02) (w 0x2a645188fae84cf 0xd2c2b2874d0256 0x244044849a859f 0x12360ed8bc6884b))))) (q (q (q (q (w 0x3cea24dc2571379 0x26ec0ae8163024e 0x17c47cb44a18ade 0xddc3f7872b179e) (w 0x99c3f744a38a02 0x204413642678e3e 0x31846f4833f0fee 0x14041bb872b0946)) (q (w 0x58a251c63908ee 0x5ac05e45f38096 0x17340d2412d825a 0x1a3e017800c82d7) (w 0xdb41b78a65049a 0x6a4337424d869a 0x1e565fc8c148e5f 0x1e522dec5bd0b9a))) (q (q (w 0x1ac0308a4b0eea 0x5c42de8e03033e 0x39c5c8825b001a 0x1f6600f8c288b7b) (w 0x9ba3f7c2b91c79 0xae42de47f78436 0xd6c49445bd869a 0x21fe0e98ccc9023)) (q (w 0x1e520d6c1ad1839 0x1e42440ce0300d6 0x1c12446c5cb0df6 0x1d34575470583a6) (w 0xf742de8902913f 0x231e2de88c4914b 0x2c22467c5931641 0x1c8424b49098b9a)))) (q (q (q (w 0xe5a24bc75b0eba 0x9344a249178e96 0x22ac45288c5147a 0x240c47783a319c6) (w 0x93600883dd07c6 0x17c417f88b712e5 0x2ec43ce84210846 0x2f242cd85ad0ea6)) (q (w 0x108417f8c408be3 0x1e7400886110be2 0x93612685f18ea6 0xf8c4818b0311dd) (w 0x2aa2452c3d507ba 0x1e663cc86bb1f8a 0x247c0da8ee501b9 0x1e6c2f186310ade))) (q (q (w 0xeac012894b0f32 0x240c477893706a6 0xf741f183e7114a 0x1e4c20e87b907aa) (w 0x166c2d68593156a 0x7f412688dd1792 0x26fc45580111122 0x1efa06ec5f10ea6)) (q (w 0x2c1c32e801f113a 0x1ca419f834106d2 0x16b406e80d306c6 0x93446e8ab51792) (w 0x26243978b6481bb 0x233a0dacd010846 0x19401a81a50886 0x37606e894e849b)))))) (q (q (q (q (q (w 0x17c673a87d906c5 0x20456f858b0bb9 0x12846ce80b302fa 0x1dac54383cd1376) (w 0x128602883ab06a6 0xd8a098c1310101 0x18c606485dd8682 0x3cba397c04b0541)) (q (w 0xeac35289571752 0x1e6e27089c88f33 0x3bda3dcc3af1d21 0x1d1c53548cf8caa) (w 0x24863a38f2c9237 0x156a3b7c7450edd 0x170c739455b840a 0x24963a38a2a9247))) (q (q (w 0x349a494c3b11c69 0xd4c54949358ada 0x7b632381ec9287 0x39c2096c3570259) (w 0x1acc6ec4947897e 0x25e63a58f5e92c3 0xc324c5c3a5144d 0x1ac46fa430d84b2)) (q (w 0x26ce2868d2a9323 0x89a4ddc74b1e61 0x1304036422786aa 0xb3e1d282ce80db) (w 0x1a5a4e4c3a71eb5 0x1d4c24b46978e8e 0x13617e804c892f 0x273e26c84db0f21)))) (q (q (q (w 0x3d0a4f9c7651e49 0x1d2c4c849f98e8e 0xb4e3ac82d29323 0x22da4e4c74b1391) (w 0x8e43f248b78646 0x108404681ac8fcb 0x27fc1c841ad8846 0x6bc54f837e8723)) (q (w 0x1c8c1bf41af8362 0x106a4ffc1a91912 0x2ec7f9441b825e 0x287e1d18a8a941b) (w 0x284401780b30019 0x28841d1836d06de 0x8b43294a27869a 0x4bc3474a2b8dae))) (q (q (w 0x287c1b6836f1422 0x1d2c6f54a498746 0x173c0cf4a518746 0xdcc4b3889902e2) (w 0x295673b83a3069a 0xe7a48ac3dd1229 0x1caa530c74b04fa 0x159454c4a6798ba)) (q (w 0x1440228dbe94d3 0x174c2e0879494d7 0x11dc13384a2950b 0x128e119897c84cf) (w 0x14f2545c0330019 0x3c9a549c46b01ea 0x3d478e4a9b8222 0x2abe3b58c929557))))) (q (q (q (q (w 0x1f9e51987e719dd 0x151a55ec45f0d6a 0x1522575c5790a0e 0x27844554b078a0e) (w 0x3c0c70e4b0991ba 0x2c9e7818dd69627 0x2cd63af8cc91539 0x692589cb130a6d)) (q (w 0x18fc3444b4381f6 0x1dd4793463f8d76 0x1f7c42684f48d13 0x2da63cd853a969b) (w 0x2e4a5b6c7731859 0x22725c0c6e90dc2 0x22760698aa50896 0x2a961a982571671))) (q (q (w 0x26c259ccde912e1 0x15e466e4b89869a 0x2e8e55a8bc909aa 0xda25d4cd03073d) (w 0xd6c0064baf8462 0x2c9a5decc8713a6 0x1e725e3c73b0c9e 0x11642624bf78e12)) (q (w 0x3492600c53517f3 0x9a45b14c058bd2 0x9a61be837f04d6 0x9ae1a583a51621) (w 0x1a9c3568d8d1239 0x2dc43f7491d86a6 0x32447bc4c158572 0x3744954c2d8fda)))) (q (q (q (w 0x400888889883 0x240a626c793083a 0x362c46e4c4f944e 0x99c4a54c59923e) (w 0xeac5818025126e 0x247648e8353123e 0x2a4462ecf770fdd 0x22ac46281fd1a0a)) (q (w 0xf5448e88dc98bf 0xf7462788dc923b 0x12844624c6187aa 0x60c2b783690476) (w 0x12861ea8c6101b2 0x31d402a832505b1 0x2fc06d898f034a 0xd841b48631067e))) (q (q (w 0xf2c62f82ad0476 0xf5445581fd0b9e 0x128446e83530ed6 0x31044488c4f123a) (w 0x251462683d507ba 0xf8c47783dd1206 0xf3c0f540559256 0x23464482d9864e)) (q (w 0x1e74210842305fe 0x1aa416b8e36879f 0x1c8c59c894a8943 0x76c0e88fa90476) (w 0x108c62c836906c6 0x1aa646e80d90842 0x2c745188dc31e99 0x24dc3a685650256))))))) (q (q (q (q (q (q (w 0x313448f848304ce 0x99e353867f0756 0x2aa424b8bf7191d 0x4ac05f89370a02) (w 0x14452781630212 0xeac30882670ade 0x99e62688ab03fa 0x20740f58077064d)) (q (w 0x8fc11d8bad1006 0x108c6c1808d046e 0x3cbc48f84490842 0x99c4a586311f52) (w 0x18444f588dd0d52 0x313406e88910eee 0x614590407780aa 0x329a0c2c449162a))) (q (q (w 0x12545538b4d01ae 0xc8c7d289ab0fae 0x76c22486ad0942 0x3641b440d783a2) (w 0x23bc03b894483d7 0x7445e8897080ef 0x99e210842303b6 0x1e7464482ff05b1)) (q (w 0x26f448142d9811a 0x4240718a9d12ce 0x15bc028816102c6 0xec425081cd123e) (w 0x6d446e84210846 0x108c0c280d6836b 0x25540b140d78842 0x108c19081cd0556)))) (q (q (q (w 0x1acc2b783b10842 0x2fec46e418580a2 0x35c48f81850943 0x313430881b51296) (w 0x35e02a80771122 0x35c4628d6f0941 0x373206bc0771122 0x18440c2c42313fe)) (q (w 0x35c03b8055189a 0x1c8c5d58c1c836b 0x108c04682d913fe 0x313430881b50842) (w 0x15606b807700aa 0x299a03bc2b918b9 0x2a745dd879d0d0a 0xc8c0e88fa50fea))) (q (q (w 0xd0c3af84210846 0x24ac02a894481af 0x6d62ec898e80ab 0xb6606d823906d1) (w 0x17c45514685836a 0x395426245f181b2 0x173c354c70b18fa 0x240c3b583531156)) (q (w 0xf541ee83e311de 0x24dc1a98a688feb 0x125c5548903017e 0xeac3cf81a90ebe) (w 0xc8c47781ad1b9a 0x1fd42108423030a 0x224402a8c4d0c22 0x173c557418581ba))))) (q (q (q (q (w 0x1d7c45588c51206 0x313430887f5079e 0x6160c280dd00aa 0x36425a84431409) (w 0x289c01288dd090a 0x23bc49b83ab06a6 0x1441ea83e3114a 0xf3e1d8849a835b)) (q (w 0x74419185f10f99 0x76e211842103b6 0x19244c1449b830a 0x39044628a451d92) (w 0x6b41e788dd0936 0x61435a856f0caa 0x2244626805501ba 0x95c1d884ce835b))) (q (q (w 0x14435a81db11ba 0x2c1446e41db87ba 0x240c0ed88c51ade 0x6144488055035a) (w 0x1c24136868a835b 0x252c40986ab1bd2 0x1c9c19f81ed000a 0x2114221844b0e46)) (q (w 0xd8c2d7859d0462 0x2fec0f585f11546 0x76e06c8b9f1b0a 0x30fc225cd8f0555) (w 0x17bc05f8ca08937 0xd2c49b83710a02 0x35c38488ef059e 0x17b424d86b11296)))) (q (q (q (w 0x1e7424683210646 0xf743af84210f3e 0xec41e788c51206 0x76c46e82571ade) (w 0x224462681ad123e 0x35e0c2805501ba 0x39720c2c5cf1d91 0x22aa0d6c00d14da)) (q (w 0xb941b94185830a 0x1ac0308b5a83b7 0x25c2167c1a3033e 0x76c1e442e58112) (w 0xc1c3ce41db869a 0x1236139822e879f 0x16f41f182671155 0x99e16688db11de))) (q (q (w 0xf541f18a2711dd 0x388a24dc1d70846 0x208c4778d030746 0xf541f18a210796) (w 0x1e7a267c34d0ed6 0xdfa24bc49710aa 0x4e46b48a55068a 0x74c3828497017e)) (q (w 0x108c191808d039a 0x173c76484cf0842 0x99c24d88ab118a 0x1ddc0088611026e) (w 0xf9c1f282e484cf 0x33421184270286 0x390c0c2449b83ae 0x134442b85b70aee)))))) (q (q (q (q (q (w 0x2e74551801f1852 0x23740698ae518b6 0x4430882cd0936 0x3ee20c2c2670eee) (w 0x231443e8c7510fe 0x61413383e511ba 0x133e19187cc8937 0x74c46e88c510fa)) (q (w 0x126c2108423011a 0x240a0c2c267030a 0x23ba133c18518f6 0x2fc09c82b1153a) (w 0x1d7c3ce82ff092e 0xbfe04687771206 0xabe1a482af1541 0x108c0e9861105fd))) (q (q (w 0x99c48a84210022 0x2fc1584011830a 0x240c42088dc84cf 0x198a008c1850022) (w 0x29dc44c418599b6 0xbbc1d181db056e 0x76e127837505ea 0x109a008c01101b9)) (q (w 0x7844f242f5916e 0x1f6457242f585ea 0x1de466d872a85ff 0x29dc45543498dd6) (w 0xf341e588c5056e 0x146c1a4877d0ea2 0x197410e43498106 0x1dfc3c1871f0dd6)))) (q (q (q (w 0xdec1a2834917a6 0x206c4bb83f7056a 0xf543f68b931052 0x31606880c5076e) (w 0xad64608aa51165 0x146c395837903b6 0x1df43bf86db0d7a 0x2fc1ea8db50eaa)) (q (w 0xd342d680c483b7 0x3121a4c08303b6 0xd245e9878309a6 0x2e1c04181db069a) (w 0x109c19080890282 0x23b2062c8d10022 0x76e1a68b291d2e 0x23140ed8db50fd9))) (q (q (w 0xad21a4c327103e 0x2e1c1a441db83b6 0x113c5e942b5817e 0x76c15a83498b5a) (w 0x2ca44a241db817e 0x109a15ac34d118a 0x31403a83e103b6 0x2a5c10e897c818b)) (q (w 0xb940a141db970e 0x31465880c5084e 0x36d41a489e4818b 0xbf4213421d970e) (w 0x26d2062c0c505cb 0x3141a4c9bf0e42 0xc942d689e4818b 0x1e0c26988b6892f))))) (q (q (q (q (w 0x2e1c6b9849717a6 0x8c41b9449787c2 0xd341e582ad05be 0x1de43e087db00b2) (w 0x2f3455288ee8937 0x16be552893a8b3b 0x1df22decaa51291 0x3446b9849b0b3a)) (q (w 0x4fc2d68b87017e 0x126e37285bc81a3 0x1d443b8877d11e6 0x2b740d980d08b7b) (w 0x3462de83b707aa 0x9c438884911db9 0x204c438883508aa 0x12f4422801303b6))) (q (q (w 0x6cc0a0813f1cda 0xb5c1688add17a6 0x1e0c38f86e90dca 0x2e1c6b980d10efe) (w 0x441928497076e 0x3161728427018a 0xfda068c6e90f05 0x1fb442e41db80ea)) (q (w 0x441f0882d0bea 0x3161a480c484e3 0x37ca172c6d51a05 0x6402c43498e8e) (w 0x315a02cc2dd05b6 0x131400685cd00d6 0x6840598cae85b7 0xae42e6806b0fde)))) (q (q (q (w 0x250446488af098a 0x1ae3b887730eea 0x2794068c5ad01a1 0xf7c16ecb871ae6) (w 0x124606281e103a6 0x2e4c3ee859d00b1 0x13142638b871ae6 0xab42ff87ad0daa)) (q (w 0x1d141a68e550796 0x345e58e4c892f 0x16ba2cec2c519a6 0x2e4c3ee80590dca) (w 0x23ac5c38d7301a2 0xf541e582ad092e 0x187c0d24497869a 0xf143d280f900ba))) (q (q (w 0x16be5e0800d0102 0x1d1c56e822705ee 0x125c474893116f2 0xedc09b8d0502da) (w 0xf541e583cd059a 0x73400888ab069a 0x7940f081d303ae 0x125e24880c5083e)) (q (w 0x2e4c3ee849b00b1 0x2e1c6b980d100b3 0xf2c156849711e6 0x75c1a683d50022) (w 0x1244062841f03c2 0x1d1c11385ae8923 0xf2c16681cd11de 0x341409b853f16f2))))))))) (q (q (q (q (q (q (q (q (w 0x125e1a683cd02da 0x2043a382270b39 0x34140b6849711d6 0xb340e687770a32) (w 0xd341e68b790796 0x75c45581370a7e 0x164479422783ca 0x7840eb8011044e)) (q (w 0xc040688d73170e 0x3441388add05ee 0x442488b871ae6 0x7840e983b707aa) (w 0x166062841f03ca 0x1f845c38d730fd9 0x131426385bd07be 0x4402c87730eea))) (q (q (w 0x16606281e103a6 0xb6c669821d0569 0x39541e582bb1522 0x22ac1a6806b1a0a) (w 0x7940f081d3118a 0xf7c00881cd03ae 0x89e02c80c507aa 0x23ac2628ce71211)) (q (w 0x131407c816a84e3 0x9c454a8061001a 0x341454883cb0576 0x5ae035834d1caa) (w 0x303c2c3809b132d 0x334c00681a504b6 0x9c454a806102d6 0x34144628a910576)))) (q (q (q (w 0x1ac1e587771caa 0x4428c88ab069a 0x89c0e681d703ca 0x1661ea80c500b2) (w 0xdd2035c96706e5 0x3e459f409b8746 0x3e62c589e8818b 0x23ba0b5c0591205)) (q (w 0xbd2113c16b07ae 0xe8c1cc42719ae6 0xb6e0738374856b 0x23141d18df3049e) (w 0x2e1c45588b705eb 0x1d1c66f877f0b5a 0xbd220fc4270eb2 0x1fa45c3877d1702))) (q (q (w 0x75c3ac87471156 0xf641ed841f03c2 0x5ae1ea822702d6 0x25c41ba808916f5) (w 0x232421383a3049e 0xe8c66b42278022 0x89c0f0821d1292 0x1dfc2d682711192)) (q (w 0x444838759170e 0xf6c1eb88f30696 0x440b5890707b2 0x348446e405980b2) (w 0x8765c3897c82d7 0x32c202cc05911b9 0x6dc7fa41ab8356 0xbd61a98a60844f))))) (q (q (q (q (w 0x20cc22a889d0485 0x19740028bad1016 0x2b94551877d003e 0x1c8c19f83410b5a) (w 0x1640698363178a 0x7142c5860a800b 0x90e008895080b3 0x107e3b287711209)) (q (w 0x107c78f8a7b126d 0x13cc2498db08923 0x213436f85f70c36 0x1f7c4f2897110be) (w 0x50c64080890d8e 0x124e0f28011084e 0x124c24bc5a10d41 0x126e7ac806a8927))) (q (q (w 0x5d47648493197d 0x3e8c45585930d72 0x217c2fb89d70c32 0x320404486c70fc2) (w 0x79421380110286 0x161e7ac89668927 0x2fc06683731156 0xd34510893d0926)) (q (w 0x23bc48183df07c2 0x14248894f11ba 0xd34524449387aa 0x124c46e89371206) (w 0x3c7c53d449387aa 0x16be002894e8b3b 0x3412a8f1506e1 0xe8c6f98109025e)))) (q (q (q (w 0x4be1a58745143e 0x23ba2deca7d1279 0x4be1ea83d7025e 0x2c0409781e50b79) (w 0x148a097c3d50022 0x4bc46e45bd8a06 0x39a2097c5af0926 0x4bc49b44938f5e)) (q (w 0x1e2c3648962825f 0x20b447745cd8f1a 0x2c041ea87a70bc6 0x164c59845ef8022) (w 0xf547ed89028be3 0xf5c39980111602 0x4458088ef12fe 0xc5c38c45ef8bde))) (q (q (w 0x275c44c461f8daa 0x4458088eb0b9a 0x1e9c3d285e3105a 0x1a860088b0107aa) (w 0x22642f185cd0f51 0x7946ef8c6b0c32 0x44580850111d6 0x1e2c41189628b9b)) (q (w 0x226a358c9030f1a 0x14643fc88fd18d6 0x1ac40088b010a02 0x1a8439985cd07ae) (w 0x4458083d50bde 0x2fc1a6849a8b9b 0x44c09f88ab1206 0x23bc0f28c6b07ae)))))) (q (q (q (q (q (w 0x126e28083d51952 0x17322f7c0bf1d69 0xd2c08f449b8936 0x99c58d411f8e8e) (w 0xf5424d893d023e 0x131208fc0110926 0x161473e878b0d92 0x22aa133c7a50f1a)) (q (w 0x124e2808ca918d6 0x178c7e6834b0569 0x2c041ea84930f4e 0x126c08f87470022) (w 0x47e09785af11ba 0x47a097cafd0f1d 0x1447882b59a42 0x24e41ea859c8927))) (q (q (w 0x367c5ba449b800a 0xcf417e81ab0b3b 0x7942d7c363084e 0x34c008849b127e) (w 0x126e1bb8005023e 0x1a2c120865b08a9 0x2aa408482f5129a 0x109c0f285b70af2)) (q (w 0xfdc184830505fa 0x2eb441588571066 0x2a8c650801f05fe 0xcfc1a0890515ca) (w 0xd8c5ce8727067a 0x89c1bb83d50022 0x47c06980050a02 0xbd624981830936)))) (q (q (q (w 0x272c19e82fd0b39 0x89c0eb801106c6 0x22b424d80d30a02 0x47c249837705ea) (w 0x267c20f42f5800a 0x47c069800505ea 0x34c00885ae85eb 0x265a15ac2b5023e)) (q (w 0xa1c14680811896 0xf340b6891b1242 0x24f2143c3cb0576 0x340a146c2b503ca) (w 0x2de4262839f111a 0x1e941e583cd0daa 0xcf43a388fb0bf6 0x34841b188e90672))) (q (q (w 0x4dc14687af14fa 0x2c0408f80d307aa 0x182a146c01105ea 0xb943d687a50f5e) (w 0x1d1c4a18e55050e 0x307c490827906a6 0xd8c19d88ee850f 0x107e08f80d305cb)) (q (w 0x1e9438c86d5183d 0xa1c63644938e8e 0x9f448184930f5e 0x15e45548109073e) (w 0x215c1fb85b705ee 0x2a8c65082ff1056 0xd8c19c833d173a 0x79420f83770e8e))))) (q (q (q (q (w 0x140411382b503ae 0x141ea828d0a7e 0xbd4580811f01a6 0x1e32002c2430022) (w 0x2e1c45b411f8be2 0x124449f422781a2 0x794462832305ba 0x108c21081d303c2)) (q (w 0x3140064287800a 0xd3468282871522 0xc8c4f242879156 0xa365c380d11ae6) (w 0x108c0f081d3118e 0x67215ac0050842 0x1844cb8cd312da 0x29fc45f82b9018a))) (q (q (w 0xd3428c82b5044e 0x108c0f281d3039a 0x253c00284210642 0x3c7c49f40c59156) (w 0xa1a0cec42303ca 0xbec4f240c5818a 0x16b4391875506fa 0x1e0c3be81d303c2)) (q (w 0x142118421170e 0xb7647786db056b 0x131426d84e30c65 0x17fc3d18efb0d92) (w 0x24fa17ac74512d6 0x22b449c82f51336 0xb76208800505ba 0xb740ce82b511dd)))) (q (q (q (w 0x240c14380c50db6 0x1dc448140c5800a 0xb4440b40c5818a 0x42c17d821b0d82) (w 0xeec2108b870efa 0xfa41bf837d077a 0x23bc1a18759000a 0x15f4291419d818a)) (q (w 0x1d8c1de81670a0a 0x78438287e90ff6 0x1084085813905f6 0xdfc1be83e90846) (w 0x6744788343000a 0xbec43140c5818a 0x44c41683830bea 0x74c0f081e511de))) (q (q (w 0x442118421170e 0x1c120b3c0c5000a 0x74c0f081e51d96 0x108c210834505f6) (w 0x145548b590706 0x3140b388f10226 0x89c46d8894818b 0x2354211842103a6)) (q (w 0x298a0b3c0c5000a 0xd2c0b388ad1186 0xe5a062c0c506ee 0x142114167881e) (w 0x5ae0b588ee833b 0x1efa113c85f0be9 0x1df4146801f0cba 0x74c0f08ae51546))))))) (q (q (q (q (q (q (w 0x1c8c19f83410846 0x23740698c5b0842 0x3164a780c5000a 0x11246d88a430a4d) (w 0x39a445542878d5a 0x4600880c50f5e 0x24f2062cc731289 0x44002828d9336)) (q (w 0xcec19e88e2800b 0xad618c89368023 0x1600281d70339 0x26650d80990551) (w 0xd2002c0050485 0x1eb20cec04304a2 0x90e20883cb062e 0x2560d18095033d))) (q (q (w 0x16842ca851f0309 0xb7613f803e830b 0x360217ac6070b21 0x8e46aa42f7847e) (w 0xbfe5b2823316ca 0x3bf21a2ce931971 0x88c1ae43838b26 0x107e3258bc0873f)) (q (w 0x12461b180c30369 0x1c8c42285970efd 0x1242249c3611aae 0x1d5c6b044919852) (w 0x103c354449b908a 0x216a282c76506a6 0x32c4c4451f8212 0x2e445dc80ea8a47)))) (q (q (q (w 0x1247d04591849e 0x16562af8be88093 0x167603e83310595 0x13122d0c3570f8d) (w 0x37c400645af88b6 0x17363788b768b6f 0xd461b82bb05d9 0x19402445f180ca)) (q (w 0x17ee2e08e128093 0x69432eca6f0101 0x119c2e9819d10c2 0x67612880651ab6) (w 0x119e75b8d190f19 0x109c1928d711335 0x1449546a183ca 0x1ac63b88f0c8d53))) (q (q (w 0x128a1c9cc9b0725 0x124c06780c30b2e 0x6dc0d58ef10c32 0x33c4cf449383ca) (w 0x124c3e68add0922 0xc94191899b1ae6 0x108a249c1e5084e 0x22aa251c9030d62)) (q (w 0x7340eb85950b92 0x128c5bf88ee8b2b 0x161c5c444a38b2a 0x1b1c11385488b0f) (w 0x1522113c8a30226 0x44c3ab85071d82 0x89a2cac8a313ca 0x165425d86e91c5a))))) (q (q (q (q (w 0xc8c21042279ae6 0x1522358c3df0b2b 0x17d639087570bea 0x2e0428385790a91) (w 0x217c2fa877f0efa 0x44c283c6c70fd2 0x67c0b889668beb 0x1b062e480fd1712)) (q (w 0x1d641a183d71341 0xf7c1f089708d8f 0x50421384230112 0xd0c1eb8b588dbf) (w 0xf842fa89368de3 0x1ac42138423064a 0x89a3b1c8ef0e0b 0x1b1c48186b10d82))) (q (q (w 0x75c0e686110f26 0x1d8c47781e103a6 0x128c46286110f26 0x1ac428342278d52) (w 0x8e46ab45078226 0x141c49b44918922 0x74e38281d303c2 0x141e308879311de)) (q (w 0x84c6aa81e10dbd 0xe045b283df07c2 0x44c1b180cf0632 0x22cc45888bd0676) (w 0x1aa425182270a0e 0x128e04a8a4a844f 0x1caa113c227129d 0x1dc462445078156)))) (q (q (q (w 0xf5c6b888b512a6 0x22fc4cd8cb907aa 0x109c749893c8d83 0x1b1c2c38c6c8d8f) (w 0x79447e470587aa 0xa341eb86c70e0a 0xa3611386a9118a 0x1c1646b849110fd)) (q (w 0x1d8e358899b0846 0xf7c1a287050d8d 0x1d1414686c10ec6 0x7847dc428d844e) (w 0x17d62fa8930868b 0x17d2360c3e1198d 0x1b0435883450d42 0x44c0f286de8beb))) (q (q (w 0xa342fa88bd117e 0x2262146c2270f26 0x2b740db89a90b0e 0x161e1ea8793076e) (w 0x161c4718d0d0725 0x32e4191832503ca 0x23ac24988cb1336 0x1aa43c9828d1166)) (q (w 0xb7a113c94f044e 0xe0410d821300ae 0x33c43e182711702 0x3043f087e91ac6) (w 0x50409f8b090026 0xd7c36086b1068a 0x237202bc9e118f2 0x1ac4360805705fe)))))) (q (q (q (q (q (w 0x17fc5018109068a 0x10743de855f0a1a 0x197a02bc6a9044e 0x15c46240c189a2) (w 0x17d430881d280af 0x23bc46280570f26 0x14342b08b0e80af 0xd2c1d0839683a7)) (q (w 0x11dc355868c844f 0x81c7aa800084e3 0xbe41688970851b 0x1df41dd81a70842) (w 0x6ec09942d18eb2 0xb7e07e82b08377 0x14ec7998f450e81 0xe4e13d8f4685ff))) (q (q (w 0x32406d81850a39 0xe5e22486ad162e 0x13343aa81b71d59 0x1e0c3bf8d4b0c3a) (w 0x16ac65c82fd1ac6 0x35cc6b0451d83ca 0x17d66f2853a8b0f 0x15242a3811918c5)) (q (w 0x151c08b88de8d63 0x56208bc5011552 0x2c090826301c6 0x1dcc6104121800e) (w 0x12fc26187008d83 0x1b7e64c8f1a8d8f 0xfb41dd83030f39 0xfb616083ca8607)))) (q (q (q (w 0x1c161a583a31331 0x2ada3b1cdef0cf5 0x307c2078925083e 0xadc735441f8e8e) (w 0x289441147799af6 0x1e0c2d388448f47 0x6c43cf47af9ae6 0x3fe20d8c3ef077a)) (q (w 0xd0c1be83bb04ca 0x135431f86ea87df 0x59a31fc77d0efe 0xd4c48b41678e8e) (w 0x1f662f4854c8f8f 0x14343a0834f164d 0x2e8c21047db8e92 0x1f763a98bb10f3a))) (q (q (w 0xd8405f87271e0d 0x187c3d247ed86d2 0x1dea3fac7710796 0x1dcc344477b8eaa) (w 0x11b6166846c8d13 0x1fe6118823b145d 0x3352401c0cb1c5d 0xfac59a480b8ebe)) (q (w 0x13fc5d3839a902f 0x6c6aa481b8e7e 0x207e16a84c4903b 0x20a622f8baf0cf5) (w 0x1b463b686d10f49 0x1e74053821318a9 0xfac54e8bbb1542 0x314a3b6c3030036))))) (q (q (q (q (w 0x1e7436282150152 0xc0c00d8aa1077a 0x68c60482ce8153 0x81451242cf82ea) (w 0x1caa42ac4410872 0x2d0242bc33d0ebe 0x1814000485d8b16 0x62898553159e)) (q (w 0x35cc0688b871089 0x1d340958f6881a3 0x181602885630756 0x1dfc3aa8d631b51) (w 0x2c2a431c7830dca 0x15ec395487d8c8e 0x13542da8657111b 0xcf451d8db50efa))) (q (q (w 0xcf462d88958eb2 0x876318821c913b 0x1caa2eec0c30bb9 0x5c425148a38d7a) (w 0x91c4d844a386b6 0xbdc6ab48a5869e 0xda43f981429163 0x109c1f383e5067e)) (q (w 0x75c0658b2306c6 0x1fce07881a487cb 0x11ac459cad50989 0x17546e348bd98fa) (w 0x146c45148bf88be 0xcf43bf84d5043a 0x1406b451b933e 0x682451c51901af)))) (q (q (q (w 0x1945a148c18ef2 0x2346ca87f69187 0xdf41dd81a705f6 0xf5c1a18e830846) (w 0x342c33747f78eb2 0x32144fc48c787ae 0x23261d5812306ae 0xd5413a872f13f1)) (q (w 0x114702472f8756 0x14744c948cb8596 0x10ec2018a128a3b 0xc2c16248d18882) (w 0x16945a942e185c2 0x95407f837491ab 0x235e4ec8a11001a 0xfa46dc7450f49))) (q (q (w 0xcb421c48df88a2 0x17dc1f8884691c7 0x20cc3f187df0f82 0x43c00b84c908aa) (w 0x186446a848f0116 0x4fc4fa8c8116ce 0x5e2d280cd0286 0x22e08781cf027d)) (q (w 0x43e1a68175141d 0x90a0e7c34d1831 0x98437f44558c16 0x1d7c4f3448f9712) (w 0x1f062d187828993 0x16ac6c28d630099 0x22400a8f12809b 0x50c21184270366)))))))) (q (q (q (q (q (q (w 0xcfc1b481e5027e 0x15b43f347e386c6 0x12442c347e788be 0xefe19e83be8b0f) (w 0x20ce28685630a6d 0x1de415b818f05e1 0xfe476842f19af6 0x23561d98854908f)) (q (w 0x2892474c56d1579 0xcce220843b0666 0xd9a475c18d0ef1 0x159c5ef48ed8476) (w 0x23ce17b884491e3 0x23ee4c28f6b196d 0x284a47ec1b501a1 0x7c1b441c18382))) (q (q (w 0x39ea482c0db1546 0x15b4231490782ea 0x3d540a78a2288c7 0x7400f8366829f) (w 0x159c0b1490988ae 0x24560fd83b300a2 0x245e1fc83530795 0x1c741e4807f15bd)) (q (w 0x308439e86d905e6 0x14cc0b142f38986 0x1d7c05445318a62 0x14ce7aa8c388153) (w 0x1dac61c8a871ea9 0x1c763af876c8db3 0x1d9420287b10f4d 0x288c7aa476d8e8e)))) (q (q (q (w 0x2476028812b11e2 0x2f12498c3dd0151 0x8fc4be89398b3e 0x17741b18369067e) (w 0x24ee06586dd0dc6 0x225619e889506c1 0x36147d2811b1ce9 0x2a4c4e0800c8237)) (q (w 0x8dc2d9897c927f 0x2d9406a80c710c6 0x218e6da8d631312 0xd8c06d80c911f9) (w 0xd8411b851a91fb 0xcf46c4877d01b6 0xcd451249418eb2 0x25361d988550876))) (q (q (w 0x343a021c0431079 0x29c2a4483d81ee 0x258e3d8878c92ab 0x229a4b5c0cf1a0d) (w 0x117c29d41e383c6 0x25b61d68e76914f 0x5624bfc3b310c9 0x111423e49838766)) (q (w 0x6a60d48422888b 0x2a2223ec59b0b79 0x1dc446d45bd869a 0x19fc3a748db87fe) (w 0x120e33f84828e9f 0x121235bc67f0d6d 0x191c4a544858cfe 0x1936326894a8c8f))))) (q (q (q (q (w 0x252a329c67f0ca5 0x1a4c4a546958d2a 0x255e33f89568d27 0x252a38bc67f0e2d) (w 0x1a6c4a5469f8d3e 0x1a7634e894a8d37 0x1c62141c67f0505 0x1abc4a547198cfe)) (q (w 0x1d2e3a5894a8d5f 0x252a359c6b31295 0x1d0c4a547498e92 0x9f613e894a8e87) (w 0x252a327c64f1295 0x1c544a547138e26 0x11fe23f894a8e2b 0x252a13bc2771295))) (q (q (w 0x28fc4a5427b84f6 0xb0e161894a932f 0x252a4cccad31295 0x2e944a549a19592) (w 0x26d6623894a9357 0x252a4f0ccf71295 0x291c4a549e79482 0x1a6634c894a93d3)) (q (w 0x34724f5cabb1295 0x344c4a549ff8cfe 0x28166e4894a9407 0x252a507cbb91295) (w 0x25844a54a1b95d2 0x1a8e351894a92c3 0x252a4c8c9911295 0x26ec4a549c99392)))) (q (q (q (w 0x1a5e34b894a9377 0x252a140c2811295 0x2b6c4a54a1f9ec2 0x27464e8894a945f) (w 0x252a4bcc9791295 0x24044a54a3f9a5a 0x7b60f6894a9203 0x252a520ce291295)) (q (w 0x29444a54025804a 0x291e530894a9487 0x252a524cbc71295 0x16444a54a4f977a) (w 0x294633f8c6e8b23 0x252a3fac67f0fe9 0x21f44a547db8fb6 0x74e0e9894a90fb))) (q (q (w 0x252a1c9c3931295 0x19fc30f47c78f8e 0x252e33f8a2a8c3f 0x3e12179c67f05e5) (w 0x1d3458e812b0aca 0x28ae52e84408cff 0x3c1252aca130879 0x1e0c1b0896b0eae)) (q (w 0x17746d28a970efe 0x32c68a4a5d9b6a 0x20741ec859494c3 0xd8411983631936) (w 0x15f45c043d9867a 0x1d643be8a3b05a6 0x6c4181881c8b2b 0x22ac1ec86df0ebe)))))) (q (q (q (q (q (w 0x253c069892b0196 0xd8411989770b2a 0xcf41b180cf0186 0x103426384c48363) (w 0x24ac221845715aa 0xd141ec440d928a 0x1e421ecc913068b 0x20762ea89df1982)) (q (w 0x34509843314b1 0x5cc0b781a500a6 0x39ec037845f0ce2 0x271c26288bd15aa) (w 0x31f440e89fd0e16 0x2fc0418b47128a 0xb342ea83630362 0x2a9a0d8c33d026e))) (q (q (w 0x22ac3ea83e508ee 0x1f0c3558951126e 0x107c3a68239120e 0xda448183410e96) (w 0x32944cf836305ca 0x247c22184bf117a 0x19b43a08e4108be 0x314287894515aa)) (q (w 0x257c3f047d58f1e 0x107c191832511de 0x24dc49e87bb1666 0x1f0c44888330ad6) (w 0x22ac6c280cb01aa 0x12fc45e850f120e 0x23ba20fca091226 0x24f43dd88c70e8e)))) (q (q (q (w 0xf644c688910ad6 0x244c3ea841f1206 0x19b43a08ca51c82 0x1e34287894515aa) (w 0xf663c780c51412 0x339447790010e95 0x20cc1d989370bd2 0x32c0d888aa883f)) (q (w 0x1a720d8c41f1122 0x40043a7441f84ee 0x12042f483b3083e 0x32c4488833126e) (w 0x240c4838ab11156 0x22f46528e410362 0x117c48f8671097e 0x251456a866d0e82))) (q (q (w 0x1ec43c780c50a1e 0x8441ec8c9d192e 0xea46e141b18f1a 0x262a1ecca790256) (w 0x246c6818b7905ce 0x73c1d082271046 0x89e3a383530b7a 0x307c68183130a65)) (q (w 0xd4c1d481671046 0x340c1d38e24883f 0x307c1a988230e8e 0x138c461892a8a67) (w 0x35ec262800d020a 0x369c4558c2b1eb2 0x107c44883531046 0xb8c3b88a91150e))))) (q (q (q (q (w 0x107e60f89130a66 0x5f23eac9a317fd 0x26942d086fd097e 0xe841138cd71bb6) (w 0x1d1c3bb841f11ba 0x24f457183531046 0xb8c3b88a870faa 0x89e4898c1f0a66)) (q (w 0x253c3b6858b1c89 0x2b8c29982cd044e 0x1e0a113c7711226 0x1ecc49e841f8b56) (w 0x8e406381b48a67 0x1bf65b2898910ee 0x23ba40ec5b10f05 0x244c1ff822717f6))) (q (q (w 0x262e2718a72918f 0xffc3d8819b1172 0x18cc0e28a1293fb 0x1c0c27384db0342) (w 0x1ecc101819b087a 0xffc36d87c1127a 0x80c5ff47c1929e 0x7ec737889094c7)) (q (w 0x168c60881050e42 0x5b45aa8a63127a 0x2a4400680651182 0x27f44a781950f82) (w 0x1b6c46388ab1eb2 0x24ac48983ff0ee2 0xadc0738f34820b 0x3a3c1b940e79522)))) (q (q (q (w 0x139c07386ff04c2 0x43c7ac8c0f098a 0x208c0e787710db6 0x253c2d183ff069a) (w 0x1bfa073c92b127a 0xebc1ba410f965a 0x36dc63580bf1122 0x43c1738c110e42)) (q (w 0x24f42d180e71156 0x73c1a6892b0db6 0xadc3ea40e7929e 0x39c087819585c6) (w 0x1312073c34d039e 0x258c271810f980e 0x23741a6882301ce 0x244c1ff8771020a))) (w 0x1cf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74357018553099709329178777),(2,5704785945),(8,102266795630643),(11,247617327481424526622398324761),(18,855785096552530022),(28,328791912003870725),(31,29319845709387882234544132),(33,8560081978854546219141),(36,64382716264809540818731141),(38,2535541379866801886727417083707421),(42,1026937271796375576),(43,77078318979195458072092697),(44,123160269340827),(45,3726481018960361005072),(49,8117490718327281189009),(53,99517748904082),(54,76473228902608187870642308),(59,66497819940298878983807122),(60,222654191878160),(67,76472638606797828695203973),(69,247715023881969684),(74,990878240020267153),(76,8560149538896270860433),(77,100617461989524),(79,972894629782790297),(84,38385682434769485039968277),(87,8449568147597897703557),(96,3984965149814424313933),(98,139104127500388),(104,217711691604013),(107,116556756066369),(110,138546988621889),(115,1148548211335979072),(117,117110136389781),(124,122606016749714),(129,64080189707046046227693714),(131,7084324398970008150066),(134,26295833830209098598187012),(135,8634071634176657285298),(136,1058448727910678691),(138,1324114368627269669),(139,252568180981094834244925276164),(141,19647000130799861454086173),(142,8744810653112195498132),(143,9445872513889807802388),(144,4624845003556936266237876657873032),(150,7748456757111532191891),(151,76473782453566778778034324),(152,968374536876777616),(164,968362990595399812),(167,977387234293719193),(179,9408681751889541742758),(181,100067638419481),(187,959369535638675603),(189,120409074008211),(194,2109620691987591973784272165289988),(196,9445872497405589692564),(201,6789185531782209126533),(202,77077765770539579796201643),(205,9445881513952169935035),(206,619034402506591954922642768005),(211,549474892626935839),(212,35738288906263),(213,34636696854548),(214,8707642414597489795218),(215,571991241227755547),(216,42041906513856876551425743403788705813),(218,1787958192144269316),(221,963858841145106578),(222,454914145604149284),(223,5192928283521803565765178365952144),(224,106114751619223),(233,64987622022555069344890935),(237,96114251522628260181950481),(238,125906229543065),(241,436900842579345425),(244,19344510362924130330935312),(245,46732801245213),(246,125907236061286),(262,824247802519543940),(270,37782842955548541459906564),(275,9408906935169713627200),(288,463922444504834121),(289,77078245480477031337967791),(293,8707705475438841536675),(294,3509262954127450316904873740394581),(302,1031427131153162388),(303,9335083928427649278085),(304,125906229436562),(307,9445881522749270048958),(308,31132127499067310207008772),(309,968378385771700377),(312,463924643527991334),(315,11208515686),(317,11745419366),(318,12282290278),(319,454910295165779973),(320,7121267459704650645606),(321,819750800901554279),(323,77380587633793002098991124),(326,1144009973669503121),(329,65288156192370657375739954),(343,571991241496305699),(344,12282405012),(346,963804408809168921),(348,102815948365981),(353,9408979017505581834342),(357,6862981524623493144709),(359,8117553783566545166484),(360,4611978786491987279888),(361,562982392571469850),(362,1139531116745236628),(364,46732801318917),(365,828761848245665949),(366,2048763558144870112939274641022996),(367,117110270763165),(368,1053939631060721826),(370,12214247444),(373,1153027620029792413),(376,71333744642745472147267741),(377,42208060052950722971206857372021702759),(378,77078245363381793302241437),(379,1787984580960362514),(383,5172623584649846457369666520498324),(385,572024226845179951),(390,8560320675683184582789),(396,391847256133115929),(397,9445881521099733590183),(405,7121285482900595490973),(409,9445602263284059578528),(411,70124781916130797092651172),(418,292766414929240089),(420,1148522370933645475),(449,1031442526463664221),(453,8191322751510859112615),(456,101167217713284),(457,9408947487359381135462),(458,855785096552431766),(459,3726679198787327926308),(462,9076667379610375471257),(463,6863008549520194969746),(479,549471593689333786),(482,1148548761762881719),(484,104466155389082),(487,572024227046481959),(492,65289927228437015951573145),(498,571992890360963097),(500,32439284260889),(502,9224430487233363329187),(503,559602701007230945243043422263),(506,19345137664825822487494672),(517,8412670159699074383969),(518,802261616066215687332735524868),(523,140200551833744),(524,468429891147571245),(525,7932942225441276723347),(527,68726725287965),(530,468414498118967313),(536,4095654622005155168302),(546,98530627521422909741015048),(547,32040260867454665727688722),(549,70124486732191322491527314),(550,3837377684774920298501),(554,42374213577179313584464640617315950750),(561,1031441426146705561),(563,9445872513898264354989),(566,1062944630352420928),(572,98531513050719485707223078),(574,68725584338964),(575,118210990497894),(577,13423403111),(578,14362927207),(580,29319919527919614859747397),(581,1139548159443837101),(582,8338730058269066559651),(583,623993416513799073375693545618),(584,218256615251993),(585,311998672410739900402092056601),(587,454916894383251476),(588,3837386685926861209608),(589,1783494179029786700),(591,8117526774615044055188),(592,98961751203869),(593,75565981135568407163469971),(595,139105067180261),(599,8560284664479895593158),(601,8560226109437932273733),(606,222658218901580),(612,69825297080375),(615,14610114067294798987280),(628,114912388489360),(631,274854729019146898384798203934),(632,12349513881),(637,68916741670855888258506900),(642,77078356084379180418392221),(643,549493033964576787),(645,14757800630218742456338),(653,309521886080616361390768406532),(654,563003284097572889),(655,83017289097269),(657,30240126771225),(661,8560320693827207323812),(664,66801010733993954571919496),(665,9482774977902950580253),(673,31435871780660140518457367),(677,47833453600787),(682,999917878962077846),(685,869278850789572753),(705,9076793500193768792262),(706,9445881518899032973502),(707,4612235510911798190105),(712,959369537115234406),(714,1837537371403755565),(718,837764648983994501),(720,9076766462650938220691),(727,1053968221517455557),(730,32040076413534074370097180),(731,8560320691624761073810),(734,1148524020402397338),(742,1058473471150235812),(748,1787958192144408580),(750,3556974611),(751,1139548158436941981),(752,27202085455049552476389380),(754,32040113316027771239383056),(757,6789090952341407989793),(758,828761848245592211),(759,102816485318677),(760,41875002483513201614377615823303934085),(761,7969822190145161560209),(762,71335183677958597782306964),(765,8080633273820288024716),(770,968391031363395737),(783,16040419431),(786,60480052568134),(789,9445881521096176894135),(792,5704687635),(797,101167217713300),(799,309521885896230007989437251628),(802,14905446649199623692322),(803,15369789542),(806,15772442726),(807,15235047526),(808,1153060607123480733),(809,1053967672365301863),(814,9224214307853307224208),(823,19647332212729983120162837),(831,628939434347187993419564957849),(834,1787975784867405842),(836,1130529414847176891),(839,90720582148242),(841,131407277744230),(842,131406874599526),(843,5172633486053544296781800698724454),(844,76775866397583089014980710),(845,9076870068534930358374),(846,1071984267951915110),(847,9076843043636752203878),(848,4612122903329062101017),(849,9076870065235590168678),(852,14227611673),(855,128108474212454),(856,252568180981081323446043262992),(857,15638012006),(859,128108407095399),(864,71032435525046599641432210),(865,4095636605957378244654),(867,130307430506668),(872,77380661402828574096343218),(876,9334921798841735159961),(879,1139527814250217536),(885,4021867644610805334060),(888,391848905669009433),(892,8560320691627646886052),(894,4612172437427270819869),(895,138554371768492),(898,125906363785364),(901,1139548160047816861),(905,140203773485158),(906,140203772993638),(907,139654017663079),(908,131407344418919),(909,572010484828979259),(910,38385571736290644273176597),(919,9408663733091710558361),(929,17114783846),(932,16577650790),(933,16577388646),(935,1144050109400924263),(945,71335072956957909446852756),(950,1148557008100139191),(951,1148548761561784510),(956,7121285480700766822554),(957,68726658211932),(960,1058450378587521197),(970,8043699253277296402579),(972,1026921332166828137),(973,125357748953229),(977,8744815142966182428816),(980,1153061708313116862),(981,7674638256168789745804),(983,14610384315711524388909),(987,141304291885153),(988,869294244891959449),(991,3689546993468761587716),(993,216056316706820),(994,7896044164967907401751),(995,7010605022307299934310),(996,220454363217924),(997,220459195646028),(998,217706389553168),(999,69827377856604),(1000,69823350890528),(1003,3252489),(1004,572010484829044758),(1005,619038332069038652161443405926),(1006,572025878998425662),(1007,213858098855952),(1008,215507366297616),(1009,436884901539815444),(1010,240180014621494573192085487634),(1011,8560320691627378376857),(1012,224853215133712),(1013,25388696716618210033680388),(1014,66498890031570548171382820),(1015,8117409660681015500948),(1016,3350805),(1017,8117526747124300193932),(1018,77380661402803833541116007),(1019,563006032876888119),(1020,70124486552012696202944549),(1021,3219739),(1023,309514329593226966059486396461),(1024,20272937941218944043462400363630657554),(1025,3579060193707361017881),(1026,68725986992187),(1027,9335110950025614958756),(1028,9261296970277437530260),(1029,69826370822199),(1031,3252519),(1032,463041866822576762110340137107),(1035,65289927305007551975219255),(1037,74356723261061747566108742),(1038,68726725189661),(1039,9335106462371389472916),(1041,1067482317055287474),(1043,99517413433497),(1044,71335072983979507545710612),(1046,423386199433338905),(1048,1139532766214004890),(1049,990910129816936596),(1050,3252549),(1052,69825498669118),(1053,3252551),(1054,1031441425609695385),(1056,46733204037657),(1057,68725181423645),(1058,217710416576588),(1059,7121285486199331594393),(1060,2535571103424877847793002120101892),(1061,1482905),(1065,986391133604241540),(1066,9445602263284059603097),(1067,572011034249224245),(1068,4095636601008636149803),(1069,34088551882774),(1070,122608030015634),(1072,990909029164671124),(1073,563005482449936413),(1074,4320608862524291282464005604655240),(1075,562996686222499865),(1077,486445941139071012),(1079,1130522268021588116),(1081,571989591960363043),(1082,12953493667),(1083,217711691792413),(1084,1107991623756079261),(1086,129757741351014),(1087,1783461189653897241),(1088,66498963701488990584733843),(1094,549493036850831410),(1098,37782658537651798714785820),(1102,309515538740330941781232549913),(1103,7932928714643804045465),(1105,8523522113),(1106,117110136397981),(1107,8449599694789079015572),(1108,314468205850267247214774861862),(1112,1787984580960264210),(1113,9335106460721517985940),(1115,37782252619199738525622302),(1116,140754468700347),(1118,76473007690320083976093829),(1119,9335083942723179487385),(1120,66498041364285305107202188),(1121,8117526754271327133829),(1124,9408663722645611774099),(1125,3772983803528517999291488147808389),(1127,130307496837164),(1128,1153027619828457632),(1130,1153027620029726873),(1131,14295695541),(1133,9445881514500583596219),(1135,250093207781356223753292554260),(1137,1153027620231119023),(1140,1031441426146427033),(1141,7121285480700766822549),(1142,454892702778368020),(1144,64987179224166896868991112),(1145,32040260867456313921413138),(1147,1153060607592185900),(1149,2576116102594308830137124663721988),(1150,562996686222671917),(1152,8449433028613221974118),(1154,5704687621),(1155,544759813501305071675282456708),(1156,97926681115943859833446450),(1160,46733808017427),(1162,7933005281333618090132),(1163,1126006022265561258),(1164,81919790997589),(1165,1148520721666203798),(1166,7933005281335430275225),(1168,1148520721598955670),(1169,1139536614504374429),(1170,1148542163887808695),(1172,99517748945029),(1176,38385793115233927297277973),(1178,959382182840967301),(1180,562999984757383188),(1181,4612176966315665498137),(1183,8449599696438547464345),(1184,4612140928723895935029),(1185,1126002723462045853),(1187,8707894647516260761732),(1189,125359560679527),(1190,1153027620029595801),(1193,53332622581777),(1194,423386199231733779),(1195,15301681255),(1196,8449599696438547857609),(1197,9335160511064274591925),(1198,423386197889835030),(1199,436896996973273119),(1200,7969961826475842773094),(1201,1148557009979408577),(1202,94019318333572),(1203,12148056210),(1204,1058450378587562157),(1205,454892702778204165),(1206,106115422920852),(1207,101167217918125),(1208,220701673461628944),(1209,220701673461653534),(1210,8389492795),(1211,224852409729028),(1212,869295345275969638),(1213,15905824890),(1214,3911115109376611991556),(1215,4320631145444998419308953788891272),(1216,99517749035029),(1217,7121163872514973270152),(1218,30240126828564),(1219,139103926198485),(1220,3691421716),(1221,1139541013557911709),(1222,3959857188),(1223,218255339962372),(1224,1031424930250670182),(1225,53330676531229),(1226,105009870544925),(1227,7969961829224621981798),(1228,1031441426146426982),(1229,53330676531225),(1230,7969898764533436194964),(1231,3959857172),(1232,129757741342822),(1233,123708011561121),(1234,7932955736791659724959),(1235,55528894382125),(1236,563003286043754525),(1237,9408965492959381577830),(1238,121504424476780),(1239,14832083052),(1240,959366238378950813),(1241,64987621946024666032447634),(1242,1148547113166618726),(1243,562997787881611284),(1244,116006664814642),(1245,9224403478281526370406),(1246,102816686710948),(1247,68727664713757),(1248,990910679572750483),(1249,9076798002144061595846),(1250,240188780772613882345525837848),(1251,1139548160517644445),(1252,8560158545544897167462),(1253,35737349365785),(1254,99517815996548),(1255,140754468610253),(1256,1108016365586137190),(1257,9335160511064274591922),(1258,436900847075991581),(1259,436900846606229533),(1260,117110337872019),(1261,968391031162069145),(1262,140204713017537),(1263,1153060609606721693),(1264,7121267469050499432550),(1265,9076761955752708694168),(1266,3911115109377417396240),(1267,8560113499103262998630),(1268,1062977070777794662),(1269,8781695138458540515430),(1270,959355791340642436),(1271,71335183677958597983772873),(1272,56631627382820),(1273,1148557007496159389),(1274,436895897662758932),(1275,64382716314343088936083592),(1276,1148518522240049296),(1277,11878793260),(1279,77380661402820878118953063),(1280,27204003916433218269806615),(1281,1108011415703437414),(1282,74357719574411606278586470),(1283,69219378967641615043338372),(1284,990912329042010260),(1285,1031448573240443021),(1286,117661972979867),(1287,102815948365926),(1288,12349513891),(1289,12953460894),(1290,1044941228704391304),(1291,7969700589106730508421),(1292,74355727132375418508853392),(1293,8449437544858575323238),(1294,855785096552407190),(1295,855784544783220838),(1296,1139515171880214682),(1297,106115154436246),(1298,106115691405456),(1299,1139515171880231093),(1300,34088551882790),(1301,1153061705292906656),(1302,1139515171880190106),(1303,1031425482019987558),(1304,1107986675685154966),(1305,8560320698775009566884),(1306,135802438246554),(1307,1139528917520195737),(1308,68725986992148),(1309,8389361723),(1310,69827377799213),(1311,9335160516012076843110),(1312,125907370434662),(1313,824258249557721190),(1314,1139538264443338925),(1315,855784546460942438),(1316,8375812720143709413478),(1317,9224214307852434751632),(1318,12550824068),(1319,76473634906638537456648294),(1320,131407545745511),(1321,7010591510956984156304),(1322,1153027620230922398),(1323,9076667381809868628118),(1324,1044936280432205960),(1325,140200686117008),(1326,563005484932964377),(1327,16980598988),(1328,436878302859436054),(1330,101167217746067),(1333,68916741670855885104251017),(1334,11879686302),(1335,1126002723126517919),(1336,572024229395619902),(1338,7121271969902220304520),(1340,12282388612),(1343,140200551866512),(1344,102816686710957),(1345,9408708773487305965718),(1346,8154420250116200046739),(1349,108312969625746),(1350,9335115476717939490980),(1351,8707908163813708046537),(1352,1126004372998037667),(1353,8449599696438547390597),(1354,9224214310602019152016),(1355,8389361715),(1356,65289927187904619238072468),(1357,567042432309073450536159969443),(1358,69822948237334),(1359,69825297104947),(1360,571991241496346666),(1363,79792941346134117385961476),(1364,51682885672982),(1365,8117540287063193231493),(1366,499958389490360388),(1367,1139536614571597997),(1368,9372072020758840697010),(1369,32439150084116),(1370,8523849836),(1371,77078097870493995576549554),(1372,631415917855529282220636446868),(1374,8449581680389965250713),(1375,59380540940324),(1376,1153027619291373721),(1377,1153027620230865041),(1378,8449581680390569140357),(1379,1062978720045277380),(1381,55616233081580814252646462),(1382,824254399589310608),(1384,1044961022799683717),(1386,1139531116543770772),(1387,97318457319579),(1388,122607426191521),(1390,38083487868852574695440400),(1391,995382389537726610),(1392,140754468626603),(1393,1126006022265561242),(1395,563009334029361188),(1397,51133398310982),(1398,7859236301295347466380),(1399,9335110950025413558412),(1400,83015275585556),(1401,8560320698774203957381),(1402,119859250946199),(1403,8707786537483153735837),(1404,9076653869361651925155),(1405,55617081703874596701413527),(1407,10805059632),(1408,16980598910),(1409,968378386040152217),(1411,51683154124822),(1414,8117436673482216865932),(1416,7932955736791659724953),(1417,8117540287063797285021),(1420,3726679198787327926301),(1422,7969961829224420925593),(1423,32439150026777),(1424,50583374045252),(1425,35738288889881),(1426,968375087236694163),(1427,8117540287063797440674),(1429,106115020243108),(1430,125907034874034),(1431,138004078796981),(1432,50583374045204),(1433,53330676416541),(1435,91813382119474),(1437,9334975835989278490781),(1438,7933059316282608001171),(1442,959369537316626589),(1443,55529297059885),(1444,959372835650158745),(1445,9999654962),(1447,9999704117),(1448,391843406298685460),(1450,106114751766686),(1451,463926292795432998),(1452,391847256133091353),(1454,50583239548948),(1455,4612122914324044087316),(1456,8191327264457341984921),(1457,16624427273292065200537604),(1458,3691421732),(1459,67626139820052),(1460,68916889244808477934780557),(1461,3800475185030400983044),(1462,9076856556085707235506),(1463,729669461565677700),(1464,89070979195029),(1465,8449410519962276364451),(1466,382835107532316680),(1468,117658147291287),(1470,470472832268470357780556054665),(1471,35738087776288),(1472,1837537374759501869),(1473,7674638256168252833925),(1474,990910129817329812),(1475,8389353557),(1476,959369537115160733),(1477,1112510068736827588),(1478,30240126844950),(1479,15905824860),(1480,102816485245076),(1481,224307486343244),(1482,106115020128404),(1483,69827377766429),(1484,68725986779165),(1485,626465367583514641421160349844),(1488,63475173300326084369350788),(1492,609137228499441555666606842006),(1497,53332421566534),(1498,8560194574893215694993),(1499,8117409653533988520083),(1501,69822948237350),(1503,1062977070778040453),(1504,131403183644834),(1505,4990007617582793217391283436707893),(1506,68725651185684),(1508,8523849820),(1510,125352715067437),(1511,47834460635158),(1513,68725651447876),(1514,108310284697685),(1515,46732801359901),(1516,51989713908682455394680964),(1517,436896998315434013),(1518,486445391383273517),(1520,77380661294717442282938542),(1521,106115691372688),(1522,9445602261633181343881),(1523,7822230225905956069522),(1525,9076653869361651925167),(1526,9076653868811560362128),(1527,14832099453),(1528,9076798002144061104275),(1529,106115691053114),(1530,14832083003),(1532,1053962173867958469),(1533,46732935602205),(1534,12482682900),(1536,70730277996751719241498825),(1537,463042169349179571497212215443),(1538,4685909891718998056985),(1541,77380661402821425928536247),(1542,1053954475541373083),(1545,869299193298288793),(1546,8117409660681015500953),(1547,7121298996998213730457),(1548,1148524020402372778),(1549,85768081678389),(1551,140200283398314),(1552,75565907348601459046580370),(1553,619040748924423076706566578330),(1554,1067470223769706644),(1555,986394433817075871),(1556,218256615301124),(1557,986394433817075869),(1558,2576168109073645564602134200680478),(1559,8191327264458147430550),(1560,8191345281055680061597),(1561,990910679573102739),(1562,842273747243393177),(1565,65289927187899670227787924),(1566,572008833883742228),(1569,1130524467246309524),(1570,117659959255191),(1576,101167217917989),(1577,32038231518424479794610180),(1581,46732801359897),(1585,3763460089245669244944),(1586,38387305919409498815537198),(1587,1837526928593756245),(1592,9335160511064274591907),(1593,139104127590618),(1594,1783495275789672464),(1598,139103993372892),(1599,69825498406943),(1601,869295894964731967),(1602,6789108968389319229585),(1605,25993897523213369436422148),(1609,1139548160047939757),(1610,9482765963556937007156),(1611,141304224292990),(1612,141304223744064),(1614,141304224292960),(1615,162180246945796),(1617,490942942623146004),(1618,139104127131748),(1620,141304359002208),(1621,141304223744096),(1622,106115154485396),(1625,106115154485412),(1628,53330676416537),(1630,1139541013557977306),(1631,1139541013557887076),(1634,1148524020133961894),(1637,1062975419295498403),(1639,4787126566934298380170235278000285),(1640,99517816127620),(1644,101167217803421),(1647,68725181472797),(1649,69827377668125),(1652,8375812720143709257879),(1653,572024230268117079),(1655,70126147119328882098208916),(1657,3911101602428839280644),(1658,9076622342513851834518),(1660,9999671349),(1661,4058752127208773689379),(1663,38387305919409498479984711),(1665,128654404575399),(1666,1126004372997906579),(1668,53330676531231),(1669,53330676473887),(1671,125907034874004),(1675,139105067049173),(1677,117108861247637),(1679,4058752127208774099017),(1681,55617007898880054526132370),(1689,617050328923709510),(1690,4686026979260921790480),(1691,14647169698224553762867),(1693,51682885673030),(1695,101167217811613),(1696,77378373727311667429384349),(1697,887268507200036962),(1698,240189082819596848264777154576),(1700,963840145755906070),(1702,1044936279761002629),(1704,563005482315579421),(1705,486445941139087396),(1706,16019964363487499526471684),(1707,218256615178265),(1708,972894631594459229),(1709,842269349196890252),(1711,869299194036617249),(1712,1783494180103602273),(1713,8389353501),(1714,8389402715),(1715,65289853441461269392728214),(1718,463922444504735766),(1719,12148121753),(1721,8389484589),(1722,1992455546986249207812),(1724,53332622319625),(1725,106114550341789),(1726,3726634162791054221341),(1727,91882088771732427979923472),(1729,468429891147571236),(1730,3557007379),(1732,454910296507981844),(1736,468430992672432175),(1737,14610114074992051470352),(1739,14610258206123582955552),(1740,11953981098307493601284),(1741,15638241382),(1742,7969817686545936883848),(1744,53332018634781),(1745,25390246441303525124358148),(1746,68726255165485),(1747,563003283292266521),(1749,64382716314359581811826824),(1751,55529028624429),(1753,563007134804385837),(1754,8389484645),(1755,563009333223923732),(1756,119311374540937),(1757,15369281682),(1758,954846687443263509),(1759,68916741670855888258367620),(1761,7969822190145161576581),(1767,572024229395415071),(1769,9445602263284059660464),(1774,65289041744179733653012613),(1776,105011884277854),(1780,572024229798092847),(1782,1112518865903722660),(1784,1044961021926809733),(1785,1107989974287311011),(1787,1148519072331612335),(1788,9298212976966775767068),(1789,69827377872990),(1790,9076626847213796245663),(1792,1783494180103561313),(1794,6789226074625692434568),(1796,999917328065290387),(1797,564567156693471053444235296900),(1798,1153027620231119005),(1799,8560158546095391252613),(1800,1153060608667132061),(1803,64986884076261718724296848),(1804,1153060609606901989),(1805,9335115476717469466757),(1806,959355791609077892),(1807,117108861280405),(1808,1062978720045375689),(1809,57430765657770610398552216),(1810,9076667381809868628134),(1811,9335083922380335382668),(1813,70729281750958603316322466),(1815,3579060193705750372372),(1816,8449581680390569533588),(1819,463926292661215268),(1820,7969822186296669536289),(1821,14610258191279907536926),(1824,139104126533676),(1825,139104127500461),(1826,139104127500332),(1827,68726725288013),(1828,1153060609606770845),(1829,140754468692125),(1831,8117436673481881297029),(1833,9224358429639325401245),(1834,986392784549593245),(1836,9224430488882630770863),(1837,69827176415279),(1838,1062946280693801093),(1839,55528894341140),(1840,486444290798067732),(1841,129205166956698),(1850,218256615178269),(1851,102816686710932),(1852,571992890495377446),(1853,66498447125092136012382340),(1854,140754468946125),(1856,1067443828376248418),(1857,35738087776304),(1858,15905841277),(1866,247725469846380563),(1868,990909029164417107),(1870,5213198302540543169055996649881747),(1871,9076798001594171441305),(1877,572010483352559669),(1881,436884901942714397),(1882,102816485318804),(1883,140754468831419),(1885,74355727132375418844422291),(1891,117112149655684),(1892,139104060407995),(1895,7121298997547969519769),(1896,7121298996998213705881),(1897,8117526774611486810245),(1900,463922444504809545),(1901,58337054090500026745225269),(1903,1842001386934575125),(1904,869299193298264217),(1907,1026932878649893029),(1908,125907034890421),(1911,109958075703367),(1912,53332622811168),(1913,8449599696438547783828),(1918,1031445275377049801),(1919,15089675361768039424004),(1920,77682560577619534917410966),(1921,990910679573217413),(1924,972894631258988677),(1925,56220954281838906400981132),(1930,81915763957782),(1931,77380661420849021799080155),(1932,9335047913369357680668),(1936,959377234770280594),(1937,9224480048271284650147),(1939,1053968221517553861),(1940,101553347939368097936900112),(1941,1139539363417989324),(1943,15302459497),(1945,9408947492308190380210),(1950,619044377030187124733630783666),(1961,12818325536),(1962,106114550341785),(1964,1148522371134759059),(1966,460565986559529553624057397393),(1969,9334975827192111595665),(1970,64987621946024667173355673),(1974,959366237305086098),(1977,95668317429913),(1981,71637488915331101794599060),(1985,9334975827192111595653),(1991,572010483352559645),(1998,572010484829167686),(1999,69825498456095),(2016,6899798442230055862412),(2017,314473646016451012196487979058),(2038,3579091739247999885385),(2045,842268248611373188),(2046,116004785676358),(2048,55617339782617703566205001),(2049,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1662489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41627185850989 0x3d544558da71121 0xba449e843d1182 0x2f044a7819505c6) (w 0xd6446e83171172 0xf342de87a5020a 0xffc0cd8771146a 0x35ec4d488aa820b)) (q (w 0xb8c4a7843d039a 0x26ac5e041959c86 0x236c3fa8317032a 0x24f402c87450a1a) (w 0x162c2f183c70ee2 0x244c1ff80e7020a 0x1643118a5480b3 0x244c1ff8105038a))) (q (q (w 0x3e40c68a5480b3 0x137c02c8c330a7a 0x162c0e284c509c6 0xffc07381050336) (w 0x187c3a140599226 0x1dc402c87a90f4e 0x47202cc91307fe 0x3e42c5810581f6)) (q (w 0xd641ad87a7001a 0x30641e487330e7e 0xffc3b8819b00b2 0x17c202cc0e71226) (w 0xcc01386ff16aa 0x21820c6c0fb08d6 0x3e407d818d135e 0xf244a786db038a)))) (q (q (q (w 0xd6c1ac800d07fe 0x5d408240f99832 0x41429988aa820b 0x3407c87ad0d92) (w 0x1ccc39f835906b6 0x1dc436d8c190792 0x3e63d8894f07fe 0x22ac4a785ab171d)) (q (w 0x1cc42868454820b 0x3ec72780810a76 0x6561ff8e550ee2 0x35ec46e8cf90349) (w 0x3415c82bd091e 0x138c27384df032a 0x3d6472a816d098a 0x24f41ff83c7020a))) (q (q (w 0xba42fd41058d9e 0x3ec61284c50e06 0x107c45541958d9e 0xd641ad800d032a) (w 0x3e408283cd0e7e 0x1ec43d9894f127a 0x89c47780e700b2 0x244c481877107fe)) (q (w 0x3a144a740598db6 0x3ac1b740f992a2 0xb9446e41058742 0x28a20cac0bf01fe) (w 0xec47d8b63079e 0x76409f81430216 0x1eac5128c128077 0x32c01d41cf9eaa))))) (q (q (q (q (w 0x1c7c31e81cf1122 0x3cbc27c88dd0cbe 0xadc1718b91123e 0x110c019802d08c2) (w 0x22f429d89450e02 0x327400786db032a 0x143c47788b90f6a 0xee3678987098a)) (q (w 0x22ac07d8ed30bf5 0x261c262850f0076 0x2f7446e403b8d9e 0x1cc45cd8e77140a) (w 0x14ec0fd84330e76 0x1ed407d8f09034a 0x2fc17241cf9172 0x288443088dd044f))) (q (q (w 0xc540e7817d079a 0x340c5e082c500fe 0x137c37d80c51c8a 0x1b6c01d84bf09ce) (w 0x261c3b58009000e 0x10cc711403b8d9e 0x5f476880fb034a 0x340c162807f0616)) (q (w 0x1c25f84e70df6 0xb120e7c6cf0012 0x1c3408642c59446 0x1d3411b868b126e) (w 0x255c55f863904ca 0xe9c0128e2314ae 0x329415b80810106 0x4fc08482c50dee)))) (q (q (q (w 0x2fc07a889103b2 0x1b3c00780090db6 0x3c0207ac3f906a6 0x1d340ec80cb15e2) (w 0x15cc04088910146 0xadc17186d909f2 0x1c04016802708c2 0x22ac07a88bd0a76)) (q (w 0x309c2878c2b1e06 0x41446e81cf098a 0xec1a983f915c6 0x261c45c8c9d0f6a) (w 0x244c36780f90ed6 0xbb201dc00912a2 0x1314380817916aa 0x30942358033005a))) (q (q (w 0x1cfc1e489870a76 0x245c0ca876b0796 0x10443240f58ed6 0x22ac46e85231122) (w 0x10bc0ca8e4f1cee 0x3d42158a2507fa 0x261c45c891711de 0x1bfa07ac0070ed6)) (q (w 0x3ac1b9826104b6 0x4360048007069a 0xec48980f501f1 0x1b045f7886081eb) (w 0x1e8a0cac94f0986 0x26b40e7c8611c9e 0x25443a98007032a 0x253c08688dd19f2)))))) (q (q (q (q (q (w 0x1b6c366891711de 0x1bfc19782ec821b 0x4342358033005a 0x247c3568666821b) (w 0xd340cac8dd0476 0x65212dc4c30d82 0xcc230825b1712 0x31400386db0886)) (q (w 0x656261810d1c8a 0x96e2ea80fb039d 0xf0c43087870875 0xa5414e803484c3) (w 0x21841308787087a 0x32742e388b884c3 0xd8c46e4295927a 0x98405f8339069a))) (q (q (w 0x6e403886c10386 0x65412d817d00f6 0x1304003810d0de6 0x244c01d80f50986) (w 0x3144d38e4480e3 0x1044bf410d8986 0x237419c810c832b 0xec03883d1069a)) (q (w 0x1f3a086c0f50d9a 0xad212dcf030b26 0x224212dc25b0abe 0x1c4d1825b032a) (w 0x65646e88ef0e7e 0x28c5cb805d1155 0x24d443284f90852 0x24f40038f550082)))) (q (q (q (w 0x6342c981ce8083 0x22446d388ab0f9e 0x33e40ca893d0082 0xff446e810d129e) (w 0xd341ea83fb144a 0x1c41e883c90e7e 0x1304366891711de 0x1b6c489803b01ea)) (q (w 0x148c46e403b92a2 0x2afc1188b2a8083 0x14343a0874900bb 0x245c4778c05126e) (w 0x14343a4874080e3 0x301449b8abf0147 0x23bc03888dd0476 0x1ac2038c295122e))) (q (q (w 0x1c8418386610d5a 0x28a453887a10e3e 0x2afc05189370bd2 0x2d2446e40f58476) (w 0xa54038889101ea 0x20c07c80c51c8a 0x23bc41187a307aa 0x1b3436586cf122e)) (q (w 0x29344a886db0986 0x255c31c8d4280e3 0x19542b187491716 0x1a94060861681eb) (w 0x1a1c34e84ef0862 0x1d6c183854708ea 0x99438f87210eba 0x4645148a710f42))))) (q (q (q (q (w 0x1d02060c5e910b6 0x214a07ac50d01ea 0xf344628e451522 0x269c086ca4d0ed6) (w 0x1b6c19d80c107aa 0x8ec55f87c6831b 0xea436c810d1a06 0x63447783f9122e)) (q (w 0x2d2446e80f5126e 0xa543b58a4d0db6 0x3a642a440f5930e 0x6364c28113017e) (w 0x245c3a58b791751 0x63447783f915c6 0x2afc05189370bd2 0x2314380823b09be))) (q (q (w 0x224432a876b0db6 0x28a0c6c987052a 0xc644b5893704d2 0xfe404188ef0676) (w 0xb3408683d5144a 0x22443b58a4d031a 0x293436d805c831b 0x121c2b9853480bb)) (q (w 0x15240f18c6309fe 0x44c1f883f30a9a 0x6562f48611180a 0x245c08282211965) (w 0x121c63141058ed6 0x15340f184df08e2 0x44c0ca83f107e6 0x17a408288ef180a)))) (q (q (q (w 0x237402e80a3126e 0x195407a8891031a 0x261c14a876b149a 0x4165268b2c81eb) (w 0xb940c6c0bf0361 0x6cc1fa41958ed6 0x1ca43cf8e5b0a92 0x17a41b180830e46)) (q (w 0x1d3415e89370102 0x6541bb8917184e 0x1d0408288dd031a 0x3140bd850f001a) (w 0x2ac407a8945194a 0x261c14a8a4d0ed6 0x240c489803b00e2 0x3207ac05912a2))) (q (q (w 0x3294062864b02f6 0x13c35b4105928a 0x10b421582a30542 0x8b432783cb144a) (w 0x5ee32a82250456 0x3442980b30239 0x84c3ad8446823b 0x22ac065879f130a)) (q (w 0x15dc41888c10bc6 0x197c7158e4305d2 0x74c514891f1e5e 0x30449b8b3d1122) (w 0x2b8c1e688ef07aa 0x194c052811d07a2 0x1b6c46e817b001a 0x22e414a876b149a))))))) (q (q (q (q (q (q (w 0x195439d8637130e 0x47474e40c1820a 0x30402e864f001a 0x254407a873b020a) (w 0x22e4526876b1562 0x16401d8071130e 0x3e402ec9031226 0xcd43d5407180b2)) (q (w 0xd6415e848c8183 0x21540f98b5481eb 0x3a43f740f98666 0x41615c82f1001a) (w 0x19ba08ec27b0101 0x105c1ca417b8352 0x285a0c6c12b0522 0x1ec7ae41958a9e))) (q (q (w 0x23246fb89f91ee6 0xeac01241a98756 0xf340b68a128363 0x49c1ca41d3886e) (w 0xecc2168a130457 0x96e51283cc845b 0x98660f894b1249 0x108a134c5d50a09)) (q (w 0x2020e8c3db03a2 0x5e4171829d8086 0xf341e586950e2a 0x5e63a18741156e) (w 0x2efc5458511149d 0x366c43e89e91342 0xb1632687430dde 0x276a171c76b138d)))) (q (q (q (w 0x2b52173c6050906 0x42c64f42e9817e 0xbc65dd8a9d04de 0x2fb2185cf5502c1) (w 0x144450d431597c6 0x300218bc27d1376 0xcb456b4333930e 0x374c1fc8ae30876)) (q (w 0x27a21d0c3a70ed6 0x1d021e1c6ef1b36 0x14ac29d43c78c8e 0x14e21e7c45f19de) (w 0x1214006850d01ca 0x2af4231824904b2 0x2d2c41943fb88be 0x137426c84b887fb))) (q (q (w 0x9941a98166883f 0x1a9c57344298d1a 0x2472217c6e50476 0x1444e444558752) (w 0x2df40ac448d8d66 0x288c2ad8f5517c6 0xaaa1d2c34b074a 0x8142f9448f8096)) (q (w 0x14ce35a8af28a57 0x38922a7c5b11b6d 0xf8c3ee45858e96 0x1ddc16f80568b7b) (w 0x1c8c49d877c8be3 0x26322f9c0cb06c6 0xd5c75d4623913a 0x194e4a088948c7b))))) (q (q (q (q (w 0x872333c1231235 0x218c3f587830b5a 0x2d9411b801b1b6a 0xd8c0bd837e843b) (w 0x199a0bdc33b16ca 0x1d1c3fa466f8756 0x67a360c353081e 0x69204ac0951496)) (q (w 0x1ad402946cb97ea 0xbbc18982a30542 0x37dc32e46cd84a6 0x288a32ec3530ee2) (w 0x1b667aa827915f6 0x1e9a195c32b05d9 0x15b450346fb8e86 0xfac1f746ff88be))) (q (q (w 0x1c3647986ea87df 0x1f8c06785d91aa9 0x17660f28427064a 0xfd238ac1ab1b9d) (w 0x17a45388d791cb6 0xcfc00a87151916 0x50c1b489890e46 0x2c7c06581d906c6)) (q (w 0x18720a1c5dd14c2 0x17921fac4ed0b4e 0x179630e86190122 0x1c564c6870d12e9) (w 0x1a440a085450bed 0x1c4403a808912a6 0x20944388213064e 0x2dac2488d5710be)))) (q (q (q (w 0x126c3e584bd12fa 0x266c17e85a70b2e 0x1f8c06785dd084e 0x1244375432783ca) (w 0x365c52e8757099a 0xc9c3c1877f0c3a 0xc9e0f284271336 0x21f21fdc56d07f5)) (q (w 0x11fc34f449184a6 0x1da419944cd8e92 0x24f2199c7370ece 0x80c49e45458ad2) (w 0x15a63d9893c8407 0x24f22e3c5c71279 0x188449e456b8ad6 0x173e2e7893c8bef))) (q (q (w 0x24f2100c2011279 0x172449e41fd83fa 0x172e2e5893c8b93 0x24f22e2c5c51279) (w 0x17f449e45ff8bfe 0x180e301893c8bfb 0x24f2300c6011279 0x18b449e44f789ee)) (q (w 0x18a6314893c8c43 0x24f2313c6271279 0x159449e456f8ade 0x157e2af893c8acb) (w 0x24f2104c2091279 0x16ec49e45b98b72 0x17e62fc893c8b77 0x24f20fbc1f71279)))))) (q (q (q (q (q (w 0x7c449e41f583ea 0x82e105893c83e3 0x24f2103c2071279 0x18cc49e462d8c6a) (w 0x18be317893c8c67 0x1832305c6110c15 0x184427c460d8c22 0x13f630884fc89f3)) (q (w 0x1eea31ac6110f79 0x18442b946918c22 0x176e30885da8ae7 0x15d2107c611041d) (w 0x18442b845758c22 0x18462e38f188ae3 0xa32388c56d1555 0x1514199428d80fa))) (q (q (w 0x1e1e1d388d08667 0x14aa060c2050181 0x7ec3f9452b8766 0x1b661d986d88f47) (w 0x3b6a3d9c4bf120d 0x1d7c18147b5883a 0x5e0ec80168607 0xccc3ddc5c70f19)) (q (w 0x193c13b84cc8667 0x14dc30685c684ef 0x162429a47bd85aa 0x8240ae45898b02) (w 0x17b612b85ec8f83 0xcb456c8a510f51 0x1ec44ee84390876 0x163c0c047a9875a)))) (q (q (q (w 0x16342c787408f97 0x92470e88aa8b1b 0x195465f867b005e 0x1cdc4c3853b0e6a) (w 0x163e3b387691e4e 0x3c9c39b89ed0a75 0x345c44887670ed2 0xe6c00883648fab)) (q (w 0x163c0c181010162 0x2fc3b5872d0e72 0x1cdc29d88dd0462 0x261c3b387691e4e) (w 0x4dc3ea41018ece 0xa2c14d82570202 0x19ea080c2590492 0x3c9c39a8101197a))) (q (q (w 0x19d2080c7670ed2 0x3c9c39a8101197a 0x24ac080c7670ed2 0x40406b89128b1f) (w 0x2cbc2c7cb010b1e 0x228462d887a8fab 0xe043e288828fbb 0x36444d47c59776)) (q (w 0x8bc5d047f391f2 0xeec1328165055a 0xfac5dd8109077a 0x364473422f953a) (w 0x36f43ee42ad9132 0x1cb439c83148fbb 0xc5411782ac862b 0x1cd43f987dd0182))))) (q (q (q (q (w 0x2fc3a887370e72 0xa8413287c4845f 0x288c2aa805311de 0x10d40fd860d0aea) (w 0x327457a843303fe 0x68c0d28d7b03de 0x21f4241822f1c22 0x2c043b287690ed6)) (q (w 0x116c505858f0202 0x19ec23484dd09ae 0x8be05f87350dea 0x68c0d28af51e01) (w 0xcf400887f31c22 0x1cb439c80bf045e 0x163c08087690ed6 0x1bd433d84dd1416))) (q (q (w 0x149447c422f8e6a 0x8bc1b18729067a 0x19ec22181010ed6 0x1d9c26287350dea) (w 0x8be3ea88dd0ed2 0xa2c1cd81231121 0x8bc1188364855b 0xd9419e890286cb)) (q (w 0x2d9447743658ed6 0xab6118829b055a 0x2fc3f98b0d1105 0x19d427084dd131a) (w 0x1cd41b280d3055a 0x4043b5872d0e72 0x964124800d0462 0x24ac46e84a7045e)))) (q (q (q (w 0x2742080c7d50202 0x40452f422f84fa 0x29243ed41018b1e 0xd963b28962855b) (w 0x116e28785b912b1 0x252234c58b0c19 0x1e3204ac77502ea 0x1aec37541758c22)) (q (w 0x21b438744a789aa 0x25f4322850689bb 0x1d2c11744e1897a 0x1cac0558362845f) (w 0x141e17b86570682 0x2a52027c04f0549 0x34cc15045258ee2 0x155623b8b5704ca))) (q (q (w 0x3a0c211808d05a1 0x10f2046c34307ae 0x1b9455f42d18406 0x184665481748b1f) (w 0x19160fb820b0101 0x19d63a4847f0b05 0x34222a9c5ff0aa5 0x7dc50943db87b6)) (q (w 0x1bd61d684390876 0x1e1a3e2cd3f19b1 0x11023eacbe30416 0x102452d8a130416) (w 0x26f450882e08813 0x29bc0dc87730792 0xd3421c843b1426 0x4ac2ba41b9875a)))))))) (q (q (q (q (q (q (q (w 0x160428985830aba 0x17fa170c74d0b76 0xf2a2bac5e313aa 0xc043f04583944a) (w 0x17843e183bf077a 0xcf40d3872b0156 0xc061eb817a834f 0x24021dfc6ab1a3d)) (q (w 0x263a3e1c9910246 0xbe410a887f0036 0x108c4c6899f0bba 0x85619e83bb0842) (w 0xfac1a18c531541 0x12dc26b84b485f3 0x12d62e387888777 0x134c1b088fd0e19))) (q (q (w 0x2f4c3c18a970eaa 0x12de3188b870efe 0x34606886310d09 0xda2269c3b10bd9) (w 0x20200fc01f003a 0x48c0708c85025a 0x38c09183a4825b 0x135e2d28782874b)) (q (w 0xb6e508896705b5 0x284c19a816d04b5 0x1a162c989588bdb 0x385a3edc3ad11ad) (w 0x1f763a68be317d6 0x1df435e86bb077d 0x36ec19b43bf8eaa 0x37f4288831114da)))) (q (q (q (w 0x8bc6cd8317145e 0xc463a5827d1376 0x388a18bc6b51465 0xcde1fc8ae31da2) (w 0x1c3210ec8490439 0x1b8c36e8d631b0a 0x13442238da28d7b 0x197c3c1881d018e)) (q (w 0x1c7c3aa875706c6 0x1de2223c77d0e46 0x9f42c241918322 0x34dc24d4585874e) (w 0x2b9c36e83611b06 0x7dc50984388937 0xe9c64e87870faa 0x1f561f1817a83ef))) (q (q (w 0x151c23d883b09b9 0x29c43d087210eb6 0x23c30b44dd8bd2 0x12742688430811f) (w 0x1a7435284dd1af2 0x185c132870708ea 0x1c842a3868709de 0x46454f837d060e)) (q (w 0x1d743d0875b12ba 0x9ba218c5e914e2 0x134424e803d0006 0x1ac469a87d31026) (w 0x185c21887df00f2 0x1a1c34e84ef0d4a 0x151c132830708ea 0x1d743ad870706fa))))) (q (q (q (q (w 0x1e8454f81190e42 0x30142f4895d14e2 0xdf64b38b948007 0x2212218ce7711ea) (w 0x3dc07f800d10ea 0x1442b6816289bb 0x95c07589268ebb 0x1e864de8e771422)) (q (w 0x1e841d683b11109 0x20f447f47a191ba 0x233447c888311ea 0x276421847a18f42) (w 0x23e444183b101ee 0x13740354431919a 0x252c3a080bb141a 0x1dac1a68a210796))) (q (q (w 0x195421888dd00d7 0x14fc3a783d50f42 0xf8c1f5879306ee 0x38e430c40bb8006) (w 0x1d042c9852d0a52 0x1c44a58c450f1e 0xecc1e583cd1256 0x119c08344318ed6)) (q (w 0x41e3b586911216 0x243a218c4311121 0x269c4624107820e 0x271c4c382f30576) (w 0x1e4c49580710f1e 0x10c44a2835b0ed6 0x41e3c9874f020e 0x1c452682591c35)))) (q (q (q (w 0x13fc5b642f39256 0x1e3c48f89871db2 0x2244495807108c6 0x12142f4810705e6) (w 0x1dac3c9853f0e9e 0xf5405d833b1206 0xddc00183eb07c6 0x1c7c3418cea8177)) (q (w 0x3b452685ec820f 0x1440fd8159086e 0x224448f88ab0766 0xbce5ed89031226) (w 0x1ac0ee8b2d1109 0xbcc48188dd069a 0xde4083872b0ea2 0x2aa47ce82410212))) (q (q (w 0xfac1f183d50bd2 0xddc29f874f0006 0x1ae05d85010f26 0x151a05dc5431151) (w 0x41e2f48725020e 0x152205dc0bb0701 0x33aa0eec72906f2 0x15341c087210d0e)) (q (w 0x1ac08981dd0a92 0x2512035c0030bd2 0x1c3c35d86611b36 0x90613782130d4a) (w 0x1e443888130e4a 0x1a741f883f303c6 0x15243908ceb0e0e 0x7741c0826500d6)))))) (q (q (q (q (q (w 0x44c2a684750006 0x191c33b42f38bd2 0x23e047861886f3 0x57a1c0c2590a65) (w 0xa40d044318212 0x5b452684dd833e 0x7ec21b8a130bda 0x1c43c745298766)) (q (w 0x14a445585a51256 0x1ac2294c76b0b26 0x23c28085210912 0x34d427686b08913) (w 0x1ae43878ceb0e42 0x24ac038878f130e 0x23c03c88710912 0x17a43b585290c2e))) (q (q (w 0x22441f883f31206 0xf8c1f5806b05e6 0xf8c489800307aa 0x3fc45e406b8006) (w 0x34ec0478c6281ff 0x168c0ee8f9d1f86 0xfc41f985e90a02 0x7a2179c7530006)) (q (w 0x11ec30d87d90226 0x213441f870909e6 0x17a43ef87e913ca 0xdec343854c88f7) (w 0x77408386a70176 0x3d521bdc5e90006 0x2c1c4f24489865a 0x1aec0f484ed0226)))) (q (q (q (w 0x1f3c30c808f0c2e 0xfc41f983e30bd2 0xf540dc44ed8006 0x1edc00183e31226) (w 0xfac481879300d6 0xebc76741b98006 0x3b64361872a875f 0x165c2d3853709fe)) (q (w 0x1e5c1f884ed0b26 0x13ce2f4800303ba 0x14a641685a31125 0x2ea16dc9d905b5) (w 0x318c08386810d0e 0x17a40ee83f107e6 0x6e60dc88dc8177 0x44c0f180bb0a99))) (q (q (w 0x1aec3be41dd8bd2 0x37e435c870e8a5b 0x2fc08a89848a67 0x121c2b985330a6e) (w 0x21c467581dd0d0e 0x1e427f87211026 0x2e342a4854d125a 0x44c416880303c6)) (q (w 0xfcc2f4853f1126 0x6e4035800307e2 0x14ce67c81b8822b 0x13b427f85731ab1) (w 0x44c0ee8549090e 0x37ec5cb80030a7e 0x77629985e9022a 0x7a45d98ef108f5))))) (q (q (q (q (w 0xfcc1f185e90176 0x14b427740bb87e2 0x67c0b6811c83d3 0x1a740f4861b039a) (w 0x3ff424f411d8e0e 0x1acc08e41e988ea 0x165c3a983f107e6 0x220c43d808303d2)) (q (w 0x2ec047859307d6 0xc08a8dfb172e 0x17a429981dd110e 0x223c27f88a6823b) (w 0x474083837b0e56 0x221c05d808f0b26 0x17a46fd87530676 0x2e5c0ee80030a66))) (q (q (w 0x13ca047c1b9022a 0x14cc04784870ae6 0x2e5c2f48dfb0a7e 0x3fb4179408f822a) (w 0x45403585e90a52 0x21c4120869c8177 0x1c9423a86871026 0x15242a6807904ca)) (q (w 0x222408981e3171a 0x37ec383808f0176 0xfc41f985e9022a 0x3b62047c1b90006) (w 0xd8c6b984e119e6 0x36bc5b282390466 0x23e40fd8c151176 0x165c2d1890b1142)))) (q (q (q (w 0xf8c27685930b4e 0x23c19d800307d6 0x2e5c2f48dfb0ea6 0xbcc49540bb8372) (w 0x2ee035894f0176 0x2552083c06b129d 0x2e4c3f880df0156 0xd8c55a801b0d76)) (q (w 0x27142d3859706c2 0xc1f183f307e2 0x14640838dfb172e 0xcec04781370176) (w 0x2672055c5e90372 0x171c4e040bb8ade 0x1dac0ba40df8ad6 0x3146d78e44820f))) (q (q (w 0x108c17d8972822b 0x5d61fd8956823b 0x6e639f89351499 0x56c68d8175141d) (w 0x11fc25784c483bb 0x78e3268ce90cea 0x131402a871312a1 0x27ac4958961000a)) (q (w 0x144c2868515001a 0x2e320f4c2770e76 0x1312120c4cd04ca 0x224402880010776) (w 0x19340f1892b000a 0x7a44cb81090482 0x9dc23f8749083a 0x635289571e5e))))))) (q (q (q (q (q (q (w 0x159c2b086a91121 0x240a000cf2f0002 0xdfc1ea83d7079a 0x1cd41bb8109188a) (w 0x3b401a41e38e7a 0x3422e806904a2 0x394c6828069898a 0x1441ea83d71206)) (q (w 0xadc536829c83d3 0x34141e5816d001a 0x54c4084241879a 0x10c0fc82a9001a) (w 0x90453f8331009e 0x474741404380a2 0x28a413280431206 0x193c32681e303d2))) (q (q (w 0x231419d87350e7a 0x13e49b856f12be 0x108c08b86131641 0x26341eb82370cb6) (w 0x99402141178d5a 0x10e42d8a290212 0x394c682878100d1 0x10e028804307aa)) (q (w 0x1a612880ed0499 0x1a43b88a4d0085 0x3dcc08b8903141e 0x25443a1804f0726) (w 0x154455856f00a2 0x145fd827f1122 0x2514462833b1256 0x24dc79789570d4a)))) (q (q (q (w 0x94452640438002 0x22ac01b82a70482 0x5043b88a0f04ca 0xf5c4818b8d14c2) (w 0xc640f2895107aa 0x22441da808f0226 0xddc021856d0a8a 0x1a94462835f083a)) (q (w 0x449b8f2f12ae 0x118467c85388087 0x2202027c73f149a 0x1240068a85012a) (w 0x26241b080bf0462 0x148c45580498676 0x2314002892b009e 0x45e2888f2080d3))) (q (q (w 0x300a024c04f0091 0x29fc208841303f2 0x4763b880e11a0a 0x356c09a8f7302b5) (w 0x94407680651f82 0x1544a8811d001a 0x224402883770092 0x4d40e383d28093)) (q (w 0x13140ee82bb188a 0x17c27e85b90c52 0x107c01a84b910de 0x1a94003871108c2) (w 0x28a408c8d92806b 0x9ec0408083171a 0x5dc53682a504ca 0xbdc0278035001a))))) (q (q (q (q (w 0x24ac05f80c70462 0x22ac5fd898906c2 0x1a444880510092 0x231419d8377141e) (w 0x3cbc4ab86a5128a 0xd60218001126e 0xc8457f851f02b5 0x12459b82a48093)) (q (w 0xf5c352833b00a2 0x2634118899f017e 0x12418c88908093 0x10c01a890307ae) (w 0x67978001126e 0x131401ac25115dd 0x19472287910bae 0x254408e800d010e))) (q (q (w 0x24ac002889100aa 0x10e46282b90ca2 0x22ac5fd84671255 0x10e3b588c50086) (w 0x1c44221849d123d 0x3b24262810d15aa 0x24440389870916 0x16c59983210112)) (q (w 0xf8c1ef83e11956 0x224405f823107aa 0x26241b0817b1256 0x251419d8bfb0a46) (w 0x240c021876b118a 0xb3a021c0010602 0x175408a80499c3e 0x13e15c876b138e)))) (q (q (q (w 0x19401a85df0989 0x254408e800d010e 0x24ac002889100aa 0x10c45582b9009e) (w 0xc0448188c50ed6 0x2e1c318821c806b 0x8dc4c48db5000a 0x10e19d8361047e)) (q (w 0xbb41e4816d14d9 0x6742fd84c50576 0xae47ac800d00ca 0x1af4223404f8ee2) (w 0x24ac02788ab00b7 0x8dc11f83d50086 0x5ec4a880bf0462 0x253c3ea898906c2))) (q (q (w 0x41808903006a 0x6462833b128a 0x263c2b58211127d 0x1e0c43b85930b56) (w 0x1d142ba8e9e806b 0x9c43458937094e 0x358c35582190426 0x231436d84910906)) (q (w 0x8c4474891f0caa 0x1efc2918891006a 0x261a021c0010caa 0x233c5578e1b00da) (w 0x44628043129e 0x2542021c8ab0462 0x1efc02182131cf2 0x432a88ab018e)))))) (q (q (q (q (q (w 0x2a1404a40438036 0x1be42db84c506b6 0x254202fc2b90b9a 0x5ec3ea83d5009e) (w 0x8c405f8043118a 0x19618089028087 0xcec5b283630086 0x248c3ca800c8087)) (q (w 0xae4080825f0bbe 0x168c0fe87ee80d3 0x262405f84b70b26 0x44628069129e) (w 0x2fec45580051122 0x603280431256 0x1aac32485af123d 0x31cc1bc86770cfa))) (q (q (w 0xc9426740438d4a 0x9f423f86a280db 0x3cbc4da864d0e26 0x21e3a386a512ae) (w 0x4662e585bb0989 0x1e342c985cf1835 0x5ee2078e5482ef 0xedc4cf80bf0351)) (q (w 0x3924722878a833b 0x8ec0438d5283bb 0x31cc08a80c511de 0x1e3436d85c31316) (w 0x368445581dd0f16 0x5de451895102ee 0x8cc4c7806d1c75 0x1520eec98d07b6)))) (q (q (q (w 0x1428c8b010202 0x39740c6893683c7 0x11bc1d58b210b3a 0x19dc33d86b50886) (w 0x13144c686490462 0x177c47785931206 0x233c4918c9300d2 0x224428c88c50002)) (q (w 0x22ac4a88777000a 0x5dc4518cab1b42 0x145c799406983c6 0xd4c58185c3098a) (w 0xf7c47787470a0a 0xf540f38f590f9a 0x14640368421084e 0x78c38580051122))) (q (q (w 0x14142c98d96831b 0x7544778423084e 0x8cc4c7818d1a16 0x28342a88194831b) (w 0x3ccc1e2800d0102 0x28b436a82c1057e 0x307c4a184c51eb2 0x23bc0bd8747081e)) (q (w 0x6341b08b650672 0x18c40ee89030e16 0x224428c806905b2 0x36844558951000a) (w 0x78c0bb88a31956 0x178c0418f2880d3 0x10641e28081089e 0x21c36a82bf18ce))))) (q (q (q (q (w 0x25dc11d83970d72 0x30a44278631067e 0x254420783cb05b2 0x240c4a189a70672) (w 0x23bc6d088ab168e 0x5dc4518cab1b5e 0x21e034894503c6 0x4be26285d7025d)) (q (w 0x13147b182430101 0x59c095814d0c16 0x250c0438d031242 0x1d1c207817b0796) (w 0x23bc05f89030672 0x36bc72f8b47134e 0x25440028891059a 0x228c6558da11156))) (q (q (w 0x1a44a281e302ee 0x13140768f82810f 0x25a40fc800d02f6 0x2a5415c840f06a6) (w 0x232c006414d823a 0xd5c1aa83ab0642 0x18c411882f71c76 0x240c4c683db033a)) (q (w 0x231400088ef029a 0x22ac0348945010e 0x228c4a88cab1b42 0x1444881e302ee) (w 0x36c28d897480d3 0x21e3ac833d06c6 0x36e034894f0422 0x1444880e11191)))) (q (q (q (w 0x2f5c45580dd12a2 0x1c520a6c33d00d2 0x16b42cd872b0c86 0xd8c25b80870192) (w 0x253c3ac833d0a02 0x120c34b408780d2 0x56c50b8047082e 0x7f406d800d01da)) (q (w 0x53419e8bd71156 0x17fc2ab873f16c2 0x1d1c4a788050aca 0x4ac03480dd12a2) (w 0x44778087126e 0x155c39b80051122 0x24dc2b285ff0256 0x144488805010e))) (q (q (w 0x44778747129e 0x11e03480dd12a2 0x32043c3ab1235 0x47415c8525142e) (w 0x14043889081b7 0x23bc03480dd12a2 0x21e02389030002 0x22ac2c981fd00ed)) (q (w 0x22440918843096e 0x2314034894f000a 0x11c481800111de 0x1e9c31a808700ef) (w 0x23bc2078747083a 0x11c48187710002 0x21e03480dd12a2 0x1dc55c81531235))))))))) (q (q (q (q (q (q (q (q (w 0x164c2d885a31156 0x253c0028891096e 0x231403480dd12a2 0x11c481800111de) (w 0x1a4421894e81db 0x4ac3058076829b 0x149472980db00f6 0x21c076814d1156)) (q (w 0x240c20783530ee2 0x231400088ef008e 0x3744a880051122 0x1a44a780d100d2) (w 0x28ec7318902808f 0x171456f84c5001a 0x256422d8ac50b26 0x11fc094842f128a))) (q (q (w 0x15ac4e18bf10aae 0x1a6023892b0a1a 0x10bc5e486851289 0x1a43a2874912a2) (w 0x11c495856b0a1a 0x1214231894480d3 0x4023892b085e 0x164c388896480ef)) (q (w 0x1b6c28887831842 0x26643238a8f0e82 0x21e2b586af08b6 0x21c06dc9a71289) (w 0x1d0c48181b90ee2 0x1f544a880770fee 0xcec023892b00d2 0xcec06d40698002)))) (q (q (q (w 0x1d0c0dc8771010e 0x1f543fb89511206 0x4023892b00ee 0x2f241c1894480ef) (w 0x1dc2ff8951147a 0x4023892b00d2 0x944122800c80d3 0x1441d589e71b56)) (q (w 0x16a03bc6a502ea 0x16e6a8823f046e 0x16c4a2825311d1 0x11c49588c500ee) (w 0x21e03488ef1156 0x181423184850f85 0x103c3e340db80a2 0x25d44a8827d1206))) (q (q (w 0x25145e68a3d085e 0x11c49583ab01b6 0x1a603488ef010e 0xeac4778daf0001) (w 0x3c477989450176 0x15ac03485c903fa 0x240a034c0471256 0x17240fe80f10fde)) (q (w 0x231402d88ab0ca6 0x24ac4a28f2f1b66 0x16e034891f008e 0xc4413a84771035) (w 0x240a043c7310756 0x2ee1248111011a 0xa4c10381f50101 0x23bc19d80bb04e6))))) (q (q (q (q (w 0x347938937010e 0x310c29b8a091066 0x107454989c10a7a 0x16c034891f0ad6) (w 0x25f205dc0471256 0x8cc06386e91ac6 0x2d941b186fd0472 0x1ae445580010676)) (q (w 0xc44369822e81bb 0x1c7c214890281db 0x2f243bf8a3b12a2 0x1aac173893708ee) (w 0x37447783ab01da 0x17142e485b9098a 0x11c495841d0b26 0x37602d8069123e))) (q (q (w 0x35cc076c23912f9 0x167c391863f06d2 0xd8c35584770b66 0x12045208bc51b0a) (w 0xd5413a889f126e 0x84432a891f0756 0x2fc07888ab05ca 0x2a4c4e080bb001a)) (q (w 0x16c034856b01ba 0x5a202dc0471256 0x9b40d9880d0ff6 0x64345813d030e) (w 0x2c8c6b184a7002a 0xb5c5e287bf1b22 0x17cc0eb84270efa 0x85c58f85dd0a46)))) (q (q (q (w 0xd8c393872306d2 0x17144ac40198196 0xc5c39d8649098a 0x1aac48f854508b6) (w 0x24ac1b482310032 0x17cc4a280cb008e 0x1efa00cc05b1122 0x24ec16b813d002a)) (q (w 0x1c8c523877d0212 0xf5447782170672 0x148c2ee836906c6 0x75c00c8b23084e) (w 0x6602d88910196 0x240c47786891375 0x8c4288898d16ca 0x268443e89e9001a))) (q (q (w 0x12044da40699b36 0x28c4cc805f0e06 0x293411880bf098e 0x240c1b083630b6a) (w 0x1c8c3a887570eaa 0x1e0c3be897512a2 0x37c403486db156a 0x1ddc4958d9b0c8e)) (q (w 0x2fc3f7405f9156 0x1c8c29283630402 0x28e55a877d12a2 0x1fbc44081f10359) (w 0x21142bb8e1f0177 0x28e05186db0dc6 0x23140008a0f11de 0x22c46da8da51206)))))) (q (q (q (q (q (w 0x177402f89450c46 0x22ac2e4805b1122 0x17e023892b0032 0x28a06ecec71625) (w 0x17744588db50572 0x431188ef1206 0x22444a2842f118a 0x6445585c900b6)) (q (w 0x28e02f80471256 0x8e4370857712f9 0x4444628465098a 0x8c413a82b91996) (w 0x3ec0748369001a 0x2ea09ec6db017e 0x1d8a04ac2b9012a 0x2baa05dc25908d6))) (q (q (w 0x106c2a289371dde 0x5362e4800d01ba 0x92413a8a9b1995 0x16d42bb80bb029a) (w 0x4f404a88c50dc2 0x2a5c477890309aa 0xce419d833d067e 0x1b6c49588ab0b92)) (q (w 0x152424e8478812b 0x15e427a8309060a 0x21fc09c813b0af6 0x109c210877f03c2) (w 0x2e0416b89090eae 0x263c41f883710a2 0xd8432a8edf0f7e 0x177404a8363019e)))) (q (q (q (w 0x11c00c805f0146 0x24da09cc05b1122 0x15142af891f08ee 0x190410980dd0d1a) (w 0x4e209dc5c90422 0x2ec09d87bf0dd2 0xd8c1b080bf019e 0x16c44885dd012a)) (q (w 0x17c00c88ab0b92 0x11c49580a30caa 0x15144f7405b8db6 0x16c35286ab123e) (w 0x6445585c90db6 0x28c02f80471256 0x1cec124831680b7 0x247c2a2895901ba))) (q (q (w 0x172435286ab1be2 0x37635a83ce812b 0x157c28687450aa5 0x120c24a8477126e) (w 0x132c26880dd123e 0x1e0c05f82310b6a 0x1d544a8836306c2 0x1df455a87230eae)) (q (w 0x22ac2e4805b012a 0x17c023892b0032 0x126449b40198146 0x1340db89a880b7) (w 0x1dfc21389930eb2 0x13600c85ab03be 0x22442a48b03126d 0x124c0d981b711de))))) (q (q (q (q (w 0x13c46288b70ffe 0x108c1fa83d505fa 0x64023892b084e 0x1d4c4a887570e42) (w 0x17e3918363017e 0x25616b8e47116d 0x28e057811d1ff5 0x14e42e08a4d1e79)) (q (w 0x14344198745158a 0x11dc37d40af8ac6 0x24dc2a4854b0bc6 0x108405383d5015e) (w 0x231411980950fd6 0x7940ea88910146 0x18d4023892b00be 0x22ac20e87770032))) (q (q (w 0x1c843a88231009a 0x2fc3a989510eae 0x6e39183630036 0x23a44cc83271121) (w 0x1d4c00c80471256 0x6c48f405f8eaa 0x33ea00dc23100be 0x33c25387bf16d6)) (q (w 0x165c2c387e30bba 0x1df400c877f0b4e 0x8e422b8aa680bf 0x358437588350fae) (w 0x20cc49b83bf08ee 0x1aac02f889101e2 0x169c3be86db10fa 0x643bf85930b2e)))) (q (q (q (w 0x22ac023892b0caa 0x19f2026c231009a 0x247c35a845f12f6 0x8c4023892b009a) (w 0x1d6400d8902809b 0x1361b0801b809a 0x1df405f86db0be9 0x22443bf85930fc6)) (q (w 0x6435a845f01b6 0x23bc39180471256 0x1a2a02fc04d0676 0x161c17e84a71aea) (w 0x266c0f280391972 0xcfc19d87270caa 0x1a435585970682 0x6c1b480bf0176))) (q (q (w 0x1dfc2c9877d0db6 0x24ac00c804d0e46 0xe602f891f008e 0x20cc00e801300b5) (w 0x1aac01c88910fd6 0x2fc36d80bb00d2 0x164c2d583690efa 0xd0402f891f0efe)) (q (w 0x6c0268723067e 0x4e00c80471256 0x1b7424d85071ac1 0x1dfc35685a70efa) (w 0x7600f84528037 0x224201cc5071b05 0xe432c80771aae 0x20d42d388ef003a))))))) (q (q (q (q (q (q (w 0x1dfc3be88c50002 0x11c4958da51c02 0x4c4a2801b123e 0x1af43c1401b8032) (w 0x13c45585ab003b 0x23bc11880bf081e 0xd841b189511206 0x1d4c3ac88c50002)) (q (w 0x251400d8da50e46 0x11c49580190026 0x31c17b8d968027 0x25140ef8b331326) (w 0x9f425482a48033 0x197c35289571e5e 0x2b5417a844314da 0x391434882d50a1e))) (q (q (w 0x25144e385d513be 0x6e462871f0ea2 0x35fc3ad876103b5 0x16a4410882b1726) (w 0xbf417b89770b32 0x2ccc4c980c70032 0x24ac20e801b1156 0x8c4009894f008e)) (q (w 0x2fc1b08237047e 0x269c00088ef06c6 0x5a200cc9450e46 0x12ec2d4818b0772) (w 0x35fc3768075010a 0xbdc3fe882110d2 0x2ccc4c980c705fa 0x1afc4e388ab03be)))) (q (q (q (w 0xd841b180190db6 0x253c023892b134e 0x1d4439189450026 0x39140bd86908033) (w 0x23dc3b589c706a6 0x50200dc5d51206 0x142c04489530a82 0x1cac0d384270f92)) (q (w 0x224431b81e50bba 0xcf41db81a90e82 0x391428785770e8e 0x2fc4628765138e) (w 0x23bc455801b133e 0x4c4a7841d0002 0xa8201cc0471256 0x230c13c820f02ae))) (q (q (w 0x29e4165859d004e 0x2b5417a8a6d0072 0x271c72282d50a1e 0x8fc11b80bf0eca) (w 0x26344cf89510462 0x175400d83b71d56 0x11c495841d1156 0x23bc4628013129e)) (q (w 0x155413e401b8002 0x11449b891f0542 0xd5c00689b3126a 0x20c04889f90e7e) (w 0x8c41d587990e5e 0x2634448895112e2 0x24ac58f8eab03a2 0xc8400088ef008e))))) (q (q (q (q (w 0x6c4c98b3305fa 0x5e201cc9450032 0x163455b82610d26 0x1e3c722810d0a1e) (w 0x25a434889870e8e 0x1dac1a983cd08ce 0x264c1ea80391206 0x231400088ef0036)) (q (w 0x24ac009894f083a 0x6600c8945008e 0x198449b8b571b31 0x1e6458181b10832) (w 0x25dc4488d75106e 0x32c19082fd07aa 0x11c599899301aa 0x2d1c4818e5f0476))) (q (q (w 0xd0419f87270672 0x646d788ef134e 0x131c6d1401b928a 0x208c356801f0e02) (w 0x1b6c2078d530cca 0x22ac32889c70d22 0xd04477876b0036 0x240c19c8727067e)) (q (w 0x8ec5a389a71b5e 0x24ac20e8019059a 0x2514009894f008e 0x261c3778ac68033) (w 0x6e49b845f1dfa 0x2b444778a4d00c9 0x191c3a489bb0e82 0x143400d891f0d56)))) (q (q (q (w 0x404023892b126e 0x1a94009894f0032 0x261c28782fe8037 0x1d0c1628043149a) (w 0xc044a882311206 0xb940358b65017e 0x191c5208ad111de 0x253c24386ab0902)) (q (w 0x64023892b0026 0x6e00d853f0d4a 0x8c465f82e906d1 0x19544cc83c313d2) (w 0x17542fa401f88be 0x32c56a88ab018a 0x4c4a787e3017e 0x247c22f86a50caa))) (q (q (w 0x64023892b0036 0x22440ba801e8073 0x1a9400d891f0072 0x4c4a780471256) (w 0x36c477401b8032 0x24ac3f3823116ca 0x254200fc019008e 0x240c036866f1f3e)) (q (w 0x39d4462800d11de 0x9641248b65131a 0x2ccc00c823104a6 0x35d413889368073) (w 0xcfc06a8b030362 0x23bc48183390e4e 0x2d944c6836106d2 0x264c1ea8b3305fa)))))) (q (q (q (q (q (w 0xeac22540439b0a 0x2544477866f0e5e 0x1b463a89031a16 0x8cc11c898f03ba) (w 0x2ccc1908993064a 0x247c02180391b0a 0x123c5f6401f803e 0x23bc6f6873d0756)) (q (w 0x231400088cf148a 0x4c4a78039003e 0xf5459983210032 0x4004520401f9326) (w 0x23bc1fb8d450756 0x108400c8b65131a 0x7540f38079105e 0x18542a44039884e))) (q (q (w 0x14241b1849d014e 0x263c614840d007a 0x20d411882330472 0x9c4520403d8fae) (w 0xe44778727060a 0x108400c8b6506c2 0x240c13488ee8073 0x38ec1ef804392a2)) (q (w 0xe401e87cd18ea 0x109c21081d503ce 0x120407881370caa 0x28dc49b88bf123e) (w 0x24ac2ea8c93118a 0x253c00c8101008e 0x10a01cc01b0026 0xf67cf8d0b07b6)))) (q (q (q (w 0x29041378b8d11dd 0xd8c55380a708ee 0x8e44c78c29081a 0x20d432a82310466) (w 0x1942021c80f0fae 0x23bc48182690d22 0x1b40218b65131a 0x231401c8323007a)) (q (w 0x324c49b8481123e 0x175451b88bf01e2 0x107409b801f1156 0x6408080471256) (w 0x7e00d8013129e 0x324c46285d900d9 0x32c45585d5007a 0x108c3f1842705fa))) (q (q (w 0x404023892b03ca 0xf6009894f0032 0x6cc0db8d6d126d 0x754477842305ce) (w 0x2fc021404d9a16 0x400c56e898d133e 0xddc1d582e7126e 0xc8c2418013129e)) (q (w 0x247c026806d064a 0x6400f8d9b0d6a 0x24ac01e88910036 0x28dc455404f808e) (w 0x1f9402180c7126e 0x23bc1728b65017e 0xc8c2418013129e 0x1ad448f804d00da))))) (q (q (q (q (w 0x6c00c801f1b36 0x11c495803d1122 0x10c4c6890280b7 0x22ac4a880f104d2) (w 0x13c49b89932006 0x1b402d83ab05ce 0x120c009894f0646 0x366c35a891f009a)) (q (w 0x224400d8019003e 0x10e023892b007a 0x10c59980391155 0x25c201cc03d1122) (w 0x24dc0268477084a 0x1ad46cd891f05ce 0x22ac599899305fa 0x446788ef138e))) (q (q (w 0xf4448801f0072 0x24ac00c81010036 0x66009894f008e 0x391425a89311955) (w 0x267c05f82d51886 0x642e3833d131a 0x11c4958013129e 0x207c61a8d1a8037)) (q (w 0x1dac764848b0de6 0x253c2e3801b1206 0x447788c50026 0x64023892b0ad6) (w 0x22ac15c80488003 0x3b246558e4507ca 0x642e3876b08ce 0x11c4958013129e)))) (q (q (q (w 0xf7410a401b918a 0x1e443a88cab003f 0x253c00c85c70f1e 0xe6023892b0026) (w 0x1eec655875f003d 0x6401c8e450ed2 0x11c4958013129e 0x240a00fc0011122)) (q (w 0x4448801f0036 0x1d2c1c290008003 0x293463882e51caa 0x24dc33680bf123e) (w 0x1ef422d8f031626 0x17dc2fc85890bfa 0x143c61887010bc6 0xb342e384bf0986))) (q (q (w 0x60c30889c70002 0x24ac3288cab0ed6 0x64009894f008e 0x15147978d528037) (w 0x314639823b0fda 0x171c4e386db0036 0x4023892b0032 0x6e009894f0ed6)) (q (w 0x642e3823b0fd9 0x253c00080471256 0x35d200fc6db0026 0x37a413883690472) (w 0x1c8c393833f0682 0x1d344a8893706c6 0x41bb874b124a 0x19b4526874105ca)))))))) (q (q (q (q (w 0x247c29a8f03017e 0x31422d850f05aa 0x642e3801f128a 0x253c3b580471256) (w 0x6ac56e401f8026 0x2c8c4c48323064a 0x224406583e51396 0x64023892b0ad6)) (q (w 0x240c00d88ab0002 0xe62e3878e8037 0x11c495801b003e 0x4c4a780190ed6) (w 0x7e180801b9206 0xf600d83450001 0x4c4a785c707f9 0xf4448801b067a))) (q (q (w 0x10e00c80471256 0x1bfc06280bf1051 0x15ac32a8ef308b6 0x2512024c5c70e22) (w 0x4024804d968e 0x24ac01e88910036 0x4c4a78019008e 0x2a4c043800c8093)) (q (w 0x14dc62189a7128a 0x12448f8363017e 0x15ac06f8043126e 0x7c477803d1122) (w 0x171c000801b067a 0x24ac009894f0032 0x4d2000c41d008e 0x56c4e088330752)))) (q (w 0x13a403d809d02c6 0xc7409840138a7a 0x28bc01284810096 0x29043e1822f1322) (w 0x6e1d58f2f0d56 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,532533),(1,572010484828979255),(2,5704785945),(8,102266795630643),(9,4462664967283350311875004935118996),(11,30226724546072329909936153),(12,6510092341),(13,900820541056557129),(14,37782658519620356768309277),(18,855785096552530022),(26,567040918937865340791470309380),(28,1139548160517644384),(29,9372013459666677833792),(31,29319845709387882234544132),(32,98959737724953),(38,125348285423661),(42,1026937271796375576),(43,77078318979195458072092697),(44,140203637866554),(46,1139541012147339322),(49,8117490718327281189009),(53,1139480531223371831),(56,130306422603834),(69,247715023881969684),(70,68723839295543),(71,684616968858951735),(76,8560149538896270860433),(77,100617461989524),(79,972894629782790297),(84,38385682434769485039968277),(85,69825498636343),(96,936854835633987724),(98,139104127500388),(104,68725181423661),(107,116556756066369),(110,8449599694788474732692),(115,1148548211335979072),(117,117110136389781),(118,262470491963585762160642637842),(122,1017916331868324003),(124,9445602263284059578521),(127,76473007690320083976364165),(128,16980599013),(129,64080189707046046227693714),(130,4787193424461500967333861310832772),(131,9445872479255795499036),(135,8634071634176657285298),(136,1058448727910678691),(138,1139541012482809909),(139,959382732597141666),(140,139103926198368),(141,19647000130799861454086173),(143,9445872513889807802388),(144,4624845003556936266237876657873032),(150,63475394755841556644831379),(151,76473782516624320386801812),(161,4685909879074010144793),(164,968362990595399812),(167,977387234293719193),(181,100067638419481),(194,2109620691987591973784272165289988),(196,9445872497405589692564),(200,8154330178123652669597),(201,6789185531782209126533),(205,9445881513952169935035),(215,571991241227755547),(216,855784546460967014),(218,1787958192144269316),(221,963858841145106578),(222,454914145604149284),(223,5192928283521803565765178365952144),(224,106114751619223),(231,39383146286142990694779686161126424709),(233,619028357324091565614206025885),(245,46732801245213),(246,125907236061286),(251,139101174423648),(254,88521223381088),(257,106113677893728),(259,88520954880096),(260,106113677860960),(261,106113677795424),(262,824247802519543940),(275,12215033909),(277,7010591510957521100953),(278,9482495749231985606809),(293,8707705475438841536675),(301,9224241334399142150288),(302,1031427131153162388),(307,9445881522749270048958),(309,968378385771700377),(317,11745419366),(318,12282290278),(320,7121267459704650645606),(321,819750800901554279),(323,77380587633793002098991124),(326,139648782508177),(330,1139527816666636384),(342,75565981266202486929530982),(343,571991241496305699),(344,12282405012),(346,963804408809168921),(348,102815948365981),(353,9408979017505581834342),(360,9445602264932790018144),(361,562982392571469850),(362,1139531116745236628),(365,117110337872029),(366,2048763558144870112939274641022996),(367,117110270763165),(368,626464461110578422127183577271),(369,1139540462392533149),(370,12214247444),(371,968391030155190375),(373,1153027620029792413),(376,314467599763850286836614373380),(379,1787984580960362514),(380,2576128480785775832813242301956100),(385,69822948196399),(389,65289115531160426537730184),(390,8560320675683184582789),(394,1130509621624250512),(395,1031448573777617060),(396,391847256133115929),(397,9445881521099733590183),(405,58337570657905630082474124),(409,1153060607123595360),(411,5071080302292153055832563072155805),(420,1148522370933645475),(434,140204712886465),(444,1062977070777532518),(446,106115019997330),(448,125909249630341),(453,8191322751510859112615),(456,101167217713284),(458,855785096552431766),(459,3726679198787327926308),(462,9076667379610375471257),(463,6863008549520194969746),(464,1153060605781303479),(466,869295345544405139),(471,7121298995898702078105),(482,1148548761762881719),(483,9224480048271284650086),(484,104466155389082),(492,65289927228437015951573145),(500,32439284260889),(502,9224430487233363329187),(503,559602701007230947995849023543),(506,563003284903239712),(509,1031441426146336871),(516,9445881489759961284704),(517,8412670159699074383969),(535,563006585048571949),(536,7969822186296535220247),(546,98530627521422909741015048),(547,309517654655852323745789353988),(550,3837377684774920298501),(554,968384433756758169),(564,1144036911503073377),(566,1062944630352420928),(574,68725584338964),(575,118210990497894),(577,13423403111),(578,14362927207),(580,106114751668377),(582,905329640255725670),(584,129757741424742),(587,454916894383251476),(592,98961751203869),(593,75565981135568407163469971),(601,8560226109437932273733),(606,222658218901580),(612,69825297080375),(617,125906229338259),(619,563009333559468061),(622,990879889489084549),(632,12349513881),(635,114912455172192),(636,114912656949345),(637,68916741670855888258506900),(638,114912656490593),(643,14647264293610085326885),(654,563003284097572889),(655,83017289097269),(661,972883632652976273),(664,66801010733993954571919496),(674,119311307448416),(677,47833453600787),(679,563009332753702932),(685,869278850789572753),(687,119311441764448),(690,119311441272928),(692,141304358510688),(693,119311307055200),(695,119310501748832),(696,977398781112287329),(697,977398780306587745),(698,9408843898512449478685),(705,9224241334399142281360),(706,106115422937190),(707,4612235510911798190105),(710,1108009767845380251),(711,563006585048506404),(712,959369537115234406),(714,1837537371403755565),(720,9076766462650938220691),(730,32040076413534074370097180),(733,139103053766752),(734,572025878998425655),(739,139103053717600),(740,121510330343520),(743,139103053258848),(749,8154442781860312612961),(750,3556974611),(752,27202085455049552476389380),(754,262472608174219037550970257440),(757,6789090952341407989793),(758,9224241334399142338717),(759,102816485318677),(760,631413802013934479340923789337),(768,122609976205408),(769,140202699120736),(773,1004422578033639521),(774,1144036915529629793),(783,16040419431),(784,141301808504928),(786,60480052568134),(787,141302076940384),(789,9445881521096176894135),(790,9445723876418527690848),(791,8191345279406278180960),(793,9445732885816805687392),(797,101167217713300),(798,9076626847212990832787),(802,106114550341728),(806,15772442726),(814,9408681751889541603472),(819,9408681751889541537939),(831,628939434347187993419564957849),(839,90720582148242),(840,141304291393633),(842,131406874599526),(844,76775866397583089014980710),(845,9076870068534930358374),(847,9076843043636752203878),(848,4612122903329062101017),(849,9076870065235590168678),(857,15638012006),(859,128108407095399),(864,1153061704890245223),(867,130307430506668),(869,5903665250101810405435),(870,4787215698616868668629395648413828),(872,77380661402828574096343218),(876,7121267467951726141593),(879,1139527814250217536),(885,4021867644610805334060),(888,391848905669009433),(890,1153027620231094368),(894,4612172437427270819869),(898,125906363785364),(901,1139548160047816861),(902,269902968419188923580549472274),(904,990909029500002437),(907,139654017663079),(908,131407344418919),(909,572010484828979259),(910,38385571736290644273176597),(929,17114783846),(932,16577650790),(933,16577388646),(935,1144050109400924263),(942,7859218300091178885268),(950,1148557008100139191),(951,1148548761561784510),(956,7121285480700766822554),(957,68726658211932),(963,140750441865376),(973,125357748953229),(977,8117526765266242052236),(980,9408978994413220307047),(981,7674638256168789745804),(983,14610384315711524388909),(985,66499000594976588248023172),(986,7121222423156741546037),(987,141304291885153),(988,869294244891959449),(989,1153060609606721632),(990,628950012743284556450109833364),(991,3689546993468761587716),(992,65289115531148881464295520),(994,12349513885),(997,1130505771655848082),(998,217706389553168),(1000,69823350890528),(1005,14295769269),(1006,7932969247590541836432),(1013,25388696716618210033680388),(1020,70124486552012696202944549),(1024,20272937941218944043462400363630657554),(1026,68725986992187),(1027,9335110950025614958756),(1028,9261296970277437530260),(1029,69826370822199),(1035,65289927305007551975219255),(1038,68726725189661),(1041,1067482317055287474),(1043,99517413433497),(1048,1139532766214004890),(1052,69825498669118),(1053,3252551),(1056,46733204037657),(1058,217710416576588),(1059,7121285486199331594393),(1060,2535571103424877847793002120101892),(1061,1482905),(1067,572011034249224245),(1068,4095636601008636149803),(1069,34088551882774),(1070,122608030015634),(1072,990909029164671124),(1074,4320608862524291282464005604655240),(1075,562996686222499865),(1077,486445941139071012),(1081,571989591960363043),(1082,12953493667),(1083,217711691792413),(1084,1107991623756079261),(1086,129757741351014),(1094,549493036850831410),(1103,7932928714643804045465),(1106,117110136397981),(1113,9335106460721517985940),(1115,37782252619199738525622302),(1116,140754468700347),(1118,76473007690320083976093829),(1127,130307496837164),(1130,1153027620029726873),(1131,14295695541),(1135,250093207781356223753292554260),(1137,1153027620231119023),(1141,7121285480700766822549),(1142,454892702778368020),(1144,64987179224166896868991112),(1150,562996686222671917),(1154,5704687621),(1160,46733808017427),(1162,7933005281333618090132),(1163,1126006022265561258),(1164,81919790997589),(1165,1148520721666203798),(1168,1148520721598955670),(1170,1148542163887808695),(1172,99517748945029),(1178,959382182840967301),(1180,562999984757383188),(1187,8707894647516260761732),(1189,125359560679527),(1190,1153027620029595801),(1195,15301681255),(1197,9335160511064274591925),(1203,12148056210),(1204,1058450378587562157),(1205,454892702778204165),(1206,106115422920852),(1207,101167217918125),(1210,8389492795),(1211,224852409729028),(1212,869295345275969638),(1214,3911115109376611991556),(1216,99517749035029),(1217,7121163872514973270152),(1218,30240126828564),(1219,139103926198485),(1220,3691421716),(1222,3959857188),(1223,218255339962372),(1226,105009870544925),(1231,3959857172),(1234,7932955736791659724959),(1235,55528894382125),(1237,9408965492959381577830),(1240,959366238378950813),(1243,562997787881611284),(1244,116006664814642),(1246,102816686710948),(1247,68727664713757),(1248,990910679572750483),(1251,1139548160517644445),(1254,99517815996548),(1255,140754468610253),(1257,9335160511064274591922),(1259,436900846606229533),(1260,117110337872019),(1262,140204713017537),(1264,7121267469050499432550),(1265,9076761955752708694168),(1269,8781695138458540515430),(1272,56631627382820),(1273,1148557007496159389),(1274,436895897662758932),(1275,64382716314343088936083592),(1276,1148518522240049296),(1277,11878793260),(1279,77380661402820878118953063),(1280,27204003916433218269806615),(1281,1108011415703437414),(1288,12349513891),(1289,12953460894),(1290,1044941228704391304),(1292,74355727132375418508853392),(1293,8449437544858575323238),(1294,855785096552407190),(1295,855784544783220838),(1297,106115154436246),(1298,106115691405456),(1299,1139515171880231093),(1300,34088551882790),(1301,1153061705292906656),(1303,1031425482019987558),(1304,1107986675685154966),(1307,1139528917520195737),(1308,68725986992148),(1309,8389361723),(1310,69827377799213),(1311,9335160516012076843110),(1312,125907370434662),(1313,824258249557721190),(1318,12550824068),(1320,131407545745511),(1321,7010591510956984156304),(1324,1044936280432205960),(1325,140200686117008),(1327,16980598988),(1330,101167217746067),(1333,68916741670855885104251017),(1338,7121271969902220304520),(1340,12282388612),(1343,140200551866512),(1344,102816686710957),(1345,9408708773487305965718),(1346,8154420250116200046739),(1349,108312969625746),(1350,9335115476717939490980),(1352,1126004372998037667),(1356,65289927187904619238072468),(1358,69822948237334),(1360,571991241496346666),(1366,499958389490360388),(1369,32439150084116),(1370,8523849836),(1371,77078097870493995576549554),(1375,59380540940324),(1376,1153027619291373721),(1377,1153027620230865041),(1381,55616233081580814252646462),(1382,824254399589310608),(1388,122607426191521),(1391,995382389537726610),(1392,140754468626603),(1393,1126006022265561242),(1398,7859236301295347466380),(1402,119859250946199),(1403,8707786537483153735837),(1404,9076653869361651925155),(1408,16980598910),(1416,7932955736791659724953),(1420,3726679198787327926301),(1422,7969961829224420925593),(1423,32439150026777),(1425,35738288889881),(1426,968375087236694163),(1427,8117540287063797440674),(1430,125907034874034),(1432,50583374045204),(1433,53330676416541),(1437,9334975835989278490781),(1442,959369537316626589),(1443,55529297059885),(1445,9999654962),(1447,9999704117),(1448,391843406298685460),(1452,391847256133091353),(1454,50583239548948),(1455,4612122914324044087316),(1456,8191327264457341984921),(1459,67626139820052),(1460,68916889244808477934780557),(1461,3800475185030400983044),(1463,729669461565677700),(1464,89070979195029),(1465,8449410519962276364451),(1466,382835107532316680),(1471,35738087776288),(1472,1837537374759501869),(1473,7674638256168252833925),(1474,990910129817329812),(1476,959369537115160733),(1477,1112510068736827588),(1482,106115020128404),(1483,69827377766429),(1484,68725986779165),(1498,8560194574893215694993),(1499,8117409653533988520083),(1501,69822948237350),(1505,4990007617582793217391283436707893),(1508,8523849820),(1510,125352715067437),(1511,47834460635158),(1514,108310284697685),(1515,46732801359901),(1516,51989713908682455394680964),(1517,436896998315434013),(1520,77380661294717442282938542),(1521,106115691372688),(1522,9445602261633181343881),(1523,7822230225905956069522),(1529,106115691053114),(1532,1053962173867958469),(1533,46732935602205),(1534,12482682900),(1541,77380661402821425928536247),(1542,1053954475541373083),(1547,7121298996998213730457),(1552,75565907348601459046580370),(1553,619040748924423076706566578330),(1554,1067470223769706644),(1558,2576168109073645564602134200680478),(1559,8191327264458147430550),(1565,65289927187899670227787924),(1566,572008833883742228),(1569,1130524467246309524),(1570,117659959255191),(1576,101167217917989),(1581,46732801359897),(1586,38387305919409498815537198),(1587,1837526928593756245),(1593,139104127590618),(1598,139103993372892),(1599,69825498406943),(1601,869295894964731967),(1609,1139548160047939757),(1610,9482765963556937007156),(1611,141304224292990),(1612,141304223744064),(1614,141304224292960),(1617,490942942623146004),(1620,141304359002208),(1622,106115154485396),(1625,106115154485412),(1634,1148524020133961894),(1637,1062975419295498403),(1639,4787126566934298380170235278000285),(1640,99517816127620),(1647,68725181472797),(1649,69827377668125),(1653,572024230268117079),(1658,9076622342513851834518),(1663,38387305919409498479984711),(1665,128654404575399),(1666,1126004372997906579),(1671,125907034874004),(1677,117108861247637),(1681,55617007898880054526132370),(1696,77378373727311667429384349),(1700,963840145755906070),(1702,1044936279761002629),(1704,563005482315579421),(1711,869299194036617249),(1713,8389353501),(1714,8389402715),(1715,65289853441461269392728214),(1719,12148121753),(1725,106114550341789),(1726,3726634162791054221341),(1730,3557007379),(1732,454910296507981844),(1741,15638241382),(1742,7969817686545936883848),(1747,563003283292266521),(1749,64382716314359581811826824),(1751,55529028624429),(1754,8389484645),(1755,563009333223923732),(1756,119311374540937),(1759,68916741670855888258367620),(1761,7969822190145161576581),(1774,65289041744179733653012613),(1776,105011884277854),(1782,1112518865903722660),(1785,1107989974287311011),(1787,1148519072331612335),(1794,6789226074625692434568),(1796,999917328065290387),(1797,564567156693471053444235296900),(1798,1153027620231119005),(1799,8560158546095391252613),(1800,1153060608667132061),(1804,1153060609606901989),(1808,1062978720045375689),(1809,57430765657770610398552216),(1811,9335083922380335382668),(1815,3579060193705750372372),(1816,8449581680390569533588),(1819,463926292661215268),(1824,139104126533676),(1825,139104127500461),(1826,139104127500332),(1829,140754468692125),(1831,8117436673481881297029),(1834,986392784549593245),(1836,9224430488882630770863),(1839,55528894341140),(1840,486444290798067732),(1851,102816686710932),(1853,66498447125092136012382340),(1854,140754468946125),(1856,1067443828376248418),(1866,247725469846380563),(1881,436884901942714397),(1882,102816485318804),(1883,140754468831419),(1891,117112149655684),(1892,139104060407995),(1896,7121298996998213705881),(1903,1842001386934575125),(1904,869299193298264217),(1907,1026932878649893029),(1908,125907034890421),(1919,15089675361768039424004),(1921,990910679573217413),(1925,56220954281838906400981132),(1930,81915763957782),(1931,77380661420849021799080155),(1937,9224480048271284650147),(1939,1053968221517553861),(1941,1139539363417989324),(1943,15302459497),(1961,12818325536),(1962,106114550341785),(1970,64987621946024667173355673),(1974,959366237305086098),(1977,95668317429913),(1981,71637488915331101794599060),(1991,572010483352559645),(2049,55617339782617703767531593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1662489 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227c09582811ec9 0x159458c88aa803f 0x344a283d90326 0x288c140892b11ba) (w 0x7c1a58355145e 0xeac44f812b164a 0x80c0d2401f84fa 0x14844558593030a)) (q (w 0x14042248d7d0192 0x10dc1c48158807b 0xf449584fb029e 0x8c4017802b06ce) (w 0x3400780450542 0xd2c1ab835511ba 0x9f41d583390e7e 0x29044a2893712f2))) (q (q (w 0x247c00d801f0902 0x24ac2b5852a801f 0x1cac0068501005e 0xcf43518637044a) (w 0x259c3ce88dd0e0e 0x2544150875f0e36 0xf54202804b0246 0x3c0d889e10736)) (q (w 0x25e4481801f126e 0xeac3a5827d0b0a 0x23fa007c48d123e 0x10da00dc8d91566) (w 0x12c5f183ab0db2 0x7c147839c803f 0x23b44a2401f8e66 0x237419c841d13f6)))) (q (q (q (w 0x29e401886790696 0x1ccc1ce82910e7a 0xeac0938159017e 0xf650981f3003e) (w 0xa8436c8387086d 0x7e1d5801f007a 0x2a0c3db856b1255 0x10e2c0860a807b)) (q (w 0x64c398812d0019 0x4245118399143a 0xeac23b8bcf1156 0x2f6c46e4047801e) (w 0x24dc024c92b1156 0x2dc45ed88ae809f 0x240a02dcc95125e 0x24dc02d805f8e36))) (q (q (w 0x9d42ad87b71966 0x2f8c20283f9071a 0xeac21b82a107aa 0x1154028814f083a) (w 0x64c5b7405b8ada 0x32cc09383ab0092 0x49c13a8159126e 0x16c509832d045a)) (q (w 0x15b4028814f0756 0x1364546404988aa 0xa45c184f909b6 0xb8433f40318062) (w 0x19ac54680e50ae2 0x3405a87410cd2 0x1adc0ac81010062 0xaac13a838d071e))))) (q (q (q (q (w 0x101402587b70542 0xeac21b8be30806 0x124241814f003e 0x346c2b84031801e) (w 0x1f7413a828f02b2 0x284c19a822d024e 0x7c1d580490062 0x26dc0234031829e)) (q (w 0x2fc4a7891f126e 0x49c1478159007a 0xeac509822d085a 0x15bc2b2814f003e) (w 0x22aa00fc031193a 0x24dc5b7892b136e 0x56405f8029129e 0x1eac1508275071a))) (q (q (w 0x7c21b8be30096 0x15942b58c9d0c42 0x7e0a783ab0062 0x10da014d0031939) (w 0xf6025803197c6 0xeac11686d90542 0x14ac566815c808f 0xc2024cf550756)) (q (w 0x7c0b0804b051e 0x11c13c8f550756 0x16e1c68436803f 0xeac0938a131eaa) (w 0x7e0238279003e 0xeac21f8d9d1425 0x1e1c24486d8808f 0x17c4a8401f803e)))) (q (q (q (w 0x1442b7816080bf 0x12c5f1839480cb 0x1a600f83ab0512 0xeac5118f5502b1) (w 0x1d6511830a80db 0x1b203bc6b7001d 0x1da03cc12301ca 0x58a042c01f0492)) (q (w 0x1ada043c2090ad6 0x226007801f04b2 0x22403c80850019 0x10fc3058208810b) (w 0x1d1c20283ab1816 0x216042892a8113 0x14ac25884d909f9 0x24ac2b68711010e))) (q (q (w 0xce2428033005e 0x2f8c0408717063d 0x15a430780c10986 0x3c4316862f00e6) (w 0x8240438d9d0a62 0xc2048c00f0756 0x1d7407880730182 0x1d7c67540738756)) (q (w 0x27c44a4893311fe 0x2f8c18f87070796 0x1cc1028f55062a 0x1154007801f0462) (w 0x1cc202834880e7 0x116411082450122 0x110c5458a79094a 0x115400f828b0532)))))) (q (q (q (q (q (w 0xeac6d5856d0d6a 0x1d61d5807480e7 0x189c5c58df30019 0x82427b8be3008e) (w 0x15b425883ab1b56 0x11e0078455090a 0x3426c8b8b1be5 0x305a048cbe309fa)) (q (w 0x2acc4814095840a 0x7c11888dd013b 0x27c04a83f90147 0x11c048852b017e) (w 0x15b46d580730962 0x115424280331256 0x7c1d58299010a 0x1e40064047801e))) (q (q (w 0x1e6201822a80e7 0xeac10f8a591426 0x16c1544085803e 0xbc03681271426) (w 0x3d5400f83ab00e6 0x15c202dc085142a 0xe3456186210066 0x284c04082a91706)) (q (w 0x1b402481270256 0x3c1d5802f0056 0x16c50a8f55003e 0xa1460b4033808e) (w 0x23e2048c01f00e7 0x7c11883f91566 0x2540488394812b 0x48c469806d017e)))) (q (q (q (w 0x16c019800d074a 0x11c50a8f55010a 0x3d5403940338756 0x32023c01f04f2) (w 0xbc13a88dd074a 0x8c404e405b803e 0x11c02d83f9003e 0x2e0a023c06d017e)) (q (w 0x3d5421b402b8056 0xa14023838d04f2 0x1ada023c3ab003e 0xc412c802b0956) (w 0xaa4007801f001a 0x11c1d580791426 0x17c49b402b829e 0x10dc1ea840507f2))) (q (q (w 0xaa400786b70ade 0x11c1d580791426 0xc600f8249029e 0x1b405f83a50145) (w 0xac091839507f2 0xae02383ab0062 0x58c017820d00e9 0x7c01583ab0412)) (q (w 0x237442b8902805f 0x15a400d863912a2 0x92405f800f0462 0x14641238be7108e) (w 0x8240b180750246 0xeac03c8a13003e 0x6e0198501008e 0x24da018c2090f0d))))) (q (q (q (q (w 0xac01780310036 0x284c03b82a88037 0x92402383ab00f2 0x35244a8402f803e) (w 0x4240a28437080a 0xcc00d802b00ea 0x11c1d580791426 0x11cc27e84b08063)) (q (w 0x37dc18f87170982 0xc4024852b0802 0x8841118249005e 0xcc28c801f0012) (w 0x11c1d580791426 0x6c015800f090a 0xb241a9825a805f 0xc62008717063e))) (q (q (w 0x18742d285a31159 0x94401880890f62 0x12fc260800d02fa 0x1adc25884eb09fa) (w 0x11c03c8a130552 0xcc00d800f090a 0x1d4091802f1516 0x7ec0e68049003e)) (q (w 0x14ac18a83ab02c6 0x964006400f8056 0x1d4091801f001e 0xbc347802f0056) (w 0x7c01580750246 0x1b4518868e801f 0x3c095874d164a 0x3e00f83ab008e)))) (q (q (q (w 0xeac034814b0079 0x3e00f800f052e 0x381200dc33906c5 0xf54565401f8652) (w 0xbe05f8bfc8057 0xeac3a3802b0731 0xbc015c12306ae 0xbe02583ab0cce)) (q (w 0x24146c4833f0f7d 0x24bc45781eb06c6 0x56405f80e501c2 0xeac166802f051a) (w 0xbe0258123014a 0x108c21083230235 0xcfc19e88b51136 0xf5405f80e106c6))) (q (q (w 0x1d1c33383990056 0xeac025802f12a2 0xae0918357123e 0xd5c01589f912a1) (w 0x145413c812c8057 0xbe1ab83ab113e 0x162c234891b02fd 0x4b405e8e090386)) (q (w 0x2a642b2812b0a2a 0x3c48940318756 0x275c00088968067 0x4469403d9a46) (w 0xe2c2f1803d008f 0x1d342d08a310906 0xeac1ca82791622 0x4ac50f826b05ce))))))) (q (q (q (q (q (q (w 0x102a01ec033126e 0x23c47b98a790702 0x2c4439e826b00a2 0xb9c1d5839504f2) (w 0xf449b812b143e 0x9ac1738046807b 0x24dc0958a1f0066 0x12c2f58618808f)) (q (w 0x25dc05f8a5318ce 0x244411b8d890c12 0x4dc02a8951089a 0x2ab471b838b0bc6) (w 0x159c48f80470892 0x1cfc3468475163a 0xb9c32a868b1622 0xeac1ca82650066))) (q (q (w 0x4ac50f86a70c72 0x225a024c03d126e 0x275c024800d0326 0x11d41c585e3008e) (w 0xf431c86a70d1a 0x168413580331462 0x9e41328b110e9a 0x4ac50f83ab072a)) (q (w 0x81c529403d926e 0x29e42ab8dc30c02 0x2c4439f803d0aca 0x24dc3a6812b0756) (w 0x81c1c38a18807b 0x4ac1d58dc31bba 0x24dc2b2803d0e9a 0x12c1038160808f)))) (q (q (q (w 0x72c2418b608093 0x2864040806500b7 0x227c13c827d0092 0xeac2b2804714f2) (w 0xf449b874d0256 0x9f402d8080808f 0x12c53c889f04f2 0xeac0b08dc300a2)) (q (w 0x12601e89370256 0x7341ea84230065 0x226a024c049007a 0x16e4a8899f1236) (w 0x228444b80bf01ae 0x108c0e681df02b2 0x11c01e83d50066 0x227c13c8193008a))) (q (q (w 0x4ac518800d1252 0x1cfc28a874d0756 0x17e49b80490ac6 0x17c2ae857512a1) (w 0x158c06b812b0e9a 0x169401989370092 0x3d4c01e4065808e 0x1544a840698066)) (q (w 0x105418782a104b2 0xcc1d5813704f2 0x1140248563007a 0x16c44b4055926e) (w 0x228405f80f301ae 0x1a40e681df02b2 0xeac02280550326 0x1242b180470066))))) (q (q (q (q (w 0x28c400689370256 0x24dc095874d0756 0x24ac0328896808f 0x159c01987930056) (w 0x38c01780490ac6 0xeac59282790062 0x11c49b803d06ae 0x234c06b88e0805f)) (q (w 0x15461e802a80ab 0x159c1ea8033005e 0x1d3402f855d0bc6 0xc407180bf0256) (w 0xd5c1d58b2504f2 0x1242b18047007a 0x2fc565402b926e 0xce402288dd06c6))) (q (q (w 0xcc01e83d5113e 0xeac5188b25001a 0xac241827d19ea 0x4ac3a680490ace) (w 0x3acc481402b926e 0x284c5da402f9156 0xc61d3840317c6 0x1db2019c55f0559)) (q (w 0x191201eca830392 0x11e21b84390f6e 0x144428681bb0731 0x10fa024c73f0e62) (w 0x1f0202ac5690c8a 0x27647b6405b8ad6 0x196288896680bf 0xe8c508805f0561)))) (q (q (q (w 0x2c9c08b853c80bf 0x3aa034c5c70a8a 0x259c1b880f713c6 0x1444398834b0746) (w 0x1c641e2406d8a1a 0x12040998a410392 0xc5c07a89210a1a 0x92413a8111124a)) (q (w 0xde2039c00b0c96 0x284c02a40758462 0x1de3d88e7c80ab 0x1ba03ccc9d0f75) (w 0x3c47688097117a 0x3c8a042c5d50f46 0x1acc018408986aa 0xc4c19b403184fa))) (q (q (w 0x245c1a984351af6 0x2560588cac8123 0x328a04ec1010f19 0xa5c09040a38b5a) (w 0xd1c74a40a79426 0x1d543ab8844815f 0x4e009862c8177 0x84c17c870905e1)) (q (w 0x42c1a1896b130a 0x2f65dd8307153a 0x14ec6128ee706e5 0x2e545328a8a8183) (w 0x32607e88a5075a 0x56206dc1c508d1 0x157c29b40df8a3e 0x223442240e18a1a)))))) (q (q (q (q (q (w 0xd845e485070cae 0x1d4c55a86dd0dc6 0x3960e2860a81c7 0x21aa078cc9d0665) (w 0x3ce1bf833918a2 0x3d646a84891299 0x144c28a8ae11841 0x5a086c76b0e7e)) (q (w 0x1694069833b05ba 0xd641f6411183b2 0x218472c41178ee6 0x393c0b6802d0102) (w 0x80c07d819f034a 0x15ca016c7730b92 0x21740d0411b8a1a 0x3094273863301d2))) (q (q (w 0x13142ea8791139e 0x41c39b87670ed2 0x60c64e820300f2 0x14444b389b080f3) (w 0x3a607e853b10c2 0x271a03cc0791225 0x4763b5810780ba 0x2d1c4814121876e)) (q (w 0x40447f41218242 0x4845a781070ed6 0x17540c44107918a 0x7bc01d81808243) (w 0x11c40d281a3000e 0x121c4f985d50f36 0x8457a89828077 0x7ec0cf86c7039e)))) (q (q (q (w 0x45c21588648043 0x25c0498181108e 0x84006806f00f6 0x15cc3d181fb033e) (w 0x14ec29e850d0a22 0x1b1c2ea87010076 0x46a010c4870242 0x139c612853d0f46)) (q (w 0x22ca01dc5d509be 0xaaa03dc5d518fa 0x7fc219843500a6 0x1ec45e86730ce2) (w 0x175424381210076 0x23bc3af83ee8237 0xa9411480710dbe 0x49c3a68088824f))) (q (q (w 0x69403780970126 0x19c43c285730236 0xb5428786730cda 0x1ec7938173001a) (w 0x8445e8e7b18fa 0x175424381210076 0x2241c78b728127 0x156a042c08506aa)) (q (w 0x1f41638085188a 0x24c51b87a300de 0x143c3d98173001a 0x39ec03d8f270ce6) (w 0xec0108c7d117a 0x121c09085d50f0a 0x98c13d82a08043 0x1c005848300a6))))) (q (q (q (q (w 0x2bd42b987cb0aba 0x7fc219843501b6 0x68c3d181ef1af6 0x310c29d879b034a) (w 0x1cb43b581010ed2 0x48401089c70e6e 0x1754243835f020e 0x8648989f300f2)) (q (w 0x237401dc0c901d1 0x27344d8406f8baa 0x39ec793867302e6 0x1c2c07e80ff00f6) (w 0x4044e385d518fa 0x244c010806e80f3 0x15fc11c85e08043 0x1e7c63f8361015a))) (q (q (w 0xcec54e83bd055e 0x1d9c70c406f8ebe 0xfe41a981d280fb 0x24aa042c3a70122) (w 0x267c03840218042 0x474481409191ba 0x6041db80708127 0x271c0f784e70346)) (q (w 0x14ec39b8511025e 0x25e26084bf0baa 0x24c056c99f11b9 0x25c05f80fd0193) (w 0x25e495891308b2 0x2e1448680ab0dbd 0x239206dc5d501fa 0x24ac07e80db0562)))) (q (q (q (w 0xee49585d50076 0x1ec4e380bf0121 0x32203dc10108be 0x2fe429d4091817e) (w 0x32639b87670ed2 0x271c038804d11b9 0x231403d80910192 0xec04b892b0baa)) (q (w 0xec07889128077 0xfac1de403b9256 0x247a026c33d0ebe 0xd82010c0210076) (w 0x1df40da87230472 0x201c087403b8f5e 0x389c272835307f2 0x1ee649832f04a6))) (q (q (w 0x26942d0858d02f9 0x2b8c1d080850e9a 0xe9c1fc83530ed6 0x261c02e8ec88123) (w 0xedc20e8969009e 0x245c4a58091010a 0x1dac2c28a2703ee 0x397a027c3a107f2)) (q (w 0x22ac4a288dd0196 0x289c02788c51122 0xfe43b583a1010a 0x50c443404f801e) (w 0xa40a1888a812f 0x325c20e88dd012e 0x176c0488e211156 0x130c3778c7d0c92)))))))) (q (q (q (q (q (q (q (w 0x13c03d8d030982 0x245c57180851c46 0xfe42c2876b144e 0xe9c00783530742) (w 0x664667402983ee 0x94c37b8c931c4e 0x13e08083a7065e 0x10740278c5b0041)) (q (w 0x12b4029404f867a 0x3d5420388e280a7 0x3203dc3b31456 0x2cb46878351061a) (w 0x21d4006409190ea 0x2b643d3409786a2 0x8c52d831b0556 0xdac04b8e0f1a9a))) (q (q (w 0x1ec451587650e66 0x176c34a8f168047 0x82c04c82830e82 0x3452d8407016a) (w 0x138c43a826701d6 0x65c3b2862b13ba 0x9543d88a2b06ca 0x262011c02306da)) (q (w 0x1ea452d84070506 0x28ac3b2862b10ea 0x95466840978f62 0x1d0c0118b9506de) (w 0xf4a011c875012e 0x1e9c3d281c50c3e 0x180c02a409794fe 0xd0c1f58aa080ab)))) (q (q (q (w 0x8242b4843e8133 0x325c0558c9c8193 0x14ec39b858281b7 0x63c1958a8b10c2) (w 0x1de447582b702e2 0xae40c881ff1af6 0x1d0c3b283c681d3 0x15142e38e0a81e3)) (q (w 0x66c79588b881ff 0x1dac1ff87b100ee 0xb04610407793ba 0x43e4ca8822820f) (w 0x3aa08dc4770c49 0x1bd208ec25d1522 0x143430541218812 0x130c36887890bb6))) (q (q (w 0x1e9438c8a510982 0x1eb2093c7650f4e 0xf2c30f8ab701ca 0x15a409040e5879a) (w 0x1e3473e85da8243 0x256c4a583d08257 0x746a8412d869a 0x1ea00ec42f0b56)) (q (w 0x3c0c006412f8f62 0x4c62b1850d1382 0x2b7c1e482bf0989 0x1fc2868c2f024a) (w 0x4962b1860d0102 0xecc03f81f31875 0x24d40a4815e8267 0x4cc512812500a2))))) (q (q (q (q (w 0x14342b18d1b0a56 0x41c26241258766 0x1dac092800b06b2 0x17542df85d10b8e) (w 0x384452f878a820f 0x2764075837c824b 0x3a421b413590ea 0x3a620e88c513f6)) (q (w 0x4e612b834d06e1 0x6409dc63b11b9 0x237209ec1fb1226 0x320c42d41418722) (w 0xe5c11d89fb028b 0x5260a080011226 0x3c48980190281 0x14448f814911de))) (q (q (w 0x5740b18109008a 0x6446e413d827a 0x66007809f1226 0x3b8404fcdaf1189) (w 0x4240a0c85b07aa 0x23bc00089131ace 0x6609e892b0032 0x24ac00c82db11b9)) (q (w 0x2dc4b34019827a 0x2374413837517b2 0x58c025804502ba 0x23ba05bc01903fa) (w 0x4489800f0282 0x7f40ae8109016e 0x7045ec40198032 0x216c1ea8ee1086e)))) (q (q (q (w 0x3c477810903f6 0x2de02280011226 0x4f647e87b51189 0x2dc0b141419256) (w 0x244c0fd852b02ba 0x95c1ba40b78002 0x644a280b711ba 0x2de4ba89028033)) (q (w 0x2da0a4c0010275 0x2de3bb87b707fe 0x2dc0908a3d12a1 0x2f3405383af1582) (w 0x23146878967128a 0x244c0fd88270f72 0x15ac0a040a78292 0x23bc19d81fb0032))) (q (q (w 0x23740a48913001e 0x1d0c50140b7814e 0x2bc2a5826508ee 0x8cc05587eb12a2) (w 0x120449b89450472 0x158c4d38361123e 0x23f4172892b0ada 0x6409b8183016e)) (q (w 0x23bc05388dd0676 0x2be0a48913001e 0x24ac52d87b700b5 0x37c3da81510096) (w 0x27ec7708ac107aa 0x29c46e80af118a 0x23bc0fd80190eee 0x29e0a48913001e)))))) (q (q (q (q (q (w 0x206441d84450979 0x1b1463282b3102a 0xc1c50083c10436 0x1d7c4058c7f0992) (w 0xdc0258a251206 0x37c42d8a291072 0x60c4628ee107aa 0x24ac19d81fb026e)) (q (w 0x24dc48a891f0ac6 0x253c097895100d6 0x23bc00c80a70276 0x660a48913001e) (w 0x37c037804b17e5 0xde00788ef07aa 0x5b448183eb00dd 0xcb4094819317b2))) (q (q (w 0xdc21b8a13066a 0x1ac49b8019059a 0x23bc09d81fb0306 0x244c0978951001e) (w 0x66053894f0292 0x10ec0cf81c31425 0x6464e85cf1582 0x244c0fd80a7129e)) (q (w 0x3c11340198292 0x3bc46e80011226 0x448940198032 0x641d883b311ba) (w 0x25445e68ab48033 0x2e2446285f104ae 0x3f437889031d6a 0x446e80051256)))) (q (q (q (w 0x30201bc0191122 0x3b2403c82551d8e 0x3f41a68eb51712 0x1bc4481406b914a) (w 0xdc4a7806900d6 0x3f42e480e1126e 0x2244002892b114a 0xde00088dd0032)) (q (w 0xdc0f28b7f1205 0x1a600c88911226 0x2e244b384a3176d 0x3f42ea80690ed6) (w 0x14495800111ba 0x1a648980191122 0x23140468eb51205 0xdc034894f0d42))) (q (q (w 0x24ac1d180fd11de 0x244c000800511ba 0x15ca01bc0191122 0x37429b861f0ede) (w 0x13144a289470922 0x2bdc1ea86b91b6a 0x2004386846d05de 0x1c744ba89510db6)) (q (w 0x30c2c985a707d2 0xd8c3bf8d650462 0x64448818306c2 0xe9c477833b083a) (w 0xb341d688dd0eb2 0x10f2035c037065e 0x1341ea89510ad2 0x38449b406f8632))))) (q (q (q (q (w 0x80c0cf816500de 0x2244197806b0b92 0x23741d388ef0032 0x3bfa035c037075a) (w 0x267c2ca82330472 0x1ac462806f86c2 0x23bc19d80191122 0x2374481894f074e)) (q (w 0xb92035c037075a 0xeb446e8079874e 0x2be05f80a7806e 0x3914092406b80d6) (w 0x2e145b440b79c96 0x5bc0b980bf1e16 0x233c72180bd1062 0xb342ea87771c82))) (q (q (w 0x1a6a05ec5e30a1a 0x15842418b3b0536 0x1da45e1855d098a 0x271c39a872d0ece) (w 0x9942f18707017a 0x2eec3cf880b0212 0x10cc49b850d153a 0x1d7c1f580b701b6)) (q (w 0x8436f82cd065e 0x64448890300d6 0x23741d388ef083a 0x8628c8037075a) (w 0x1ae15c846d0019 0x2fc04085d300c5 0x45c15e84c502da 0xf2c72a83cd014e)))) (q (q (q (w 0x34142198a4d001a 0x18e01080370856 0x19e07d806715d9 0x30c76f8b810075) (w 0xd846b283630466 0x303426e403b8676 0x19c01d85c9005a 0x341403588c500c6)) (q (w 0x64448842b0866 0xe9c47783ad11ba 0xedc03882e3129e 0x18e0108037083a) (w 0xb426e80671819 0x231401d85c90406 0x412016c41d08da 0xedc038806b150a))) (q (q (w 0x2bc0704067883a 0xb441ea8319126e 0x19c462803b0b92 0xb452680630bda) (w 0xedc03882e3129e 0x23741d388ef083a 0x644488037075a 0x2d2c40440638042)) (q (w 0x412033c9a7128a 0x174c03388c513f6 0x18c3ba8773098a 0xcec00c8891005a) (w 0xeb446e83a711de 0xedc03882e3129e 0x860108037083a 0x8449580d300f1))))))) (q (q (q (q (q (q (w 0xeb446e80191122 0x101c7064021806e 0x844898c991af6 0xb7c477402d8f26) (w 0x1403488dd1256 0x2244016841d0002 0x234477402d8032 0x8416d892a806f)) (q (w 0x19e01087c480c7 0x11b46da86cd1289 0x17742d386db0e1a 0x263451d89751aca) (w 0x8446280e91206 0x22440008913065a 0x197448140698032 0xec2c388ef0eb2))) (q (q (w 0xb44a781ff0042 0x237400089130406 0x1ae00c889100ce 0x168c5ba8015007d) (w 0x3a200ac0d316be 0x35ec203802100d6 0x244c10180151256 0x253c03388dd0002)) (q (w 0x6444881cd005a 0x1d642c38068807f 0x54495803f1206 0x35ec10181ff080e) (w 0x19c46e80011226 0x22440e6802d129e 0x2fc36540158032 0x2374008806106c6)))) (q (q (q (w 0x10dc031840514b6 0x5401088c513f6 0x1ba008c3b7083a 0x18c46e802d867a) (w 0x4600880191122 0x1ba4169857d0b69 0x1d644ba877f0dc2 0x1464008894e807f)) (q (w 0xec477401193e6 0x2142b488dd01d2 0xbac5a283ff0ee2 0x27cc4a780111206) (w 0x4601080191122 0x401dc06311b9 0x4628c80111226 0x253c2d18b5d0279))) (q (q (w 0x18e3c98c970ad2 0x34c03182eb17f9 0x14489806711ba 0x224400a80111256) (w 0x2312008c0210032 0x1edc10187b501a2 0x34c4cf890305d6 0x1ddc00c88910042)) (q (w 0x1cb443c40158022 0xb945fe8063810a 0x6940308be280d3 0x107446289fb086e) (w 0x67c0b2804c80c3 0x60c01f806111de 0x24ac2e489510042 0x1ddc3db8203002a))))) (q (q (q (q (w 0x1ae03480bf0022 0x10dc1ea80e10569 0x67c477816d1426 0x2fc035890300c6) (w 0x1edc2e4820300d2 0x1ddc00c88910042 0x18e00a892b0022 0x80c01f89fb0881)) (q (w 0x240c00a841d0306 0x56010806305d6 0x1340d788730bc1 0xd8c06180cf07d6) (w 0x3504030403f867a 0xfc01688ef118a 0x35945e480bf0b26 0xcf400a836106c6))) (q (q (w 0x60c03182eb1206 0x224400889510042 0x9c02940158032 0x14dc13c801f0546) (w 0x1240418d7b0a76 0x17541ea87cd00c2 0x24ac11880a905ee 0x21041818361017e)) (q (w 0xcf401083630bba 0x2d1c4fd88c518fe 0x544a7804f128a 0x64448801112a2) (w 0xfc4c6401f883a 0x7c47783eb1072 0x224400889510306 0xa417240118032)))) (q (q (q (w 0x544a780111206 0x44049892b01a6 0x253c00c8891083a 0x2d1c4fd4011802a) (w 0x2742208903128a 0x80c64e85cf05d6 0x8400a894f0022 0x19c46e4011883a)) (q (w 0x1401d40118022 0x224400889130002 0x22407540118032 0x224200ac06d0e0a) (w 0x1eec49580051096 0x446e87651952 0x235c1d180368033 0x212c44880051256))) (q (q (w 0x644a7800111ba 0x212c5918890803f 0x240c00f895107ba 0x446e80111156) (w 0x3e3c4a8401f9226 0x7c48180111156 0x14744a740219226 0x3dc00a88910eca)) (q (w 0x44455809b0e8e 0x5600088dd04ae 0x8400a8eb311dd 0x7c48180111156) (w 0x246401540159226 0x2dfc47787050043 0x4445585a503be 0x446e80051122)))))) (q (q (q (q (q (w 0x7c48180151256 0x8444840159226 0x12cc3314021800a 0x12144ab86390142) (w 0x247c52181590516 0x259c0de81230c7a 0x12c010809b0462 0x1d1c01589f90a7e)) (q (w 0xbc1d888ef0696 0x169406b889112a2 0x446e892b000a 0x244c00888ab003e) (w 0x237200ac015128a 0x23ba010c00100be 0x7c00a8021005e 0x253a00ac9130022))) (q (q (w 0xc4012401f9732 0x861d38f2f12ae 0x2f82013c9bf129d 0xe9c2028df700aa) (w 0xb666f894e8057 0x3344818ee90159 0x22ac00a800f1122 0xbe49588ef0022)) (q (w 0xd2c018cb1f11b9 0x224448180111156 0x40a01bc015001e 0x2c7c46e8a43012a) (w 0x23bc0078891006e 0x444558903002a 0xe542f48de08077 0xe9c65680b103ee)))) (q (q (q (w 0x22ac5928937005a 0x25443af83a70022 0x40c4818015198a 0x3c4488b1f11ba) (w 0x240c495801511de 0x22aa01fc0111156 0x33fa013c011004e 0x1a3424b86190e12)) (q (w 0x16940ec81bd0d16 0x9c659823103ee 0x237406689510ebe 0x540078891163e) (w 0x18e400888ab1206 0xae2b4802a804f 0x10143d4894f1472 0x33401f8265004e))) (q (q (w 0x8458f88dd128a 0x3c448802f006e 0x240c495801511de 0x8601d80111156) (w 0x482013cb31126d 0x15a403d402f875a 0xbc018403b802a 0x44455803b1122)) (q (w 0x82018c0151206 0x24ac00888ab17f6 0x25bc363812a8077 0x2c043d88b2d13ba) (w 0x237400f83ad0f26 0x4445580310076 0x22aa018c0151206 0x4aa01fc0111732))))) (q (q (q (q (w 0x253c3d8878d13fe 0x544818011007e 0xc601887390e66 0x44455802f0941) (w 0x5401880211256 0xfe5eb88dc8063 0x24ac00888ab1096 0x12648180210686)) (q (w 0x25f2026cb1f1121 0x140c293844f08a2 0x18e4085872b055e 0x314722895701e6) (w 0x1e2c35c807d0db6 0x1e342c985bb0232 0x253c01d88dd075a 0x12444880cd19c6))) (q (q (w 0x24ac00a80111156 0x25441f5875f0686 0x12648180210062 0x444558c9d0059) (w 0xb6481892b002a 0xdb431c8e810f21 0x1d9c4a289570232 0xeb4671894f0202)) (q (w 0xec02488dd0e72 0x5400888ab005a 0xb601889511256 0x76400b88df13e9) (w 0x4445585a5019a 0x1261d984f08077 0xec4488bfb11ba 0x25441f5802d0006)))) (q (q (q (w 0x5400888ab0062 0xb648180211256 0xc0c405849710b1 0x5c3cf85e70132) (w 0x540248891019a 0x44455802d0686 0xfac001875f1256 0x247a00bc0211206)) (q (w 0x1acc0668945050e 0x12401188911b36 0x444558b010f62 0x253a011c951075a) (w 0x24ac00b8023100a 0x5e00a802d1206 0x1e42018c0490029 0x164c2d8894f193a))) (q (q (w 0x112473085270db6 0x12600888ab019a 0x1e2c3c887670231 0x1b244f58026809f) (w 0x9e2c981190c9a 0x1a6423f8b59126d 0x1e3439a872d0ece 0x8c1f5804f004e)) (q (w 0xd0c00a8c9d005e 0x24ac06680171206 0xc444880111156 0x8e01686b30042) (w 0x253c671812112a1 0x2514024891f0046 0x24ac00b8015075a 0xc444880111156))))))))) (q (q (q (q (q (q (q (w 0x5c6cd8090802f 0x841bb8015075a 0x841a1803f005a 0x240c00888ab1256) (w 0x21c5f2805a802f 0x32c44882090766 0x262405f80111156 0x2542010c015002e)) (q (w 0x4240108569153a 0x32c44883b300b6 0x444558989017e 0x864818017002a) (w 0x2372011c045010d 0x5c01080278fb6 0x235c46e4021802a 0xe9c00b80bf17fa))) (q (q (w 0xb600a802111de 0x4445580cb17f9 0x540078891005f 0xc465688dc8063) (w 0x5401088ef005a 0x543ed835c8043 0x27a016c037002e 0x2c7c448805114ea)) (q (w 0x444558229002a 0x23bc1a788dd1206 0x88c18b8945006e 0x132018c73d002e) (w 0x2374018803f8766 0x240c00888ab069e 0xbc46e4031802a 0xbe018802d06a2)))) (q (q (q (w 0x22441d9805113ed 0xc401680b9005e 0x2542016c017002a 0x24dc05580db00f6) (w 0x346c1d9815f0ac6 0x2e644a78015002e 0x240c010803711de 0x19da017c0111156)) (q (w 0xa5c14f860718e6 0x14da018c73d1426 0x10fc03f81550086 0x296c3d3873f037e) (w 0x2512021c7390e66 0xa3c018869f0236 0x1e943838043053e 0x12044a88a5b0f4e))) (q (q (w 0x5c29f80ab01b6 0xecc39c87330e7a 0x23bc5cc894f002a 0x84016891f006e) (w 0xc600888ab1206 0x36fc3de84830585 0x4cc2ac8557130e 0xc449b81310ac6)) (q (w 0x1c5cc894f005e 0x1ccc48180111156 0x156c010802d0e7e 0x1e00a80171a36) (w 0x1c017c13506b9 0x541d98037002e 0x7cc5a58158800f 0xc61d982a11426))))) (q (q (q (q (w 0x1c1a78b4b11b9 0x294433b40498672 0x36bc52d87a5128a 0x1a7c05580db12a2) (w 0x5742b18db9126e 0xcb44fd829f03e6 0x1cf400b841d1426 0x253c1d987390e66)) (q (w 0x22ac018804b1732 0xd3c46e89030022 0x23bc00382290446 0x540108339006e) (w 0x10c4a840538092 0x10e49b80ab01b6 0x15646df84831435 0x12402980430ac6))) (q (q (w 0x2e644a780310096 0xd3c114822311ba 0x22ac003800b0012 0xce400b89030022) (w 0xdc477873f0e66 0x541d98021005a 0x19dc14f8144800f 0x2e644a782d518e6)) (q (w 0x36fc1a7822311ba 0x52c0228151001a 0x240c00888ab028e 0x23bc39f873d002e) (w 0xecc010802d006e 0x1c05c8109002a 0xa84114802e8013 0x541d98037002e)))) (q (q (q (w 0x2600480070172 0x2e01b8967073d 0x25443d38c97003d 0x7240e389370156) (w 0x22ac0048a130252 0x1ce439989030022 0x54010803711de 0x13400380b90016)) (q (w 0x9c00888ab1206 0x52003c017002a 0x2242004c0170fb6 0x2a72005c015025e) (w 0x205c7188a6b0862 0x24dc05f850d0ac6 0x25441f5800306c6 0x240c19e80210016))) (q (q (w 0x5c448800911ba 0x240c00888ab003e 0x444558b1f0042 0xfc00488dd1206) (w 0x5448180111156 0x92001c00911ba 0x1d1c6fb803d024e 0x253c4a88c99080a)) (q (w 0xe9c4488da70286 0x237400188ef001e 0x107401080070012 0xe00888ab002a) (w 0x1446e88d71255 0x50c64b40078002 0x17409a8eb711ba 0xedc00888ab052a)))))) (q (q (q (q (q (w 0x2600180071226 0x2772005c0ab0221 0x45200ac91301ce 0x327402788b90b76) (w 0x544a8800b002f 0xa447780111156 0x24ac00180071226 0xec64e400b8012)) (q (w 0x1d3c367853f1d6e 0x2d409683d11846 0x26f400a89670166 0x39dc1a68b2d12de) (w 0x24495800b11ba 0x1c489802911de 0x23ba004c0030ed6 0x50c0018029002e))) (q (q (w 0x22ac48983ad11ba 0x23ba005c0090022 0x22ac0eb83a30fa2 0x446e80090022) (w 0x1dc00a400b8016 0x564a880031226 0x1434639894b13a5 0xf2c30f80e5156e)) (q (w 0x2fc61240178ed6 0xdca00fc701027e 0x22ac0eb82571e2a 0x24dc089834d0022) (w 0xe8c47789510e8a 0xc00a800111ba 0x4fa010c0090016 0x44c010801f0bde)))) (q (q (q (w 0x5c3988745126e 0x4445581d71046 0x23bc1a680051256 0x237400c80090746) (w 0xc00a89510002 0xc8c2f240098016 0x2ccc3a286e7126e 0x14444a289d3157e)) (q (w 0xdcc118896704ae 0x45c36b88c501d6 0x164c4c386b90576 0x1dac1e580091d92) (w 0x446e8019069a 0x22ac0eb80051256 0x254400180150022 0x22ac0eb8f530016))) (q (q (w 0x2600580150022 0x1dc4039811d00ad 0xe8c57c400b826e 0x2c4a883e311de) (w 0x24ac001834d129e 0x2312005c3d5000a 0x16cc36d88b70496 0xc845e48ab507ce)) (q (w 0x2a4402b40179ac6 0x1cb400b895100e6 0x109c21183d50016 0x4445581370006) (w 0x144958009129e 0x15c3e889508017 0x3ac75a870511de 0xc002892b0016))))) (q (q (q (q (w 0x244a005c009129e 0xd340058017965a 0x32c172400b8006 0xda46b180ec8033) (w 0xd0419f86e90dc2 0xb9200fc363156a 0x4445580cb0056 0x2542010c0011226)) (q (w 0x32c6d38021003e 0x253c00888ab11ba 0x2374065801b0012 0x11a00dc0111156) (w 0xe9c1fc83530056 0x1c417782b705ca 0x22ac0658da7076e 0x4489894f0022))) (q (q (w 0x7e129800311ba 0x27ec00f88671255 0x2374000801b118a 0x244a780111156) (w 0x2c0eb80168037 0x44455801b069a 0x64455400b8006 0x3342a740178022)) (q (w 0x2764462892b179a 0x444558967049e 0x253c1d689bd075a 0x6e001800b0012) (w 0x15c54880eb1d69 0x23bc1f189510ee2 0x253c00188d70746 0x108c002892b07aa)))) (q (q (q (w 0x22ac00d891303ae 0x5a00dc0090022 0x369c4a885690d82 0x444558009129e) (w 0x6c46e80011226 0x24e438640178006 0x35441a086e30dba 0x397c00b80e3156a)) (q (w 0x251400d88dd0196 0x22ac004894f0016 0x2dac4dc40098022 0x164c2d9856b0a6e) (w 0x24ac6b18bc9172e 0x2fec05f80c701aa 0x4445587531312 0x244c00788ef0676))) (q (q (w 0x2e00488910002 0x15ac10485690025 0x25a009c5930b56 0x12c509829f1bda) (w 0x21c2b480c9149a 0x2444883b30046 0x5e00183ff0ee2 0x6e37481b50175)) (q (w 0x27ec3758d5f07e9 0x1dfc3aa80170036 0xecc1b08d630462 0xffc00788ef0676) (w 0x247c06a80c70006 0x36449583fb0026 0x2c4a88945017e 0x224436d80011226))))))) (q (q (q (q (q (q (w 0xd8c00888ab0012 0x224400788ef0676 0x4e00089130012 0x1b9400e89fb0191) (w 0x2c4a883ff0026 0xecc00180111156 0x2444880011226 0x332c2d88bd48027)) (q (w 0x24a407b800d1256 0x2f3426982570272 0xec41a68d6f118a 0x22ac36d801311ba) (w 0x2444880030022 0x3dc40e892a8027 0x2444880111156 0xec412383710026))) (q (q (w 0xc1a680091122 0x8d44c78876802f 0x22ac009858f047a 0x29426989450022) (w 0x224200dc0091122 0xc1a680091252 0x7c00b800c803f 0x2a04462400d8036)) (q (w 0x224400183b1001a 0x15a44a8400d8012 0x22ac4a2801d0016 0x237400089130022) (w 0xd4495400b801a 0x262406380d501b2 0xc46280f90016 0xecc00888ab0026)))) (q (q (q (w 0x4489800f11de 0x24448800d11ba 0x4c00888ab0dfa 0x4489800f11de) (w 0x24448800d11ba 0x174083878e8017 0x24dc097876b076e 0xa447780f501b6)) (q (w 0x24aa006c9130006 0xa4477800d17f6 0x4445580011226 0x24448800d8006) (w 0x2372005c00b129e 0x224400580139096 0x1d41b040098012 0x38c36d89451b36))) (q (q (w 0x2e3a980090efa 0x251479780510ff1 0x1a9400089130766 0x23bc19d800a802f) (w 0x25440008913001e 0x36d442484468017 0x251400b8daf046e 0xd844c480d51b0a)) (q (w 0x3c4778d630676 0x344a780011226 0x8c443e80111156 0x23bc19d800906c2) (w 0x2c02c8913001e 0xedc000800d129e 0x261a005c0130006 0x22e43dd878b021e))))) (q (q (q (q (w 0x24ac3b580111156 0xd340058891000a 0x36001800111ba 0x95c0f6852f06e5) (w 0x2604717400f81e2 0x1434288893712ce 0x2c44880111156 0x3b22009c003069a)) (q (w 0x26ac4c380eb1ef6 0x16440078013147e 0x1dac00486910e86 0xd34002892b083a) (w 0x1c1d188ef0006 0x446e800b1122 0x95407f400d801a 0xdcc29b8c2504ae))) (q (q (w 0x2fc1b980650b8e 0xe4019893716a2 0xd34477800d0b8e 0x1c46e892b0746) (w 0x22ac000800503ae 0x2c44880090022 0x47a003c0030ed6 0x22ac0668c9d0ed6)) (q (w 0x244c14a892b0022 0x2c4488003000e 0xa540b5892a801b 0x2400389130b0a) (w 0x3e00588910006 0xd343c68a3f0231 0x24dc3a4810d001e 0x240088c9d001a)))) (q (q (q (w 0xc00389130ed6 0x308c3a48a3e801b 0x23c05980b5126e 0x26f44b6801512ce) (w 0x2c1a683ad12de 0x244c2c288ef0ed6 0x340018009000e 0x2c00c8890801b)) (q (w 0x2400389130b0a 0x22ac00688dd0006 0x2f3426b40078022 0x2a0446b88c51256) (w 0x23741a683ad165a 0x253c00588911b4e 0xc00888ab000e 0x3428e8912801b))) (q (q (w 0x2c44880111156 0x15a006c007129e 0x16f44a8400f8b22 0x240018377001e) (w 0x446e8007129e 0x2c44880051256 0x3c02f88ee801f 0x400288dd1256)) (q (w 0x244a000c00b1122 0x22ac02080010fb6 0x244c2c288ef0022 0x224400180090002) (w 0x1dec61640058016 0x2cb4090894512a2 0x26dc051847d16ce 0x36dc1a683ad0116)))))) (q (w 0x3342d8898911ba 0x161447780051256 0x253c00680011226 0x240058891000e) (w 0x888ab0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h94 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1662489 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,(R u1 Z5 1),(R u1 Z5 1)⟩,Z799,Z1584,Z2415⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3943,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z961,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2600⟩,⟨⟨Z487,Z4060,Z487,Z487⟩,(R u7 Z1143 7),(R u57 Z2067 57),(R Z2802 u120 120)⟩,⟨(R Z651 u69 69),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z843 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2467⟩,⟨⟨(R u71 Z369 71),Z3971,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1017 84),Z1852,Z2645⟩,⟨⟨Z520,Z4112,Z520,Z520⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨(R Z702 u94 94),Z1421,Z2340,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z178,Z3661,Z178,Z178⟩,(R Z885 u20 20),(R Z1658 u94 94),(R u57 Z2503 57)⟩,⟨⟨Z441,Z4011,Z441,Z441⟩,Z1067,(R u101 Z1892 101),(R u37 Z2710 37)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4152,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u57 Z1245 57),Z2183,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z742 71),(R Z1473 u157 157),Z2362,Z3318⟩⟩,⟨⟨⟨Z287,Z3756,Z287,Z287⟩,Z910,Z1753,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z467,Z4033,Z467,Z467⟩,Z1103,(R u101 Z1938 101),Z2762⟩,⟨Z597,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2251,(R u57 Z3123 57)⟩,⟨Z775,Z1559,Z2381,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R u65 Z22 65),(R u65 Z22 65)⟩,Z803,Z1589,Z2427⟩,⟨⟨(R u7 Z340 7),Z3951,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z999 84),Z1819,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z493,Z4067,Z493,Z493⟩,(R u7 Z1149 7),(R u57 Z2080 57),Z2817⟩,⟨(R (R Z675 u30 30) u142 142),Z1379,(R u101 Z2313 101),(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3608,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z851 65),Z1637,Z2476⟩,⟨⟨(R u1 Z392 1),Z3975,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1021 84),Z1859,Z2650⟩,⟨⟨Z526,Z4135,Z526,Z526⟩,(R u84 Z1209 84),Z2144,(R u57 Z2928 57)⟩,⟨(R u7 Z710 7),Z1426,Z2344,Z3261⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3668,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z894 84),Z1726,(R u121 Z2519 121)⟩,⟨⟨Z450,Z4016,Z450,Z450⟩,(R Z1074 u69 69),(R u37 Z1906 37),(R u101 Z2729 101)⟩,⟨⟨Z576,Z4157,Z576,Z576⟩,(R u57 Z1253 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨(R u71 Z749 71),(R Z1494 u94 94),Z2368,Z3323⟩⟩,⟨⟨⟨Z292,Z3813,Z292,Z292⟩,Z932,Z1757,Z2568⟩,⟨⟨Z473,Z4042,Z473,Z473⟩,Z1112,Z1957,Z2773⟩,⟨(R Z625 u5 5),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2260,(R u121 Z3137 121)⟩,⟨Z779,Z1565,Z2388,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,Z811,Z1594,Z2435⟩,⟨⟨(R u7 Z344 7),(R (R Z3956 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1003 84),Z1834,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z500,Z4074,Z500,Z500⟩,(R u71 Z1165 71),(R u121 Z2100 121),(R (R Z2830 u39 39) u56 56)⟩,⟨Z682,Z1386,Z2325,(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,Z864,Z1650,Z2484⟩,⟨⟨(R u65 Z415 65),Z3999,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1030,Z1866,(R u84 Z2677 84)⟩,⟨⟨Z538,Z4140,Z538,Z538⟩,(R u84 Z1220 84),Z2154,(R u121 Z2937 121)⟩,⟨(R u7 Z720 7),(R u84 Z1434 84),Z2348,Z3294⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3696,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z902 84),Z1732,(R u121 Z2532 121)⟩,⟨⟨Z455,Z4022,Z455,Z455⟩,Z1080,(R u37 Z1910 37),(R u101 Z2738 101)⟩,⟨⟨Z581,(R (R Z4164 u56 56) u120 120),Z581,Z581⟩,(R u121 Z1271 121),Z2209,Z3105⟩,⟨Z761,(R Z1498 u94 94),Z2372,Z3328⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3824,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z942 u3 3) u20 20),(R Z1761 u97 97),Z2579⟩,⟨⟨Z479,Z4048,Z479,Z479⟩,(R Z1126 u94 94),Z2029,Z2786⟩,⟨Z631,(R Z1338 u122 122),(R Z2270 u124 124),(R u121 Z3144 121)⟩,⟨Z788,Z1571,Z2401,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3524,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z821 1),Z1603,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z365 71),Z3963,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1009 84),(R (R Z1842 u44 44) u164 164),Z2641⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,(R u71 Z1172 71),Z2117,(R (R Z2855 u103 103) u120 120)⟩,⟨Z693,Z1390,Z2333,Z3231⟩⟩,⟨⟨⟨Z156,Z3644,Z156,Z156⟩,Z881,(R Z1654 u94 94),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z427 65),Z4005,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1054,Z1870,Z2700⟩,⟨⟨Z547,Z4145,Z547,Z547⟩,Z1235,(R Z2167 u122 122),(R u121 Z2941 121)⟩,⟨(R u71 Z733 71),Z1463,Z2356,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3746,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z906 84),Z1749,Z2554⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1933 101),Z2748⟩,⟨Z593,(R u121 Z1279 121),Z2220,(R u57 Z3112 57)⟩,⟨Z771,Z1555,Z2376,Z3359⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3868,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z948 84),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2591 u122 122)⟩,⟨⟨Z483,Z4056,Z483,Z483⟩,(R u7 Z1132 7),(R (R Z2058 u103 103) u120 120),Z2798⟩,⟨Z641,Z1353,(R u37 Z2278 37),Z3166⟩,⟨Z795,Z1580,Z2409,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R u1 Z6 1),(R u1 Z6 1)⟩,Z800,Z1585,Z2418⟩,⟨⟨Z334,Z3944,Z334,Z334⟩,(R Z969 u67 67),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2606⟩,⟨⟨Z488,(R (R Z4061 u56 56) u120 120),Z488,Z488⟩,(R u7 Z1145 7),(R u57 Z2070 57),(R Z2803 u120 120)⟩,⟨Z652,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2307 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3548,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z845 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2468⟩,⟨⟨Z386,Z3972,Z386,Z386⟩,(R u84 Z1018 84),Z1853,Z2646⟩,⟨⟨Z522,Z4132,Z522,Z522⟩,Z1184,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨(R Z703 u94 94),(R u84 Z1422 84),Z2341,Z3258⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3663,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z887 u20 20),Z1712,(R u57 Z2506 57)⟩,⟨⟨Z443,Z4012,Z443,Z443⟩,(R Z1070 u69 69),(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4153,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u57 Z1248 57),Z2185,(R u121 Z3036 121)⟩,⟨(R u71 Z745 71),Z1485,Z2365,Z3319⟩⟩,⟨⟨⟨Z288,Z3757,Z288,Z288⟩,Z915,Z1754,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z469,Z4034,Z469,Z469⟩,Z1106,(R u101 Z1939 101),Z2770⟩,⟨Z598,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2253,(R u57 Z3124 57)⟩,⟨Z776,Z1560,Z2382,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,Z1590,(R Z2430 u103 103)⟩,⟨⟨(R u7 Z341 7),Z3952,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1000 84),Z1822,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,(R u71 Z1158 71),(R Z2086 u33 33),Z2821⟩,⟨(R (R Z676 u30 30) u142 142),Z1381,(R u101 Z2317 101),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z853 65),Z1639,Z2477⟩,⟨⟨(R u1 Z396 1),(R (R Z3976 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1022 84),Z1861,(R u60 Z2655 60)⟩,⟨⟨Z529,(R (R Z4136 u56 56) u120 120),Z529,Z529⟩,Z1210,Z2145,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u7 Z713 7),(R u84 Z1428 84),Z2345,Z3262⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3670,(R u84 Z184 84),(R u84 Z184 84)⟩,Z895,Z1727,(R u121 Z2523 121)⟩,⟨⟨Z452,Z4017,Z452,Z452⟩,(R Z1075 u69 69),(R u37 Z1907 37),(R u101 Z2732 101)⟩,⟨⟨Z577,(R (R Z4158 u56 56) u120 120),Z577,Z577⟩,(R u121 Z1265 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨(R u71 Z751 71),(R Z1495 u94 94),Z2369,Z3324⟩⟩,⟨⟨⟨Z293,Z3820,Z293,Z293⟩,Z935,Z1758,Z2570⟩,⟨⟨Z476,Z4043,Z476,Z476⟩,Z1121,Z2011,(R Z2776 u56 56)⟩,⟨Z626,Z1322,Z2262,(R u121 Z3138 121)⟩,⟨Z780,Z1566,Z2389,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z814 1),Z1595,Z2439⟩,⟨⟨(R u71 Z361 71),Z3958,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1004 84),Z1837,Z2621⟩,⟨⟨Z503,(R (R Z4075 u56 56) u120 120),Z503,Z503⟩,(R u71 Z1167 71),(R u121 Z2102 121),Z2843⟩,⟨Z685,Z1387,Z2329,Z3211⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,Z869,Z1651,Z2485⟩,⟨⟨(R u65 Z418 65),Z4000,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1046 u5 5),Z1867,(R u84 Z2683 84)⟩,⟨⟨(R Z541 u67 67),Z4141,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1222,Z2161,(R u121 Z2938 121)⟩,⟨(R u7 Z722 7),(R u84 Z1437 84),Z2349,Z3300⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3703,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z903 84),(R Z1734 u33 33),(R Z2537 u97 97)⟩,⟨⟨Z456,Z4025,Z456,Z456⟩,Z1083,(R u37 Z1911 37),(R u101 Z2740 101)⟩,⟨Z588,(R u121 Z1274 121),Z2217,(R u57 Z3106 57)⟩,⟨Z764,Z1499,Z2373,Z3351⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z944 84),(R Z1763 u97 97),Z2586⟩,⟨⟨Z480,Z4049,Z480,Z480⟩,(R Z1127 u94 94),(R (R Z2034 u39 39) u56 56),Z2788⟩,⟨Z632,(R (R Z1339 u94 94) u122 122),(R Z2274 u124 124),(R u121 Z3149 121)⟩,⟨Z790,Z1572,(R Z2404 u39 39),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),Z1604,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z366 71),Z3964,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1011 84),(R (R Z1843 u44 44) u164 164),Z2642⟩,⟨⟨(R Z514 u3 3),Z4108,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1174 71),Z2124,(R (R Z2856 u103 103) u120 120)⟩,⟨Z696,Z1391,Z2335,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z159,Z3645,Z159,Z159⟩,Z882,(R Z1655 u94 94),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z431 65),Z4008,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1058,(R u37 Z1875 37),(R u37 Z2703 37)⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,(R u57 Z1239 57),(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨(R u71 Z736 71),(R (R Z1469 u30 30) u157 157),Z2358,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3750,(R Z270 u5 5),(R Z270 u5 5)⟩,Z907,Z1750,Z2557⟩,⟨⟨Z460,Z4029,Z460,Z460⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1934 101),Z2753⟩,⟨Z594,(R u121 Z1280 121),Z2221,(R u57 Z3116 57)⟩,⟨Z772,Z1556,Z2377,Z3372⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3939,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z950 84),(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2592 u122 122)⟩,⟨⟨Z484,Z4057,Z484,Z484⟩,(R u7 Z1135 7),(R (R Z2060 u103 103) u120 120),Z2799⟩,⟨Z644,Z1358,(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z796,Z1581,Z2411,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3472,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z801,Z1586,Z2420⟩,⟨⟨(R u7 Z337 7),Z3945,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z997 84),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2607⟩,⟨⟨Z490,Z4063,Z490,Z490⟩,(R u7 Z1146 7),(R u57 Z2074 57),(R Z2805 u120 120)⟩,⟨Z665,Z1374,(R u101 Z2310 101),Z3186⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z847 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2473⟩,⟨⟨Z387,Z3973,Z387,Z387⟩,(R u84 Z1019 84),Z1856,Z2647⟩,⟨⟨Z523,Z4133,Z523,Z523⟩,Z1196,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R Z704 u94 94),Z1423,Z2342,Z3259⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3665,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z891 84),Z1723,(R Z2511 u33 33)⟩,⟨⟨Z444,(R (R Z4013 u56 56) u120 120),Z444,Z444⟩,(R Z1072 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2716 37)⟩,⟨⟨Z573,(R (R Z4154 u56 56) u120 120),Z573,Z573⟩,(R u57 Z1250 57),Z2188,(R u121 Z3037 121)⟩,⟨(R u71 Z746 71),Z1487,Z2366,Z3321⟩⟩,⟨⟨⟨Z290,Z3773,Z290,Z290⟩,Z917,Z1755,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z470,Z4035,Z470,Z470⟩,Z1108,(R u101 Z1940 101),Z2771⟩,⟨Z599,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2256,(R u121 Z3132 121)⟩,⟨Z777,Z1562,Z2383,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3500,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z808,Z1591,(R Z2432 u103 103)⟩,⟨⟨(R u7 Z342 7),Z3953,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1001 84),Z1825,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,(R u71 Z1161 71),(R u121 Z2093 121),Z2824⟩,⟨Z679,Z1384,(R u101 Z2320 101),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z856 65),Z1641,Z2478⟩,⟨⟨(R u1 Z398 1),Z3978,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1023,Z1864,(R u60 Z2661 60)⟩,⟨⟨Z531,Z4138,Z531,Z531⟩,(R u84 Z1213 84),Z2150,(R u121 Z2935 121)⟩,⟨(R u7 Z714 7),(R u84 Z1431 84),Z2346,Z3263⟩⟩,⟨⟨⟨Z185,Z3689,Z185,Z185⟩,Z899,Z1728,(R u121 Z2525 121)⟩,⟨⟨Z453,Z4018,Z453,Z453⟩,Z1076,(R u37 Z1908 37),(R u101 Z2734 101)⟩,⟨⟨Z578,Z4160,Z578,Z578⟩,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨Z758,(R Z1496 u94 94),Z2370,Z3325⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3821,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z938 u3 3) u20 20),(R Z1759 u97 97),Z2573⟩,⟨⟨Z477,Z4044,Z477,Z477⟩,(R Z1123 u94 94),Z2022,(R Z2777 u56 56)⟩,⟨Z628,(R (R Z1336 u94 94) u122 122),Z2264,(R u121 Z3142 121)⟩,⟨Z785,Z1568,Z2392,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3521,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z817 1),Z1597,Z2444⟩,⟨⟨(R u71 Z362 71),Z3961,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1007 84),(R (R Z1839 u44 44) u164 164),Z2633⟩,⟨⟨Z505,Z4077,Z505,Z505⟩,(R u71 Z1169 71),(R u121 Z2106 121),Z2850⟩,⟨Z687,Z1388,Z2330,Z3225⟩⟩,⟨⟨⟨Z87,Z3635,Z87,Z87⟩,Z871,Z1652,Z2487⟩,⟨⟨(R u65 Z422 65),Z4001,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1047 u5 5),Z1868,(R u84 Z2689 84)⟩,⟨⟨(R Z545 u67 67),Z4142,(R Z545 u67 67),(R Z545 u67 67)⟩,(R u84 Z1225 84),(R Z2164 u122 122),(R u121 Z2939 121)⟩,⟨(R u7 Z723 7),(R Z1443 u124 124),Z2351,Z3306⟩⟩,⟨⟨⟨Z247,Z3742,Z247,Z247⟩,(R u84 Z904 84),(R Z1735 u33 33),Z2541⟩,⟨⟨Z457,Z4026,Z457,Z457⟩,Z1088,(R u37 Z1913 37),(R u101 Z2742 101)⟩,⟨Z590,(R u121 Z1276 121),Z2218,(R u57 Z3110 57)⟩,⟨Z768,Z1553,Z2374,Z3352⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z945 84),Z1765,(R Z2588 u122 122)⟩,⟨⟨Z481,Z4050,Z481,Z481⟩,(R Z1128 u94 94),(R (R Z2035 u39 39) u56 56),Z2796⟩,⟨Z635,(R (R Z1340 u94 94) u122 122),(R Z2275 u124 124),(R u121 Z3150 121)⟩,⟨Z791,Z1574,(R Z2406 u39 39),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3545,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z833 u145 145),Z1606,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z367 71),Z3965,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1013 84),(R (R Z1844 u44 44) u164 164),Z2643⟩,⟨⟨(R Z515 u3 3),Z4109,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1175 71),Z2126,(R (R Z2857 u103 103) u120 120)⟩,⟨(R Z699 u94 94),Z1392,Z2336,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3647,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z883,(R Z1656 u94 94),(R u57 Z2497 57)⟩,⟨⟨Z436,Z4009,Z436,Z436⟩,Z1060,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2706 37)⟩,⟨⟨(R (R Z567 u28 28) u140 140),(R (R Z4149 u56 56) u120 120),(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u57 Z1242 57),(R Z2169 u122 122),(R u121 Z2943 121)⟩,⟨(R u71 Z739 71),(R (R Z1470 u30 30) u157 157),Z2359,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨Z284,Z3752,Z284,Z284⟩,Z908,Z1751,Z2560⟩,⟨⟨Z461,(R (R Z4030 u56 56) u120 120),Z461,Z461⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1936 101),Z2758⟩,⟨Z595,Z1282,Z2222,(R u57 Z3117 57)⟩,⟨Z773,Z1557,Z2378,Z3380⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3941,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z952 84),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2593 u122 122)⟩,⟨⟨Z485,Z4058,Z485,Z485⟩,(R u7 Z1137 7),(R (R Z2061 u103 103) u120 120),(R Z2800 u120 120)⟩,⟨(R Z647 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2285 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z797,Z1582,Z2412,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,Z802,Z1588,Z2424⟩,⟨⟨(R u7 Z339 7),Z3948,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z998 84),Z1818,Z2613⟩,⟨⟨Z491,Z4064,Z491,Z491⟩,(R u7 Z1148 7),(R u57 Z2076 57),Z2806⟩,⟨(R (R Z673 u30 30) u142 142),Z1378,(R u101 Z2311 101),Z3198⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2475⟩,⟨⟨(R u1 Z389 1),Z3974,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1020 84),Z1858,(R u60 Z2649 60)⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,(R (R Z1205 u20 20) u56 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨(R u7 Z707 7),(R u84 Z1425 84),Z2343,Z3260⟩⟩,⟨⟨⟨Z182,Z3666,Z182,Z182⟩,(R u84 Z892 84),Z1724,(R u121 Z2516 121)⟩,⟨⟨Z446,Z4015,Z446,Z446⟩,(R Z1073 u69 69),Z1905,(R u37 Z2719 37)⟩,⟨⟨Z574,Z4156,Z574,Z574⟩,(R u57 Z1251 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨(R u71 Z748 71),Z1490,Z2367,Z3322⟩⟩,⟨⟨⟨Z291,Z3810,Z291,Z291⟩,Z928,Z1756,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z472,Z4041,Z472,Z472⟩,Z1109,(R u101 Z1941 101),Z2772⟩,⟨(R Z621 u5 5),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2258,(R u121 Z3136 121)⟩,⟨Z778,Z1563,Z2385,Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,Z35,Z35⟩,Z809,Z1592,(R Z2434 u103 103)⟩,⟨⟨(R u7 Z343 7),Z3954,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1002 84),Z1831,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z499,Z4073,Z499,Z499⟩,(R u71 Z1163 71),(R u121 Z2096 121),(R (R Z2829 u39 39) u56 56)⟩,⟨Z680,Z1385,(R u101 Z2322 101),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3611,(R u65 Z69 65),(R u65 Z69 65)⟩,Z859,Z1642,Z2483⟩,⟨⟨(R u1 Z401 1),Z3979,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1028,Z1865,Z2676⟩,⟨⟨Z535,Z4139,Z535,Z535⟩,(R u84 Z1219 84),Z2152,(R u121 Z2936 121)⟩,⟨(R u7 Z716 7),Z1432,Z2347,Z3293⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3691,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z901 84),Z1729,(R u121 Z2529 121)⟩,⟨⟨Z454,Z4019,Z454,Z454⟩,Z1077,(R u37 Z1909 37),(R u101 Z2736 101)⟩,⟨⟨Z579,(R (R Z4163 u56 56) u120 120),Z579,Z579⟩,(R u121 Z1270 121),Z2197,(R Z3050 u124 124)⟩,⟨Z759,(R Z1497 u94 94),Z2371,Z3327⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3823,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z940 u3 3) u20 20),(R Z1760 u97 97),Z2577⟩,⟨⟨Z478,(R (R Z4046 u56 56) u120 120),Z478,Z478⟩,(R Z1124 u94 94),Z2026,Z2784⟩,⟨Z629,(R (R Z1337 u94 94) u122 122),Z2267,(R u121 Z3143 121)⟩,⟨Z787,Z1569,Z2394,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3522,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z819 1),Z1598,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z363 71),Z3962,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1008 84),(R (R Z1840 u44 44) u164 164),Z2639⟩,⟨⟨Z509,Z4105,Z509,Z509⟩,(R u71 Z1171 71),(R Z2112 u97 97),(R (R Z2853 u103 103) u120 120)⟩,⟨Z691,Z1389,Z2332,Z3226⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,Z873,(R Z1653 u94 94),Z2488⟩,⟨⟨(R u65 Z424 65),Z4002,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1051,Z1869,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z546,(R (R Z4143 u56 56) u120 120),Z546,Z546⟩,(R Z1232 u120 120),(R Z2166 u122 122),(R u121 Z2940 121)⟩,⟨(R u7 Z725 7),Z1447,Z2353,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨Z267,Z3745,Z267,Z267⟩,(R u84 Z905 84),(R Z1737 u33 33),Z2548⟩,⟨⟨Z458,Z4027,Z458,Z458⟩,Z1089,(R u101 Z1932 101),(R u101 Z2745 101)⟩,⟨Z591,(R u121 Z1277 121),Z2219,(R u57 Z3111 57)⟩,⟨Z770,Z1554,Z2375,Z3353⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3866,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z947 84),Z1773,(R Z2589 u122 122)⟩,⟨⟨Z482,Z4053,Z482,Z482⟩,Z1129,Z2055,Z2797⟩,⟨Z637,Z1341,Z2276,Z3158⟩,⟨Z794,Z1579,(R Z2408 u39 39),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3546,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z840 65),Z1614,Z2464⟩,⟨⟨(R u71 Z368 71),Z3968,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1015 84),Z1846,Z2644⟩,⟨⟨(R Z519 u3 3),(R (R Z4110 u56 56) u120 120),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1177,Z2135,(R u57 Z2923 57)⟩,⟨(R Z701 u94 94),Z1393,Z2339,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3651,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z884,Z1657,(R u57 Z2499 57)⟩,⟨⟨Z440,Z4010,Z440,Z440⟩,Z1064,(R u101 Z1891 101),(R u37 Z2708 37)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4151,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u57 Z1244 57),Z2170,(R u121 Z2944 121)⟩,⟨(R u71 Z740 71),(R (R Z1472 u30 30) u157 157),Z2361,Z3317⟩⟩,⟨⟨⟨Z285,Z3754,Z285,Z285⟩,Z909,Z1752,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z462,Z4032,Z462,Z462⟩,(R (R Z1101 u30 30) u150 150),(R u101 Z1937 101),Z2760⟩,⟨Z596,Z1288,Z2250,(R u57 Z3118 57)⟩,⟨Z774,Z1558,Z2380,Z3382⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3942,(R u71 Z330 71),(R u71 Z330 71)⟩,Z958,Z1799,Z2594⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,(R u7 Z1139 7),Z2064,(R Z2801 u120 120)⟩,⟨(R Z649 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2291 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z798,Z1583,Z2414,Z3446⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
