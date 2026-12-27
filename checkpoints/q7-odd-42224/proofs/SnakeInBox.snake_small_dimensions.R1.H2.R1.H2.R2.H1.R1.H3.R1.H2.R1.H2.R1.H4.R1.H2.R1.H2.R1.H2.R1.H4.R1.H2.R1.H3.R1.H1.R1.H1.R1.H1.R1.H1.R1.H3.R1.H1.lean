import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1105999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751766673) (lf 122610110881943) (lf 132507191877809)) (node (node (lf 11879456905) (lf 14227767336) (lf 11879456905) (lf 11879456905)) (lf 12685107357) (lf 9298167940976408625308) (lf 1711436586065690716)) (node (node (lf 8117414157133615939724) (lf 126456722931776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1630403) (lf 130307497435301) (lf 3309867)) (node (node (lf 56628003282983) (lf 125359358771296) (lf 56628003282983) (lf 56628003282983)) (lf 14027432077) (lf 1941613) (lf 3359079))) (node (node (node (lf 1351813) (lf 10470227992) (lf 1351813) (lf 1351813)) (lf 12282388627) (lf 123709622493385) (lf 811059)) (node (node (lf 14295474329) (lf 116559775957036) (lf 14295474329) (lf 14295474329)) (lf 35738356244535) (lf 140202699612375) (lf 14093884496544902398014)) (node (node (lf 14966841503) (lf 16107724912) (lf 14966841503) (lf 14966841503)) (lf 7822338331541218279556) (lf 1071984270166999238) (lf 3547567)) (node (node (lf 32438613270563) (lf 138554572243056) (lf 32438613270563) (lf 32438613270563)) (lf 1712209) (lf 139104127639725) (lf 3457393))) (node (node (node (lf 79791760533807327459983364) (lf 131951596797976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4362526761) (lf 14832853203) (lf 8523800631)) (node (node (lf 118209782161559) (lf 117659958689846) (lf 118209782161559) (lf 118209782161559)) (lf 106115691372719) (lf 123709890961617) (lf 3285391)) (node (node (lf 123708011454621) (lf 139651399532616) (lf 123708011454621) (lf 123708011454621)) (lf 12101532530700077023240) (lf 66528037642341) (lf 3178833)) (node (lf 130303739125925) (lf 132505178546321) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 1433745) (lf 15033663584) (lf 1433745) (lf 1433745)) (lf 9224227824150620029098) (lf 139103322218715) (lf 8523833451)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 4362592305) (lf 15369789603) (lf 3277079)) (node (node (lf 12013887651) (lf 17047347326) (lf 12013887651) (lf 12013887651)) (lf 1794253) (lf 136905372803301) (lf 3277149)) (node (lf 16040452267) (lf 1531274456545771588) (lf 9372026984762365821102) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 14362001415) (lf 1597573) (lf 1597573)) (lf 1080961229026328720) (lf 972895731106496662) (lf 1085498367919587536)) (node (node (lf 7674638256168252833928) (lf 15435874344) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953559213) (lf 53332690034719) (lf 1711436585126035516)) (node (node (lf 6375612447) (lf 139650862661696) (lf 6375612447) (lf 6375612447)) (lf 46734412161093) (lf 1062975421309026468) (lf 3473719)) (node (node (lf 100617059360931) (lf 138553498501216) (lf 100617059360931) (lf 100617059360931)) (lf 15906611405) (lf 59930565189677) (lf 3506535))) (node (node (node (lf 188423) (lf 102264782405656) (lf 188423) (lf 188423)) (lf 1548453) (lf 136903762026649) (lf 2056403)) (node (node (lf 1745053) (lf 131952938975276) (lf 1745053) (lf 1745053)) (lf 69823350956087) (lf 9371954918371161129118) (lf 140204578824415)) (node (node (lf 53330676293657) (lf 16913031292) (lf 53330676293657) (lf 53330676293657)) (lf 56630687899719) (lf 1071983720075411622) (lf 3375433)) (node (node (lf 102815948431523) (lf 139654889193596) (lf 102815948431523) (lf 102815948431523)) (lf 62128917192777) (lf 132507057627309) (lf 3359091))) (node (node (node (lf 900803497552822404) (lf 1277992) (lf 900803497552822404) (lf 900803497552822404)) (lf 8120623145) (lf 16846151899) (lf 2039929)) (node (node (lf 6715326495144419672198) (lf 131953610063926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200686117023) (lf 1013431976714764448) (lf 3449251)) (node (node (lf 123708011454609) (lf 14362992726) (lf 123708011454609) (lf 123708011454609)) (lf 128107132035209) (lf 66527500738601) (lf 3391829)) (node (lf 8707709976289488486564) (lf 5839167571) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 1433759) (lf 16644276344) (lf 1433759) (lf 1433759)) (lf 9224227823600260169882) (lf 139103322218709) (lf 17114833147)) (node (node (lf 102814874558611) (lf 136351925076026) (lf 102814874558611) (lf 102814874558611)) (lf 11806208975238779502624) (lf 1876069) (lf 3178785)) (node (node (lf 55528357404707) (lf 126458065109076) (lf 55528357404707) (lf 55528357404707)) (lf 1794243) (lf 1080992019110461640) (lf 3375457)) (node (lf 8781505959783715651750) (lf 186923151433796) (lf 62129856946225) (lf 1105960)))) (node (node (node (node (lf 1597587) (lf 15301927012) (lf 1597587) (lf 1597587)) (lf 3959840803) (lf 119311441764553) (lf 1085497268139327664)) (node (node (lf 1728659) (lf 17046683688) (lf 1728659) (lf 1728659)) (lf 139101174472877) (lf 69825364451415) (lf 139105000063164)) (node (node (lf 10805829783) (lf 14227767363) (lf 10805829783) (lf 10805829783)) (lf 55531042086981) (lf 108203214782563847118798918) (lf 3277117)) (node (node (lf 819750800901554310) (lf 136354743648356) (lf 819750800901554310) (lf 819750800901554310)) (lf 663631) (lf 68727060930637) (lf 3211631))) (node (node (node (lf 1237127) (lf 109961363914776) (lf 1237127) (lf 1237127)) (lf 93696104730988573316399126) (lf 136903761928345) (lf 1728691)) (node (node (lf 47830433718291) (lf 102266795671606) (lf 47830433718291) (lf 47830433718291)) (lf 69823216705567) (lf 53332555735073) (lf 140204511707358)) (node (node (lf 106113677910173) (lf 116561655005256) (lf 106113677910173) (lf 106113677910173)) (lf 127008023060679) (lf 57731273498697) (lf 3490121)) (node (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 9298240007368016167084) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 12886179904) (lf 112710479126669) (lf 112710479126669)) (lf 8120705049) (lf 1810525) (lf 2040024)) (node (node (lf 2214797335) (lf 105565599039546) (lf 2214797335) (lf 2214797335)) (lf 140200551866527) (lf 1859683) (lf 3211529)) (node (node (lf 2885984291) (lf 15436734566) (lf 2885984291) (lf 2885984291)) (lf 8560262138234951729288) (lf 62129453998121) (lf 3539285)) (node (lf 7449468971) (lf 5839151123) (lf 140203907735787) (lf 3539325))) (node (node (node (lf 1187857) (lf 12214255656) (lf 1187857) (lf 1187857)) (lf 68723570860077) (lf 139103322218653) (lf 17114816747)) (node (node (lf 981886983952621714) (lf 13087801408) (lf 981886983952621714) (lf 981886983952621714)) (lf 869299194305052832) (lf 13134568226422340206628) (lf 3457315)) (node (node (lf 10773096719422698307588) (lf 139652204838996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1679437) (lf 7449960547) (lf 3490145)) (node (lf 62125695672361) (lf 1761367) (lf 13577312605488510992432) (lf 12482723847)))) (node (node (node (node (lf 4630814725) (lf 16644104312) (lf 4630814725) (lf 4630814725)) (lf 1466531) (lf 123709622509721) (lf 974899)) (node (node (lf 1253523) (lf 13087637548) (lf 1253523) (lf 1253523)) (lf 16980091037) (lf 105785658223678075989245982) (lf 2089087)) (node (node (lf 12819095707) (lf 15033983072) (lf 12819095707) (lf 12819095707)) (lf 117111478853765) (lf 131407277777123) (lf 3375425)) (node (node (lf 57727649128487) (lf 136354877866086) (lf 57727649128487) (lf 57727649128487)) (lf 1712335) (lf 59930162339885) (lf 3342703))) (node (node (node (lf 40134925950981) (lf 117657945423896) (lf 40134925950981) (lf 40134925950981)) (lf 104465887019158) (lf 8255152219) (lf 8121147479)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (lf 106115691405495) (lf 1585320401323032608) (lf 1148555359906676926)) (node (node (lf 106113677893785) (lf 126457259802696) (lf 106113677893785) (lf 106113677893785)) (lf 44535120453701) (lf 62129454243881) (lf 3244363)) (node (lf 90673421238059478307651620) (lf 132506252353741) (lf 1957999) (lf 3449251))) (node (node (node (lf 647199) (lf 1278031) (lf 647199) (lf 647199)) (lf 94905178124558541550665754) (lf 53332555767885) (lf 8523849851)) (node (node (lf 14563877015) (lf 12482895930) (lf 14563877015) (lf 14563877015)) (lf 9371810785588751483038) (lf 7181492323) (lf 3244303)) (node (node (lf 12013838499) (lf 16644694136) (lf 12013838499) (lf 12013838499)) (lf 876623) (lf 128108608659657) (lf 3473751)) (node (lf 12819243183) (lf 14430134419) (lf 140203907735727) (lf 3441023))) (node (node (node (lf 5436088337) (lf 1597480) (lf 5436088337) (lf 5436088337)) (lf 106115557187757) (lf 8265136760400524181660) (lf 16846119099)) (node (node (lf 12684894365) (lf 116561118134336) (lf 12684894365) (lf 12684894365)) (lf 581699) (lf 130307766132963) (lf 3408169)) (node (node (lf 15369347237) (lf 131955757547606) (lf 15369347237) (lf 15369347237)) (lf 5167947789) (lf 15906726115) (lf 3424613)) (node (lf 62125695639569) (lf 12618104422856248573974) (lf 13577312604388730732592) (lf 1597575))))) (node (node (node (node (node (lf 1106053) (lf 1695879) (lf 1106053) (lf 1106053)) (lf 132504104607917) (lf 119311441649815) (lf 132507057856721)) (node (node (lf 11879587985) (lf 14362001448) (lf 11879587985) (lf 11879587985)) (lf 16980091067) (lf 1826911) (lf 1711436586065690684)) (node (node (lf 1302559) (lf 131954281152576) (lf 1302559) (lf 1302559)) (lf 1728707) (lf 1062977070778040516) (lf 3391789)) (node (node (lf 56628540153895) (lf 126458870415456) (lf 56628540153895) (lf 56628540153895)) (lf 14832738501) (lf 62129722712165) (lf 3408231))) (node (node (node (lf 1613957) (lf 10200875032) (lf 1613957) (lf 1613957)) (lf 12550824099) (lf 136904298930389) (lf 679987)) (node (node (lf 1253509) (lf 117659287601196) (lf 1253509) (lf 1253509)) (lf 35738356244527) (lf 140202699612319) (lf 14093884496544365527102)) (node (node (lf 1318945) (lf 16643981379) (lf 1318945) (lf 1318945)) (lf 8412634141899923931268) (lf 1071984270166999206) (lf 3211591)) (node (node (lf 58827831877675) (lf 139654083887216) (lf 58827831877675) (lf 58827831877675)) (lf 53331750395977) (lf 139104396091621) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 136349643374616) (lf 110511187435657) (lf 110511187435657)) (lf 4362526745) (lf 16846135515) (lf 7986798679)) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (lf 106115691372703) (lf 123709890961569) (lf 3326211)) (node (node (lf 106113677861009) (lf 14227767375) (lf 106113677861009) (lf 106113677861009)) (lf 12101532530700077006856) (lf 62129454227529) (lf 3211601)) (node (lf 130304812884139) (lf 132506252353681) (lf 69826572574767) (lf 3219847))) (node (node (node (lf 1695889) (lf 15302099044) (lf 1695889) (lf 1695889)) (lf 9224227824150620029082) (lf 123709890977949) (lf 8523833435)) (node (node (lf 50031738707987) (lf 125356808634426) (lf 50031738707987) (lf 50031738707987)) (lf 4362592289) (lf 15772475619) (lf 3408153)) (node (node (lf 8338730055520019054755) (lf 117661971955796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1925325) (lf 132506789388489) (lf 3211615)) (node (lf 12819226791) (lf 186923151433810) (lf 9372022478413690945710) (lf 1277959)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (lf 1080969475564863632) (lf 999917878962077846) (lf 1085498367919587504)) (node (node (lf 1204243) (lf 16107044904) (lf 1204243) (lf 1204243)) (lf 12953559197) (lf 69825498701911) (lf 139105067180253)) (node (node (lf 6375596059) (lf 13423370312) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 1892455) (lf 3506487)) (node (node (lf 127005338427555) (lf 139653010145376) (lf 127005338427555) (lf 127005338427555)) (lf 14832738445) (lf 68727060930661) (lf 3539303))) (node (node (node (lf 319495) (lf 105563317338136) (lf 319495) (lf 319495)) (lf 12617924772) (lf 136904298930377) (lf 2056371)) (node (node (lf 1745029) (lf 136350985551916) (lf 1745029) (lf 1745029)) (lf 69823350956079) (lf 9371950412022486253726) (lf 140204578824383)) (node (node (lf 53330676293649) (lf 17047249022) (lf 53330676293649) (lf 53330676293649)) (lf 98530627489893313900199942) (lf 1908841) (lf 3408201)) (node (lf 129205167022243) (lf 53331750363153) (lf 139104127590605) (lf 3391859))) (node (node (node (lf 1155085) (lf 11544002604) (lf 1155085) (lf 1155085)) (lf 8120623129) (lf 14967070875) (lf 206716307161192)) (node (node (lf 7895918115861830975622) (lf 136351656640566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911309487) (lf 1013431976714698912) (lf 3482023)) (node (node (lf 7084274890716363292816) (lf 15034081376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8560262142083443769540) (lf 57731139051561) (lf 3424597)) (node (lf 8707709976289488486540) (lf 6107603027) (lf 110621361578709332567638062) (lf 3441021))) (node (node (node (lf 1695903) (lf 16912711804) (lf 1695903) (lf 1695903)) (lf 1548349) (lf 123709890928797) (lf 16980599019)) (node (node (lf 120409073885339) (lf 138550948364346) (lf 120409073885339) (lf 120409073885339)) (lf 869299194305052832) (lf 59930162520133) (lf 3326241)) (node (node (lf 55528357437477) (lf 131955623329876) (lf 55528357437477) (lf 55528357437477)) (lf 1925315) (lf 1117024664621465800) (lf 3408225)) (node (lf 1450033) (lf 14564368595) (lf 62129856716849) (lf 11543830572)))) (node (node (node (node (lf 1597603) (lf 15436144742) (lf 1597603) (lf 1597603)) (lf 3959840787) (lf 136903762043093) (lf 1007735)) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (lf 139101174472861) (lf 52232909938719) (lf 139104999932092)) (node (node (lf 12819112095) (lf 14228676692) (lf 12819112095) (lf 12819112095)) (lf 55531042021381) (lf 108203214782563847118798886) (lf 3326269)) (node (node (lf 1035923583015338118) (lf 138553766936676) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 647239) (lf 68727060930605) (lf 3244399))) (node (node (node (lf 1368199) (lf 10201194520) (lf 1368199) (lf 1368199)) (lf 105015642742935) (lf 8265118743802991411352) (lf 137454121795762)) (node (node (lf 47830836387863) (lf 105565330604086) (lf 47830836387863) (lf 47830836387863)) (lf 69823216672815) (lf 1585320401457348688) (lf 140204511707326)) (node (node (lf 123705863954589) (lf 117661166649416) (lf 123705863954589) (lf 123705863954589)) (lf 7896134315035445444742) (lf 57731273498665) (lf 3539273)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 8855504637150434525356) (lf 3375481))) (node (node (node (lf 112711552868493) (lf 1278019) (lf 112711552868493) (lf 112711552868493)) (lf 8120508441) (lf 53332555817045) (lf 16712007896)) (node (node (lf 1261025489527685128) (lf 12482797626) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200551833775) (lf 6913040483) (lf 3178765)) (node (node (lf 87650737709102135901454371) (lf 16107044943) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8560262142083443769480) (lf 66527500509225) (lf 3359063)) (node (lf 7449468967) (lf 14430150867) (lf 132507192090799) (lf 3359103))) (node (node (node (lf 5435957261) (lf 12482723880) (lf 5435957261) (lf 5435957261)) (lf 68723839311917) (lf 139103053717709) (lf 17114816731)) (node (node (lf 10805813403) (lf 109964048269376) (lf 10805813403) (lf 10805813403)) (lf 106115624206496) (lf 13134550210374361710628) (lf 3227941)) (node (node (lf 11611185315) (lf 123159664394326) (lf 11611185315) (lf 11611185315)) (lf 5436448837) (lf 8255299691) (lf 3514795)) (node (lf 62126769446957) (lf 12618104422856248672326) (lf 111225344864161882050265136) (lf 12483354682)))) (node (node (node (node (lf 1122437) (lf 16912449543) (lf 1122437) (lf 1122437)) (lf 1466515) (lf 136903762043081) (lf 1007715)) (node (node (lf 1286291) (lf 109962706092076) (lf 1286291) (lf 1286291)) (lf 139100905906333) (lf 140202833862875) (lf 69826975227967)) (node (node (lf 14966579355) (lf 15301640259) (lf 14966579355) (lf 14966579355)) (lf 125908377247941) (lf 128108608643239) (lf 3408193)) (node (node (lf 89464347790445215167578120) (lf 138553901154406) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1695943) (lf 139104396091627) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 123155503644696) (lf 40133852274697) (lf 40133852274697)) (lf 100617260679318) (lf 6376087579) (lf 8121147447)) (node (node (lf 84023517546408279781031942) (lf 12214460470) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115691405487) (lf 123710025212121) (lf 3195139)) (node (node (lf 123705863938201) (lf 131954818023496) (lf 123705863938201) (lf 123705863938201)) (lf 44535120437257) (lf 66527500755017) (lf 3260747)) (node (lf 90673421184014633310388236) (lf 132505178579089) (lf 62129856929895) (lf 3473785))) (node (node (node (lf 647215) (lf 1695900) (lf 647215) (lf 647215)) (lf 94905178115550791936065562) (lf 68725987057749) (lf 8389615723)) (node (node (lf 119307817394327) (lf 13893058618) (lf 119307817394327) (lf 119307817394327)) (lf 9371806279240076607646) (lf 6913024035) (lf 3260687)) (node (node (lf 15235063971) (lf 16912449615) (lf 15235063971) (lf 15235063971)) (lf 12175328519692063703106) (lf 136905372803303) (lf 3490135)) (node (lf 16040468655) (lf 14698569875) (lf 140203773485287) (lf 3473791))) (node (node (node (lf 5436219409) (lf 13422362664) (lf 5436219409) (lf 5436219409)) (lf 106115557187741) (lf 9298167940976811344028) (lf 9372081034554964132026)) (node (node (lf 14832378013) (lf 117660629778496) (lf 14832378013) (lf 14832378013)) (lf 680003) (lf 128108474425509) (lf 3424553)) (node (node (lf 15369281669) (lf 136353804124246) (lf 15369281669) (lf 15369281669)) (lf 7315628109) (lf 15906726059) (lf 3457381)) (node (lf 62126769446929) (lf 122610110882003) (lf 132507192107241) (lf 13422362631))))) (node (node (node (node (node (lf 1204357) (lf 14227767303) (lf 1204357) (lf 1204357)) (lf 132504104607889) (lf 999917878962176198) (lf 132507057856689)) (node (node (lf 14027071633) (lf 15033172008) (lf 14027071633) (lf 14027071633)) (lf 103916399599773) (lf 53332690034775) (lf 1711436586065559612)) (node (node (lf 2214846491) (lf 136352327729216) (lf 2214846491) (lf 2214846491)) (lf 1859779) (lf 1062977070778040484) (lf 3457325)) (node (node (lf 56628540137507) (lf 131956428636256) (lf 56628540137507) (lf 56628540137507)) (lf 15906480325) (lf 68727060930667) (lf 3424615))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (lf 12550824083) (lf 123709622493337) (lf 13651140118577370775602)) (node (node (lf 1745049) (lf 123156845821996) (lf 1745049) (lf 1745049)) (lf 35738356244511) (lf 140202699579551) (lf 14093884494345342271550)) (node (node (lf 53330676293663) (lf 16644595832) (lf 53330676293663) (lf 53330676293663)) (lf 8412670172895966150788) (lf 1044962122311188646) (lf 3227975)) (node (node (lf 10994736881380318601250) (lf 138555109113976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 62127843418185) (lf 139104396091597) (lf 3506545))) (node (node (node (lf 684626317392527492) (lf 138548666662936) (lf 684626317392527492) (lf 684626317392527492)) (lf 8120705079) (lf 14832853147) (lf 7986798647)) (node (node (lf 118209782145171) (lf 125356540198966) (lf 118209782145171) (lf 118209782145171)) (lf 140200686117047) (lf 1013431976714764496) (lf 3350935)) (node (node (lf 123705863905425) (lf 14228774996) (lf 123705863905425) (lf 123705863905425)) (lf 119311039013063) (lf 62129454227497) (lf 3342673)) (node (lf 130304007577765) (lf 8265082710607389065360) (lf 69826438324327) (lf 3375485))) (node (node (node (lf 1302663) (lf 15436316774) (lf 1302663) (lf 1302663)) (lf 9224227824150619963546) (lf 139103053766869) (lf 8523833403)) (node (node (lf 1270064574955216914) (lf 126456320278586) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 4362575905) (lf 15504007331) (lf 3522841)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 1794255) (lf 136904835899593) (lf 3277151)) (node (lf 16040452263) (lf 186922681647172) (lf 1974385) (lf 1278087)))) (node (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 999917328870719638) (lf 1085498367919390896)) (node (node (lf 1237139) (lf 16643981352) (lf 1237139) (lf 1237139)) (lf 16980123837) (lf 53332690001951) (lf 139105067180221)) (node (node (lf 4228112407) (lf 1597519) (lf 4228112407) (lf 4228112407)) (lf 46734143692805) (lf 61029808136231) (lf 3359035)) (node (node (lf 127005875298467) (lf 126459138850916) (lf 127005875298467) (lf 127005875298467)) (lf 15906480269) (lf 62129722662989) (lf 3359083))) (node (node (node (lf 581639) (lf 10201096216) (lf 581639) (lf 581639)) (lf 1499191) (lf 123709622395033) (lf 1859795)) (node (node (lf 954848893111255172) (lf 138550008840236) (lf 954848893111255172) (lf 954848893111255172)) (lf 69823216705591) (lf 1843297) (lf 140204578693311)) (node (node (lf 10625612834976808763408) (lf 13422420040) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 98531217785703672605851654) (lf 62129454243941) (lf 3424585)) (node (lf 1053937981860438178) (lf 62127843385361) (lf 139104127590573) (lf 3424627))) (node (node (node (lf 1207006482650996740) (lf 12215091254) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4362412057) (lf 14698569883) (lf 16712007896)) (node (node (lf 7896026202252887867526) (lf 138550679928886) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 140200551866551) (lf 1013431976446263456) (lf 3514795)) (node (node (lf 8264866511433774596240) (lf 15301640271) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7969930299079227113608) (lf 66528037642313) (lf 3473749)) (node (lf 8707709976289488437388) (lf 5704933395) (lf 110621361574202983892762670) (lf 3473789))) (node (node (node (lf 1695919) (lf 17046929534) (lf 1695919) (lf 1695919)) (lf 35738222026797) (lf 139103322218701) (lf 16980599003)) (node (node (lf 120409073868947) (lf 139650460008506) (lf 120409073868947) (lf 120409073868947)) (lf 106115624304816) (lf 59930430971973) (lf 3359011)) (node (node (lf 55528088969221) (lf 136353669906516) (lf 55528088969221) (lf 55528088969221)) (lf 1925339) (lf 1117024664621449416) (lf 3440993)) (node (lf 62125695688749) (lf 14832836821) (lf 62129722499121) (lf 12214255623)))) (node (node (node (node (lf 873787397950718084) (lf 16107233392) (lf 873787397950718084) (lf 873787397950718084)) (lf 1499315) (lf 123709622509769) (lf 974947)) (node (node (lf 12013723795) (lf 102266124582956) (lf 12013723795) (lf 12013723795)) (lf 12684992669) (lf 69825364418591) (lf 1139548160517701820)) (node (node (lf 14966595743) (lf 14362001475) (lf 14966595743) (lf 14966595743)) (lf 117111747322053) (lf 108203214755541699262988326) (lf 3277119)) (node (node (lf 26940786663461) (lf 139653278580836) (lf 26940786663461) (lf 26940786663461)) (lf 778319) (lf 68726792429645) (lf 3285391))) (node (node (node (lf 1630343) (lf 13892780056) (lf 1630343) (lf 1630343)) (lf 855784546461073558) (lf 9150593986187843240088) (lf 8523817079)) (node (node (lf 47832447000599) (lf 12214362166) (lf 47832447000599) (lf 47832447000599)) (lf 69823216672799) (lf 1585320401457348640) (lf 140204511576254)) (node (node (lf 106113677910169) (lf 123158724870216) (lf 106113677910169) (lf 106113677910169)) (lf 8486430125394151096454) (lf 66528037642343) (lf 3162443)) (node (lf 33538393350181) (lf 123709085556937) (lf 9298226494919463764140) (lf 3408249))) (node (node (node (lf 918828891648401540) (lf 1597596) (lf 918828891648401540) (lf 918828891648401540)) (lf 1531963) (lf 68725987057755) (lf 16712007896)) (node (node (lf 10805780631) (lf 13087752250) (lf 10805780631) (lf 10805780631)) (lf 140200551833759) (lf 7181475939) (lf 3162383)) (node (node (lf 11208532131) (lf 16107823216) (lf 11208532131) (lf 11208532131)) (lf 647245) (lf 132506789404901) (lf 3408215)) (node (lf 7449600047) (lf 14698586323) (lf 140203907735783) (lf 3383707))) (node (node (node (lf 3288473609) (lf 12885426216) (lf 3288473609) (lf 3288473609)) (lf 1423172670715281452) (lf 139103053717661) (lf 17114816699)) (node (node (lf 103914654638235) (lf 12885549120) (lf 103914654638235) (lf 103914654638235)) (lf 106115489988768) (lf 13134568224772871192612) (lf 3211559)) (node (node (lf 15369281699) (lf 125358687682646) (lf 15369281699) (lf 15369281699)) (lf 7315529805) (lf 109412288176133265261609002) (lf 3375461)) (node (lf 62125695672337) (lf 12618104422856248672278) (lf 13577312605488510795824) (lf 12885426183)))) (node (node (node (node (lf 13221568645) (lf 16912539772) (lf 13221568645) (lf 13221568645)) (lf 12550856883) (lf 119311441666201) (lf 1007699)) (node (node (lf 1745043) (lf 11543371820) (lf 1745043) (lf 1745043)) (lf 9298023808194401632412) (lf 140202833862871) (lf 14093884496544902529118)) (node (node (lf 12819095703) (lf 15302418532) (lf 12819095703) (lf 12819095703)) (lf 125907840311429) (lf 131407277777063) (lf 3440961)) (node (node (lf 1400875) (lf 139653412798566) (lf 1400875) (lf 1400875)) (lf 1827023) (lf 132507057873069) (lf 3408241))) (node (node (node (lf 40134926016521) (lf 125354526933016) (lf 40134926016521) (lf 40134926016521)) (lf 104465886920854) (lf 104576584825608357357961242) (lf 8523800679)) (node (node (lf 100615582834835) (lf 13893025846) (lf 100615582834835) (lf 100615582834835)) (lf 106115691405471) (lf 123710025179297) (lf 3227907)) (node (node (lf 106113677893777) (lf 136352864600136) (lf 106113677893777) (lf 106113677893777)) (lf 12101532530700077023300) (lf 66527500754985) (lf 3293515)) (node (lf 90673421238059478307602444) (lf 132506252353737) (lf 69826572574827) (lf 3506553))) (node (node (node (lf 9961593105864873607174) (lf 14228357204) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 138001528610971) (lf 68725718556749) (lf 8389615707)) (node (node (lf 14563942553) (lf 116560715481146) (lf 14563942553) (lf 14563942553)) (lf 1581121) (lf 15504023779) (lf 3293455)) (node (node (lf 11476983971) (lf 16913129596) (lf 11476983971) (lf 11476983971)) (lf 1695949) (lf 132506789404873) (lf 3359067)) (node (lf 11745452199) (lf 8043744303020015894674) (lf 140203773452463) (lf 3506559))) (node (node (node (lf 10805715085) (lf 647208) (lf 10805715085) (lf 10805715085)) (lf 139101174472891) (lf 9298167940976811278492) (lf 2072701)) (node (node (lf 12684861581) (lf 123158187999296) (lf 12684861581) (lf 12684861581)) (lf 811075) (lf 130307766132901) (lf 3522857)) (node (node (lf 1026915284114751620) (lf 138552827412566) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14832771277) (lf 16040943787) (lf 3506533)) (node (lf 106114751783085) (lf 119311441748119) (lf 132507192107217) (lf 13422878792))))) (node (node (node (node (node (lf 1335429) (lf 14228185172) (lf 1335429) (lf 1335429)) (lf 1080969475564880044) (lf 999917878962176150) (lf 132506789224625)) (node (node (lf 14027202705) (lf 15301640232) (lf 14027202705) (lf 14027202705)) (lf 139100906021037) (lf 69825498701915) (lf 14020088513050138345532)) (node (node (lf 4228128799) (lf 138551351017536) (lf 4228128799) (lf 4228128799)) (lf 1613893) (lf 1044961022799544484) (lf 3522861)) (node (node (lf 88859811120685952352403462) (lf 136354475212896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13758931085) (lf 68726792478821) (lf 3457383))) (node (node (node (lf 73735) (lf 100065759117336) (lf 73735) (lf 73735)) (lf 1466533) (lf 136903762026697) (lf 2056419)) (node (node (lf 1286277) (lf 125355869110316) (lf 1286277) (lf 1286277)) (lf 69823350956091) (lf 8265145767599913156766) (lf 115457101795695841518534718)) (node (node (lf 53328528744465) (lf 16912449603) (lf 53328528744465) (lf 53328528744465)) (lf 1630279) (lf 1071984270166769830) (lf 3342663)) (node (node (lf 96218878664867) (lf 139654620758136) (lf 96218878664867) (lf 96218878664867)) (lf 62128917192781) (lf 139104396091565) (lf 3539313))) (node (node (node (lf 900799099506311300) (lf 139648178307096) (lf 900799099506311300) (lf 900799099506311300)) (lf 3691323417) (lf 14967070931) (lf 7986667575)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 140200686117039) (lf 8302034753247350751392) (lf 3416479)) (node (node (lf 123708011454617) (lf 14362001487) (lf 123708011454617) (lf 123708011454617)) (lf 128107668906183) (lf 66527500738633) (lf 3375445)) (node (lf 6936768500368374268044) (lf 1728595) (lf 69826438291503) (lf 3391869))) (node (node (node (lf 1433735) (lf 16107405424) (lf 1433735) (lf 1433735)) (lf 9224218816401005428890) (lf 139103053766813) (lf 8255266875)) (node (node (lf 102815008792731) (lf 131953878499386) (lf 102815008792731) (lf 102815008792731)) (lf 4362477601) (lf 8634112179769926238370) (lf 3195163)) (node (node (lf 55528088969251) (lf 125358553464916) (lf 55528088969251) (lf 55528088969251)) (lf 1925327) (lf 136905372803273) (lf 3318163)) (node (lf 16040583343) (lf 1531274456545771588) (lf 62129856946257) (lf 327687)))) (node (node (node (node (lf 1335443) (lf 15301640199) (lf 1335443) (lf 1335443)) (lf 3959873587) (lf 123709622509781) (lf 1085498367650955440)) (node (node (lf 1269907) (lf 16912449576) (lf 1269907) (lf 1269907)) (lf 106115557073053) (lf 69825498701855) (lf 139105000063196)) (node (node (lf 6375596055) (lf 1695939) (lf 6375596055) (lf 6375596055)) (lf 55530236715013) (lf 65427854647335) (lf 3244349)) (node (node (lf 127005875364007) (lf 131956697071716) (lf 127005875364007) (lf 127005875364007)) (lf 1695823) (lf 62129722662957) (lf 3162479))) (node (node (node (lf 1122439) (lf 13087473688) (lf 1122439) (lf 1122439)) (lf 3691307031) (lf 136904298930329) (lf 1859763)) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (lf 69823216705583) (lf 53332690051153) (lf 140203773386943)) (node (node (lf 10625756950164884619280) (lf 13893173320) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 98531217821735768159698950) (lf 66527500755045) (lf 3457353)) (node (lf 1053944579064430763) (lf 62128917192721) (lf 139104127393965) (lf 3473779))) (node (node (node (lf 95118293082253) (lf 12483526714) (lf 95118293082253) (lf 95118293082253)) (lf 8120705065) (lf 9224371956933029675162) (lf 2040040)) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (lf 140200551866543) (lf 1013430876934635680) (lf 3547567)) (node (node (lf 1335331) (lf 15302516836) (lf 1335331) (lf 1335331)) (lf 8560226109437932765320) (lf 66528037642281) (lf 3490133)) (node (lf 7449485359) (lf 6107619411) (lf 132507192090855) (lf 3506557))) (node (node (node (lf 927837191354318982) (lf 11543085096) (lf 927837191354318982) (lf 927837191354318982)) (lf 68723839311931) (lf 123709890863261) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 12885450816) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115624304800) (lf 13134568226422340206660) (lf 3391779)) (node (node (lf 55528357404677) (lf 138552693194836) (lf 55528357404677) (lf 55528357404677)) (lf 1053962173398220994) (lf 1925227) (lf 3473761)) (node (lf 35737416605737) (lf 990910679573217476) (lf 13577312605488510992464) (lf 12214919222)))) (node (node (node (node (lf 4630618117) (lf 16643981319) (lf 4630618117) (lf 4630618117)) (lf 1532083) (lf 136904298930391) (lf 974931)) (node (node (lf 14161207443) (lf 105564659515436) (lf 14161207443) (lf 14161207443)) (lf 16980091053) (lf 105785658228184424664121374) (lf 139104060407996)) (node (node (lf 10671579287) (lf 14362894422) (lf 10671579287) (lf 10671579287)) (lf 125907840344261) (lf 108203214782563847118569510) (lf 3350935)) (node (node (lf 22542605918217) (lf 131956831289446) (lf 22542605918217) (lf 22542605918217)) (lf 909391) (lf 68726792429613) (lf 3309935))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 104465887019174) (lf 6376104027) (lf 8121147495)) (node (node (lf 47832446984211) (lf 13087719478) (lf 47832446984211) (lf 47832446984211)) (lf 96111964126363120197550110) (lf 1585320401457250336) (lf 140203706269886)) (node (node (lf 123708011454623) (lf 125357748158536) (lf 123708011454623) (lf 123708011454623)) (lf 1646665) (lf 62129454243913) (lf 3195211)) (node (lf 59927477755949) (lf 132505178579145) (lf 9298240007367613317292) (lf 3424633))) (node (node (node (lf 647185) (lf 13423050824) (lf 647185) (lf 647185)) (lf 94905178124558541550665770) (lf 68725718605909) (lf 2056315)) (node (node (lf 10268893321) (lf 109963645616186) (lf 10268893321) (lf 10268893321)) (lf 7084410014100092207262) (lf 6778806307) (lf 3211535)) (node (node (lf 11476967587) (lf 16643981391) (lf 11476967587) (lf 11476967587)) (lf 745551) (lf 136904835916005) (lf 3424599)) (node (lf 11879702695) (lf 14698602707) (lf 132507192058031) (lf 3408255))) (node (node (node (lf 5435957257) (lf 548904) (lf 5435957257) (lf 5435957257)) (lf 12953559227) (lf 139103053652125) (lf 16846250171)) (node (node (lf 14832345243) (lf 13893107776) (lf 14832345243) (lf 14832345243)) (lf 565315) (lf 13134568226422339960868) (lf 3375401)) (node (node (lf 11611185285) (lf 126458199326806) (lf 11611185285) (lf 11611185285)) (lf 6241755205) (lf 16040960235) (lf 3391845)) (node (lf 62126769446953) (lf 12618104419007622332438) (lf 13577312605488242360368) (lf 12886007872)))) (node (node (node (node (lf 1155205) (lf 17046757502) (lf 1155205) (lf 1155205)) (lf 12282388643) (lf 136903762043033) (lf 811091)) (node (node (lf 1286297) (lf 13892943916) (lf 1286297) (lf 1286297)) (lf 1564735) (lf 140202833862815) (lf 14093884496544902529086)) (node (node (lf 14966579351) (lf 15436636262) (lf 14966579351) (lf 14966579351)) (lf 125908377182341) (lf 128108608413863) (lf 3522881)) (node (node (lf 32438747504683) (lf 136355548954736) (lf 32438747504683) (lf 32438747504683)) (lf 1958095) (lf 139104127639781) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 855784546461073558) (lf 14967087323) (lf 8523800663)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (lf 140200686117051) (lf 123710025113761) (lf 3252619)) (node (node (lf 123705863938193) (lf 138551887888456) (lf 123705863938193) (lf 123705863938193)) (lf 12101532526851584983048) (lf 57731273269289) (lf 3342667)) (node (lf 97318390292645) (lf 123709085524113) (lf 69826572574823) (lf 3539321))) (node (node (node (lf 1302673) (lf 14362574934) (lf 1302673) (lf 1302673)) (lf 7010609527555859234970) (lf 12839492374438441861196) (lf 8389615675)) (node (node (lf 972865490711134344) (lf 117660227125306) (lf 972865490711134344) (lf 972865490711134344)) (lf 4362592317) (lf 15772459235) (lf 3326223)) (node (node (lf 15235080355) (lf 17046683727) (lf 15235080355) (lf 15235080355)) (lf 1679555) (lf 136904835915977) (lf 3490139)) (node (lf 12819226795) (lf 1744981) (lf 8855513644349823500462) (lf 10200743943))) (node (node (node (lf 11879456909) (lf 1695784) (lf 11879456909) (lf 11879456909)) (lf 12685107373) (lf 9298154428528259072156) (lf 68726792364093)) (node (node (lf 14832607389) (lf 125357211287616) (lf 14832607389) (lf 14832607389)) (lf 1614019) (lf 128108474179749) (lf 3195179)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 15906513101) (lf 9224444023324234498218) (lf 3539301)) (node (lf 132504104607919) (lf 122610110881991) (lf 132507192074417) (lf 1695751))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c33488910d8e242404f824d108d2b8e334886c95af10c432846c78cd21b1c4484a5f8c9626c454246c7851a19a43638941103e24ac315822b0042297c4d3864f0ca2157c20d8431108e091c46789c7002a2aa60aa89fc938f18ac007808d138e08ec0f1823894bf19a41298ada93570dfc1be86968df71ee437d46c78cd22b5c36347498aaa1412363c6691256258452f86c7132a16ac33589aa8d8f19a4363854b11211b2e1d484b88d8f19a436389a70d96193a363c6cb06160cdc3348961103e24ac315862711220924129824f119e211c484828d0456059401080990e92005436381550eaa2aa411d897f066602bc31c83c90a4a0fdc194899c95c313cc56fca3307c92b1e062823a8d970c2c56386ca8eef18ec46747398e720d6a365c669134e14ac44886cb0cd21ddc146824f12111dde315822a8d9705943a486c70f6a1ddc3a686cb0ef613cc56ec6150c951dde1f286170c951d263a4877715952b6e4238ad9813e21b2569ca250df12b1e29586691256258452f862b0ca22b4c346822b02ca2b1a569c30b0cd22b4c3bd86cb0e9a0fa4228869715af0a644364ad38cd218ac5698165149622bc0b5889095ab134c2774ad38cd214ac1858961125619ac27984f709a626742ad89a30b1e22bc14b89ab8d2e26ac4364ac7861616042d284f713461ddc3bd86c70d961cac3a683e5158e0f244c5897f0752107c1a18847007e2242568c0c108112b3e185854309ed2ace0498ab2959b134c2c784f0959713cc564c61f07c92b1e2158417128225fc562c30b14352b0e18583e895830a7c11b4abf883e194255ec42f0ca12aee14886969573030411c4ab780a2040239dc31b0a111b061ad86c10e752ad60bf85149567045c0784ab18d0e186c2784aaf8bee0cf42dc83270a512ab610a823a955715441d483409553092412988cf108e0854553c0c1047529fe2af8a7e954b018410082db05e52a8e130825f0cf2045c0774a5d94ba1a441c18a5e954315843274735874e0ebc1ad804d0e6a1f043694a9f8c8616fc24585f707e61e6c3a9c7d50ea52a7610e82b904c52a6e047844501dd2a6613b8a97842e08aa38ac6db0f2a1c5254ac5410b16192c4d9868295270454041806e95230a344fc4a8f817e01ba4e8c9d10e19291e3348a46951b08140ff806e95170f040374a898106076c0374a878b7e122c3514a8589a613c20fdc1fb15070ebc2fc4a818cb21a0a52ec6970d26166c2d28a5c94ff0cc451f862d0a4929f61e483f48d4b0cfc03b833c8d471a9430986a294f7199412b4a798f961d2e3dc874a94ef027c42443e78796115c1f34a758b7e17ba539c331081929c641b8a6f81522082536c4e10a0929ae51385f894d31cdc1ad42d184da23aa167c2cf05a201ba533c49d0d6928d615d8a3494cb122c3504a63859a08e2530c849013e208a52fc66b14bb19b41b74a5b88ea0a4c3494a59858e0b240374a0388b612e23c0ca030f01295e15c823894ab13742814a5382e6292a528c5f7149f1e7c364c6c90f6e192a526c2d50471292e14b822a949319a43474a478baa1aca522c6c714871ed43254a418cea09a251fc331081128f632c85970d0528ee32f86848e0b06f4382868294731e8c3e64a37858a1aca51ac2bd00dd28ce3bd87a30e9928c6160823c945f0764516c11300dd0d4e1cc839b06a528ae21886548e0b1f343d18704936326c43bb4a298bf213dc513c79d144b1f243bb4a23843208aa510c28d0455287e2d38690943b1b243b64a1b87920f92373c7c30dcd1c0e3e48702943316b43484a178aca194a37fc7c30dfd28564dd87b4942719bc10b82669227244c00a4a11900e251403747798f721de246ac8d50fe60052507c431083a25ea506c69d14171f4c3b44a0989fa08aa503c11b01dd2816209865094071f543cd4a018b8216ec4ffc05d06b61b5c3e1873693fb08dc11d811d019527ee23a869293f319a434849f78aae193a3b8c7730ee127d625a89f38f8e1f243b549f193ae1e724f7c5f10d3a27b63e9879a8f0b1ee43c247d38faa1f4a4f5c7850f721f624f4c2150471279e337863293cb1ee43db49e387ea27863ec87b90ead277e1e98404937b26f443d47a98c4a1a143d489d18faa1f124dec6b10baa26f429589390a7a193c49e49bd93a222e44de893d049221ea4eec7a90c491b7e39386c580ba1b1436f49db826e052403749bd93a222e44de893f0d62175449c87fd125e242c19a85b90d6a0a7c4ed88f3057e235c32f820f0c8a193c43d8561030624dc26985130f061e1c36386cb0f561c243128231078e091c057840d106224cc4e983c91261276e120887a93ab0c1c1f249d18d6a0b1447989d513a11d3e20f89328d9b1b343a749d9839a072c0ab81b08e371c6c4ebc7c90f8d2756126887a93a710a432849d19062273e04f8856939b02a442b49bd8d6226f4349829910ad26f62e8892f121626f24e5c64509a605ac0c184f10a261dd44e4c7d50f01271e00a8193138b023411d49c3800a003c0be49c182b6139a35fc00100ba1aec3e186d68d7b000435f86bc937f1e8c3bd471f8d9e1c7a4dec9ab10ad26ee3e48748937300041ad86bd0f621ce24dbc28d0d2126d632f86828d87000436286c293671f1c4d8c7c90f6926be46b88e311ba0c2c1f0436b86d600524d6c0b507ed26ae233847706dd) (q (ReplayFast.packedGroup 6 0x24ae34986970cd619b42d780089253040404d80f0924b156c32749218022004c3c6491f8fa61a7a48ec6930d2e19ac33685af11e1246634986970cd619b42d78917802600443e149138d261a5c335866d0b5e243e009801111a9243600980110f55242e01f8aaa8ff3004c3fc48f1802600443e048b78b1e272a44cc1f10bf121e61c986df065d21560b58acc905f09041218822903f155c26e85078a0e14141c28320902b0a3434b86930c9e0bbc17a86690c0a076416d881180be08222bfc5db09c615fa406c2b904f20bac579880b817e2d0a26fc4df0c65201e10e82cd1481200633a8260888b221c2c5888a81db111433c80ed0ffb088c13340ed8cf20da4076822504cd03b607683688ff300443f247f780221ec23f5c645161d1fa600589c68db7191c36d4015902a00523eac80d0fa91f2640e87c88f871f843e147c190321f023dcc7ef0f711ec63fb87b08fcb201c48947af90161eba3d6c8130f591eae3f287aa8f4720443d147a1903e1e823c7c7e90f1d1e363f5878c8f0f1ff43c343d58cda0f521b7c80306dd1c5e4008716860300d4180433387360cca19ac39b06691d9e4018766865f0e4c197432d87260cb2195c39306550cbe17c832e865b0be4196432b85f20caa1b7c7f906dd004e009836e801300241b7401180220dba00ac92100291f5648c80148f9324a400a47c3905e00523e0c92500291ee645b80148f6323c400a47af922e00523d6c91f00291eae42a80148f47247400a47a1925600523c7c87900291e3644c80148f0f242c00a4767921e005238bc90d00290da61b4801486030c0400a4303860600521afc35f00290bfe17f8014860b0c1400a47138e2e1c4a375c7170dd50d6e3b3835a80bb1d9c02e46f38f621bca392c7b10e491dce3e18a6880031f0c00046d58f821b52390c7c10f1d1bf639086fc8e0f1c84383473d8f721cf2396c7b90e591bc63e486f08dbb1f2436e46ed8ee61bb23adc7730eb51cc63b987308ddf1e8c377475f8f461e823aec7a30f0d1cbe3d1872e8aeb1f542ba443d8faa10f20a9c7d502a518963d786248e7b1eb431246f18f5618922bac78d0ae910f63ae843c8ddb1d7c21e435b8e7a0d6a0a9c6ed02a51bbe37881528dbb1bbc0a9405d8dba017236ac6d500b91b6636c805c961f0c24587444f889e2d024e3c011138d1cd61c88734954b017c55245c9872e172252ec2ff14b9272e29989ca9687087411c444f84062d0a1eac3d5089d29fe20d8a7e950b14bc54241878056061a2e5c3970b950ece1c883b28b9b0e5c2e64499872a126224bc395092d01060138040865f00b4197432d805a0cb2195c02d06550ec61c883b0817700a405d4b29873e2ca235dc2cd0d752a261cf8a8895270e745494a538432294a190c2ff0641011e0178046808b00bc02243c587320f12065c0310195032601880c8832700cc0c945df873e177a0c8c033032112a61ce84a887bb0c0c1ee432385fe0c8a2f0c39f0bc1270618289c089cf0c1427344ab873a12aa253c39d094d0cce18083328bc70e7c2f1433586020cd2066c0310199012601780488afb07842be4a9b81ee2a6a5b5c5bf16d3134c2894b67960e1a125b2c2c505e52d8e19885208db70f2405a83f484cb099402e46bb8cea1ae215bc6db056d000635d8000838f06c40e34b6186160cfa5afc5490a9e263a517c7bb137e13da386c7d50e1927760418a2e8e6f031411c425b8faa2772072c0e504b506a60d482608b930d6c2e487370f861e425aec7d30f652d6e063823896b318ac35a4443888610fc35a41cb87120e2c0e54b0196021a1211ac031006608d25abc5770d6126ce4d9868086fb0df41c4860c96a318dc29a864a968309ec5a88b4096ab03bc1314b53892a12444ff4b518cea0afc13d81ff151a039c12f8263044615f435946e98dd201725a7c4b306720fca5a6c05d025a1ba636a87c10dd12d2e030805f05b52d262ed86b28f2b0e741cc84cc8e2b1964342447f86ba0d9423f46db8e2a0172132c7950db5097e132862b04bd1dde31a8776968f110c2228262968b2384476848b11bd0c9617f8324968709e45a0c2bf05e12cfe2ae85d50c1d29161e483e28f8f29143e34af784f62bda59ec29f167716e434f4441888210fc2024b3985860b040374b3785a60b540374b358182037a599c64b07ee2cc63a987b295bb150456e84f0965f0f241fb4b2d8b2e164c4c74b2b875217e2240c4dd0a4111ee240836108f52ca626e84df0bc515f62be81ac964f0f3c24283f2964b19643504b238c72192a590c639163f150432547b78f6e1ee43cf4b1d815e0fda58dc33d07e61d4c3944a1d896a1d5e50e87569633267432288ce962f25fc32388ce8e7f1cfc1ad444f88ca113a58ac3ab068128b611d823903c628b2589cb0d14f21a12588c3c906160f9451984ee961f14dc1868b0f0a2a14440c285bb13712c3e26c84db13712c3622d83e29617159c584c42b0ca92c1e30e83e2960b05fc11d4ad586162b52581c687160329e41f14aff882e194257ec18d13f92bee3418af993e217e257bc2bd01ce097a57ac3290a292bce10081fd00dd2bc63bd84ee94731a043bdca390ef52bbe211865095db0a2411546e58b161a0a367c6cf0dc91b5e36b805c95d7134c2884ae98cd21b1c4b88ae7815221b2572c11b01e12b8e2af864c8d8f) (ReplayFast.packedGroup 6 0x158434b8bab0d26169c2cd85a50cda0084009817c95a71794424887f05322f7c529892b15a52dce04d884895a7026c3c7499b8012004c008878e903b0a9c5d845c585222faa109cb730b8a23344b78845134a084c4d08c0b103a25743278aa10ca214ac2b3855b132624fc4cd8c03061600fc26984f30efe1df436787310d9a0d0c19f83e9065225f420b89890962034c43580af051627a417a86f185862a32109c8cd11d62114605896f0c9e14ac32882150bca2114378821313520b144f482f3046e0bbc0eb817f05120a2c456820900be2ffc49f803f15a6264c4fb8bb695a7300c2c78acf15a6066a5ffc55f0836064c00780ca8de307ac0f88c0105e9084e328864f180a199429582151806084c4c4842b082e24fc4be803f06160f2431f83e50e8e1d443a687d30dfa1cbc4df819b06862b3c0bf85e7046e0a7c34f42138a56301c332852b12b6249c40d855f0836266c4be85bf0c7a134c1e4848b17fe1a743a387750fae0f945fc85830de20c441898211042626e2605c24d120d30262158ae2961f09ac1368bab115a21ac0bb8173161d30164c98c0510d5301e49f803f06162e4e1d483430e5626ec5128b92980b0a2c5d5817b02ea2c3a5ffc48b0c7e1d4c3e98a7d17fe02bc14f89e8980705940b58bab18030a244564bff8cca2ec4532899b173e25f240cc11f019517165b985c510312ff62df863d0d392fee19885288b07160c26a84f097f30f2c22983e297e316f42c185f0956f0ac4350481997e2210c55b866b12b219b447888cb042a1a5c48e85ab049a2414115802102fa206400780ac956f2fc43494ab3862e15642814819842a20644ac8b7102aa08dc11d8b3915662ada4f7c5390b7e27ba029c05313b12fde31f897a97eb27b42f84bf38cd6167c34a4bf1853221a25f7cb7110d11fde0788101015917165b985c50fee22fa3fcc0090ff11fde41b824d11f20a343fb4bed85321a4a5f5c2f505de0b0c5794be98abe134c4724acd9126231456688c696eb23dc5ba490d801224325eec29b122517165b985c517ba2f043fb4be786162f9619f84f317c7289439547f78c9e1fdc34b869317562f7c302859b0b4a19b427e802105ea05f447b801297c326ec5614bc1851a2f025efc64f042a1a5c3498bab0cd619b427e80210b6605f41c6800f02aa02b411d8ab302012f7645988158fee2052554c64f042a1fcc4898aa897b719941538a6497b305ac2784bd78aee177a5eac17f17a708dc11d811d17a302340654bcf917a004c00480110f712f3612688d097970a644274bc98476078c0aa8192978f289c2f84bc5842a05d40bd87b1018a2efa5e1c09b0f612f0614c88508b8b09342e24bbf847208ec5dec1e303252eee3328a64977313742ab8504976f064c5dac00f1767001c0564bb18cca2e725d6c56516d92eae10a822a9753148429281e50bc12e9e34e8ba593c20fca514c1f10b1e0ea45144b8f861613ca504c45308b21cfa2e2c8270fc220a410a864f0b8a282441587f7051a2aa634b822b004213f40be800f1551282641c83c90c9e14ac3288215141220ec2158831171e21042ad8561107e20f432183290616134c5d484f30eea1df43a9873107e62e9419e4b8f8ca20854504883b085620c441c83c90c9e14ac3f08bab171e20f44fb883f06522e9c42386c70d261a3c14c84f90c66024405689fd07ba001c24d81930d62079c35a4ba78c86199415385bf173a1f743ed875b0ebe0fcc2fb8ba589060e842654b8f86162e9c5d48adf95be2b3a504c64f0a56194425684330ace157c2b28841107e20f45d584d3174e2ea42788a250f3a17c42df8bb08b8b193c2958651042a105c20d883b10622824420855b0ac220fc41e830b09a62ea427987750efa1f4c39886cd0b8a20ac14686970c0a0bd22e2c52b10661f7c4168bb10cca0a9c31e86a10d3e171c2e28b8f07560e8c5be4b8f86160d0c01e8b8e9413194420d8831082e20ec327852b042a0ea45d58bad107a2e94415828d14121a5a5d2c2150c9e14ac328841b1062105c41d83a9175a20f44fb883f0bca2e945d8c6c7175f2e843494ba585ba1a6433282a717492eb65d38ba90bf2289c5674bab83e207dc3fb8824975305940b58a4b10492e9e2c0858f0d2e0a5c4124ba5905621040fb88471076085428585bf0a722e743ed875f0bee17c41d485811062106c3298565107a163c4128297149605cc34a81770fd21f0a5d1c5bd0ee5299631f8a6497430a644104b9f88362b8a5cec63d0b7e1a7a555caab10412dce5b98b9b848e21125ccc6d90e4a0cb25cbc72d0f3d2e5626985149727152c1858aca9723056c3194b8f958611645be490f8012243a5c6c29112252dce5b98b7e97171b1c5c4c28d0d252e1e4ac86970b3616944788b858cda1a4a5c1c2911703169c34b48f1801223c248ec959125624725bfc24710852df6243848f13fd2dce417824716e52dee44f88a90b4a2486004892096f300443d14b77879a0f8a5bac013002200243d847f7852e1a5c349862b0fee0bd40e28a4a8fef1a4c33686970b5e168447b892b00261fda5b9c22d1056205448cc835052224625b8c0a701361f02489c8db12252dbe2c78ace96db106c3264b6184322d060b9822a961f026c3e449139256244a555c09b0f852466495891894d3026c3f24a41813600524e3c54b16c1))) (q (q (ReplayFast.packedGroup 6 0xa4c6438baa99eb26ec67e4ce593761d52588c64f1a06339467f889519ea238c57f88df15de2374328842b11ae33dc58888e50ab621cc473816b17d21df45c486cd08a233f267bcd030b020a3467b4cff91b62e34148846d08c233fc3484ce591b619b4335890f08da341c34b85a511ce339447185811a062e3444a8aef11ba2bfc32888df0856235c185887302d62b3c3be86cd1435341e1468d02962314c45884d039a062342682ca3307c1340e3288873085e340612688289623134c5884be98a562b3c2788be911ad33fe2d0890e99fb0f241ef89ae99f710ac3284cf9848222c267bc8db0d221a5c336866b08da243a67acbcb19c933ce335890e99e3028c04c88d49837306c4274cef813a02ac46a473b99da13f42cf873b19ba1a4a489cced1226168466e4ced8d221a5c3358cdc8e77236c336866b19be1cec4874cdd91b6119466e4ceb8cd218ca52ec5a30d222974313850299d31d6c3c44ce7977a27a2672c8db19ca19b43358cdf121e11b434b4ce58d261a442308cde99c72fd465b4ce18e5e1dba65fccbf0d61337e46d859f0b56243a66ec473121d336e458865f119930661378c188e3707cc2c982e90e361a0a66cc41313bd335e0f181e50d653356185854b158628cc27b4cd383ba334a0d4c223035103a611280e904c5334e0ae81ac99a30c2c269864306522c4450d87470e9a272439785110bce0cf2667c0210159333610a823694af087452b4ac182fe2b02665c32b0e4a1ce236fc5130a22060436f832a97932f244f44c7b82220322191c02306452a3e59c82370472063c54744938b1231ea1e8c3f707f20f4435e873909261b62664c0b301621afa50eca1d0db5331e34e89ed0bdd33165408cc193e217c260cc26b04e622544278cc11831330e5d58cc182e6306a65fc5b90a2132f614a8bab02e629a265dccad0b2e32e64df87cd0d0532de31f848b0d3932d60bc829517550c261f48bf9061227fa659c45b0d0a1f2c658c74b158532be101828905e932b62cb8bd899571f2c3a58c92995314942908ca783ca0642652c30b0a96328e277861f07c1328620680c9023a0bba64fc59303e22bea63cc28918f12c262b28b08941b283425944fb842a155c5d5817b09f602b43f48632993b228c57f88a4989f315462747ad90ca029c3d64c9b909a029c3dc4c99814e1e1a607c3910726303c5cb8340992f1cbc3a64bc3852a2f0a64ac247049a22ca093c3af024e280a2b8c57104b528062fc85f1075e0e9c5004c9387922c32648c45b0d021f2c3a5877919212f0e5d5802102e62f0a648cbab02ca13c4647c61f161929065d5817702e62902646c58b19170c2c34187cb19131d2c3bc8ac9959213ba643c175183532161ed821b0c65320e4eb86849903026c3d04c7f9376286a60ac25318291eb6432809b0f5931f6145884e98f713545ec4c7985de0bd41008a5898ef09244134c7585162172534c0a714d131ce26a84ee98e3187c28a4c6f8ba219c43584c6d8e72135c35e4c6b8fc6214c4ff40e58c460f340724b07960e1a02634c89518cf0a544274c658aba318e272818d0a453066115821b04323062576c17915d93186156869e98bf07ac2f84c5d8b7a1a7a62dc2eb16b62bca62cc21518af0b1411c4c5585160a244254c5390c2026c05387d498a300fc1a0459188ba16443404c4f842a08ac626c17b02f205d4625c78d0136212a624c391072a12ca623c21b0f710bee17d82f707c131161e583e298870e441cb85ee82cf135c0b34c3d929a246c40789fe8427084c3f088731046223c61e825110ea0a346208b890d2e222c335866d0a82266c2d58886987b208c447825110ea2e246208ae9111618d461e864a98830a345c486970b4a166c61fc66d133530f63d987d3055e19943dd875f10ee1f9c43e828d17121a5c335866d0b02266c1b889ab0b5e21bc61e86a10d3e120c2de84cb110a121c5be8ab703ea2b4a61ec29f05dd30ee2dd851098731d4c1fb46f185ea1bc41774c37858a0bba61ac4e10a1130ce2b183209863029c3e447e184261f841298844902b160c40a858d0ee530be3c885cc985b0854162823698232574009800900221f223fcc253106d1fde4a287f88fc3084c6088c2d106a1f8434b824f049220ac41382f505de08542e282c316721a4c115807f0cda245c01085ab02fa003c3fb49178cda19ac41a8009122d30b61278c2b851a20aa614c6c70d25309e2d1868e96f330845bc4c2596ea16944814c238b4e16bc60f4c218b4616ac60fc95500260024008801496f3263c4a785a5002600245bc4c1d8936132a15ac1f103ee225a159c2b505661b5a0b3c16709e1306e04d8c19814e235260bc2531051245e41a866b0cda245a096c12d09712b4e2fc8ad3075e1b5a60ac24f1055304e04d80a70f85114e22984b49823094c1094c0f87220e5c2fb4c0d852e0a644254c0b86060c14319476187c60ddc1f2445f8d821d8422f4c07853e2e72602c2fb05ee0f9221ec3cb086e0f8a084c3cb08a6121c21e4107820e04243504ba3872e0e5434e4ab78cca123c55b4ad38bf217c41d38ba2855f199415785c30d3d20562c184f706221dca109c213111e22345698815105e21c24cdc87f13352056569881510e9300e3ed875d0a211cf639e87d89803029c3c74ad390fe2b4c4458bdf17ff0a644244bdf8c9e) (ReplayFast.packedGroup 6 0x238c47288df08b6134c522874d137e1d7c690843911a12bf6473864f066e306c471856919da234463e8c6719ea19445d5816515fa23741858acf146634d257ec2150fe6281404e8afd19dd350e44a8289175605cc6774c1b9a8605d460d4d43975633b46a0cc7d11a133b667a8cec98cf0a6c63388ea9a7f0b1454685ff1a7b28dc35b862b023e293269dc6b70ce6129a5acc111022a2d6268bc13d02622ce468b4af995f21a224d7c30b0a860cdc2c584e907be116c4d7874d0e9626fc3e58d3989de34de30d86809a6b0a6c4758a1b07d2237c22d841711c134ce1e784910c7e16fc1948ba69a63109c3294d2f8b8616f44ff49f593ea1a12633c59318cd34b61d4853714e934ae05780d286770cec1f44d29992e0d0a693c58b0a862bea692c03d075a330c5cb85f693d72e744f5851696270f2422d8b129a471f2c686c74b1619330e29b8329068123b646f83c911c2116c4768b450cb218fc34287c50f961f3c3a9874b0ee22d3c1f049f38d0227cc2594c67912a213c14a8cc28eaf1d5c1f94b6b8a5a18f42df8aea940314b45b549b39366192a4f0c9d30c9e15844d7471d9542238c4e98d0c8963060c458817f0652190c25683f1049a234412988e9042a0a6c11b88eb053e0b144768b45164a27841fc443983ee134c25887750ef21d4c21c44b1995a13c444a816518ce2eaa21cc5f90c861fc446988d90e3a1f2c60c86890d0612bc21c84b10c3a0fd4500810d05d1348614d88eb195a13c468fc89502ca34761448baa96b32d6411c4d1b93762c3268ccce907f1345e57982ec88131024202811f011a032268acb9d0c3614424f1c23704760a7c05789e30d452f765dc8bdd0a05344e36a86d30099344620185249a1f08345824cf98cc233e2686c30b11b9342e1e483f29a030cf428889c90e5133fe1e983ee99f3198c4ff4cf5813e213a679c61f0a211cee271863285371cec468829b19db20a466ec24d10e52db630f84f49653159c5b64b118c2218240ed8b2885370a6c4738b1111ae2f7e2b38a2a96230a6c4738b11124a2392588cb1113a62372588c29b11ce2c4455088e297bb00941904b11861614c426984e916220cdc14d88e70c9e194420f887311be190c19483c9032e0fcc2418b450cd21ac42dc85fb0a221a3c4e484510e8e33f20cbc53109a6065a14dc29b10e52f363c085f69797120c3584b8d875215442fb4b858b1e17c2554c66d08ca1a4a14dc73b11a233e414d8a9f8a56193a14dcaa91052274c46e8651083e237c1e48b1111c210c446b83a90c9e0a6c2c0873b11a207dc5c285f717961a5c3488a9f08a21b1c3b585bf137623942ab89ae970b2c4447087a50ee22f2c54fc6970d221144363848b09650a6e327873b11a207dc58888e1153e225455488290ca2274c218841f11ba235c46f83a9109e17e414d8bdd0f3a33fc2288cf495531cec5e64a9f8e7623440fb8b1111c22e3446b83a9170a17e43ce8a251552238c2ab88e51a022c44470873b11a207dc1d4865113a6107c46e88df07920ca454f884f15d233fc07f868e971b1cec468824d15ae20a25c2c73b11a207dc58888e1075217e43cd879d0ea6289455488e30aae337c2cf866d1a0223941d485e50ca2274c20f88dd11be0f243218329153e0fcc47684830d621ad416985de955305ac567891391ba09344e988288e772c4447087f30c9e14ac5ef8b8d10520a345c288e71552244c67688950b021cec4718cdd11ca157c43988d703e205ac01f83a9048e22c42fc87a70dfa066c0bf809d042a27f266ec64f051a2aa439d8b850a1615a45f4c4270ca11cee67684f90e751e063c08510955321cc1468be9171a20a45548d08990f26ec5224aa991c6193c5888bdf171a337446b855f11ca134c46e828d11be14ac5548bab042a11440108a450e9a26fc64385810d2233cc3f480ac9a13091c4584cdd866e33725c2c28d17be2c445c6864f0ace2e1466ec4330ca12e1646d8ced0b36169466e8b85121d2e361468b8c99e30b1c2ef4b8d971a238c5f4ccff109d2e3643986510862235c21488dd17be193c58888e11a1223942ad88e70752342c3a6874b137e1db46788be90b02163c44a8b8d052211444fc8b45096533c60b5889514a633c2685c6510852237421888d706162f7c50d88de9a13194421488dd0862235c18584e910e62f7c46f83c90c9e14ac321832909a634241f981978eaa1d64512872f0eba13cc19f81970a29342632884310c9e142c2b48bdf11be235c1948643085223741e4852b1622120c5a286690d6216e42fd85110d1e1e0c22889bb135d341e28887890f0a1d6c3ec83f31a07187465b4c8789e22f640b28a4b11292f7e5ef8abf10512f7e3288a050836235c5ef858111ba321c471830b019e193c2958b1111c221cc123803f11620a345d586970d2233cc0108451015a2b0c3f4874d0ab61cbc6834c87819e321c3274bdf8ca2106c46b8a0511ba033c3278d0317be238c643c873048e22c41468c8709f618a43484d038ca2106c46b8a0511ba193c68188e317bf0c2c327852b1622238446d8873048e00fc458828d1756059427b8cd50efa11443988bdf1a0f0d0c1d488e69a07337c27c88730cda0f5c1238633042a22c2679c8db0d2e1a44233847719e533fe67f86930d2e19b466f4cff91b6119c23b8cdf121e33de3358690990f)) (q (ReplayFast.packedGroup 6 0x1afe01c86be8023258400980110f41368e15d826702ae06b2695c2151a5608ea679c753139233cc1fb4da186160f926cfc2b9043a08da203c45109650d1e2068347080d332e2458487199507b62c781ed0be136762cf86909b3711445614d998f0a1f645d84093857219bc04949fd9aea27f25eec4dd0a422ea41b1857717b90cce01a833296b72ce45ad806e812709f410e8a9d012608e2472c29f11c9365e14984770d2d365629b85bf197d364e1858ac89a1334243eb4b958a622e526c8c1a30ae90eae1ec80c5081904ae1d5812b09712bd629884d315e908be26985310c820aa42458a6506521f743ed875b0eba0fe4117851498ff0ca4185853109a631fc28a4d8f8476047411b4c7f98fe1e0a1e2c60b0c1e0dfc04283c49b1b1fc43414d6590c6029c6b24d8b81561eaa6c4c675059a1aca36ec20f09a619140c281a102d2145436e87829b0f0bd417682c7151534a618583a91a522b0a6c2c6690d6a1ac40f385df06c60db42bb868f0d220a6423c4d6986c635a26c1c3dd0c65360608f8bd0979716e45e54d7f806235f6019823c9af71a1c3e5874b0ef2328a3c0c7810bdd35e635986b10242129a501c45b1aee2b52173c3a908b62be434482e70f9e1dc45014d778ef61a226bac031006608ea403c093100d34362c58cb90bd931c663883f6822f164c54040938126045a671c52d0b7e338a155c63d0556171c34f4be38cb2162c5f145e78792343422d848b0cb21f2c3b687d90d0212cc2f38cb69ae709ac54b8c18990f18fc6434d71814e2142643c48b190d35be1568bba9adb2f041154d6b946629126b4c36d08f1359e2c58cc4997b32f442e45f58b7217d26b2c7a30136218a6b1c66f042e0a0c1314d618432326a6afcc13104135762288bed1099321e1e48c8701a2357458642e385c627d26a4cd491755321e22d84b5190e1daa289c3c90c86122c28985bf02fe278a543c58b0bda1df43bc86cd0f962c1a289c5bf0c7e144c6818785015e1f6411c829f150d35766728a7c9ab71dec2f64d5987de027417f4d5791fa355614588609aa71ec404d88509aa3165c5814d4f85720bb26a6c3c910bd27ce16385d90d6517b62c585eb89a614b427845e98cb2122c2f68cb70bd617a44f945ed8fae1f744eb87710d0217b42594d078b1619646834d4b8c7a28026a4c26b1625351e04d885c9a8b32ac2c988929a0f1a0431e8d069a870e7c1ce86b09a6b0a2c4334d2191f2347e05488509a13275c51e4cab9182230c46688bf0cb2116c65586809a0f16fc3e289c90a25340e24585bf0a261e243c2875b0fb2340c1fa4cfd8516218a118c20f055a08c2289c4d30a5a144a00ec35d07320e6c00e834a99eb0a0c14688e9054e241208bc117019533c629183470a5133be10f818d0475011e02380de8037006c06f491f8a3e0cd2192c6590c7a16fc5408cc50f8a0b8448f401d803a0c92563c21f060124361108ac690b7216c4864cdd8cb218fc2c58543087216f42e186831a4e1f141d283ad0fa62d4c3504cbf865218fc2458d070c36187c5d34ca992b2167c2d588f0992f25642d2859b11e131f6003800f0cda2e242328467015931b6035806d05b5306e0ba8a22967f0ea42594a4789aa31b203bc6691836291c54682c700ed26c64d884f08bbb177416386b294ab155452a469588ee169434a4a8b827a04c40374077967e306c545407580ea01dc2fc4c67858a0bbc1768b591511316621f844319e21ac260dc5d50d6204843594bf598e20fca14dc29b10e52f8e29688ea968b050417a4a0b8b162a023b1c763092d12665fc849893e3116c25a49eb83c606424d7c6a1141612d2489c645016a0ca4597443997ea1a7a14dc29b08723422475cb9d0b7e2fd2473c55f1455235e2b28a2a853720a414d8ad711ad0a6e14d887291cb1f4c5ce48df89de2f8c19e47f38f06141e4dd83e0853720a414d8abf11bd12c632c868113e229d214dc33708721fcc1f8833309622394283829b0ca123862ad86528537238c14d88eb085e10a447088dd079226bc49288e68a0f155c26e88ed0a4a32a4214800702aa141a476c5570ca5234e2df89ea8e3b0c2c58d44b18ca210bc470842911ba0f2414d88eb0a7e0cdc21c88b10c8e060c194845b0962238c38e8b0c8fe3275c3aa47578eae12ca3f5c48d090a27fa38ec3c911c20ca421c88b10c8e1fc446988d90e8e1d343a989c90e5e0fdc59380b71542239c1d487eb067912c627484d319fa14543ae874c8873193c32884390ace2a842ad887311ae238c47288ed11a212c441489d3083e10bc38e88dd11be0f241948643032e2cbc1f980af18b22d12258c64f0872156c4728aa111c6159c46b88730ca214ac01f84b111c22bfc21188df11ba0ca4185833f192e34d2258c8ed11a210e455088e30c9e156c47284d30ace235c439852b0ca20a6c47584b111be104c46e830b08b62b0c3a689bf195a347c27944b1895a033c26988d7042a0fc41948643096210cc28a8783144a32b46a148ed90e623b448944b182fe12c44f0c0af047523b614d88eb183210e455088e30c9e156c47284d30ace235c43986510a560c2c66e8829083e10bc46f88e107920ca4321845b13c2065c65988ed0e8e0fcc32b89c915fb120c65f44398c9e14ac328829b11d6239c4398c6715fa235c21584270aca157c20d88e111ba) (ReplayFast.packedGroup 6 0xea45354ba58856105c1994b5f959e150c3bc879f075217ba5a0c87510e209144464b3191162d7c4cf4b15813e2102581c7b70be124a649485ea95ef116c62c4285844605cc142822a959b093441b4a7f849a20c20b6c54502da0c4c2bf4a73849e232a4d6c1d3039e066a4c6c3c91359200633b86750bc1076e0ed85e08eef26444cf858b13491d0632c8a648e6b179433c8543110d1b863708735131a14e44c747358a6615144cb46e1910e222c29688888cf319e42a28551126d19e64c7854b127515fe2c584f68703107c218833284bb19a4113c69107121a4a105c03d1629014602886e080ab116c02a861301e7192c064cc590f69015622d8b4f0d02185c69140518fde22f404d805502ca089c053809f193621c468b81571836056c0aa820b15ee032407985270702230c2bf86770cf230cc5e7825d04be04040288a3484bb0974177457f9186099c07583df0c660f7457f8d448a4f0afc400438195ee231400288c90a8a224c2c781f107be233c1a288b90a4e0a7c1c08267153603ac39a86330afe0f7239ac6590d2623322bfc8cf11d6231c1988a7f0a52232c2dc877708710e0625688c51126163c1ef83808a4f001446484ad118a224c2c783df04c20e0632b866f119a349422d87410d0103ce54580f30576097a105c09b044e326c60d88c510e20014464854500aa029c68b88930b1e07c40aa815b013e05943f788bd1162082c0988141151603ec06488c30a4e0e0446788cd0cca1a4c63e83450c5212a445c857f05da2a2439a88c7159a24a62df8bc68e6b29cc67885291182194419383c9091618fc46583f31662192a2bfc29f03ce23ac4638a730a52230419383c9091618fc5d28a6484170014464809b00aa05941138871014e345c4498c9b1836231445885450b1e056c0ab82f505de0764104805f010e01fc5a586990a4e230c36c88cd19b6082c138873508a230cc343857f0f961de45664735983a24a236cc4711851149e04f88b10b1e326c1c088cd0a4e35121c0c2710701149e328869907be1b1c63e8ceb1aba0f7466a841b11710e062a2858f0cbe116c65d861f1605089e04d822700a906ee39a81ba868b0c2c36c40559ac208aa002c7ef117a0154091813102822a2c09e8a8d118634a414f8a3514b2078c0f388b1119e19941c088cd0a4e232c1a288c7013618f405488bf08b626bc24588c1187609c400288930f721e5c5a04c3b940a2a8432788bf118a159c623438198760e02694c055117a1fbc0988a8d05d9149e02a8139070d0f1633a89f286ff183c1bf860a868b156c293860f078a0d14326405580aa080c17a4b4f88b626ca02ac055040a0bd23fec483053e2c920d5c1ab0ff92c462a38d9287031a5c69985a5179e19b45a740e788b60fa202acc3b0fde22f41c088b1146a039c175810104be07fc00f805506c606b40ab8a9887030e0417a43879a52209a1c0c8bd0fde34c44678665112630ec0f58a8d10e20bbc08c81010096007c02a8387071a0e046cb88cd04e21c144628b111a891c162cb816b0e092c462b08b110a0535164658253013e209a073ca3501ce2a341754d338b361a5a698cd871a5e04c45464c47996622e23cbc219188d075635081d50d39017602e87969a5f0bd4177820514b132ae2cb830b1af531664dd89d7160d30ce231846f179d14162848505070630ca61dcc59112603ec22880a70152027c04d88270f7230ec6558d29119532ae4668219117e1fbc45e8c1b04560bd417788c502ca21c454682bd0b2e0b244588cdb119e09c46978cd511722ca46554d2f95fe306c46088c507923542694c25310e130ee233847718751ff633b87fc9a2f026c0b987b898b303ec6574005800e001464d4c3b979e19ac5a74bfb88ce1a4a5a7cb890d221a542338a7d8b362f3a514c59b0d211d0646287cb0f9a1de43af8acf159a17c445c85b917f51b8605488be8177099437080ba8cf7302c1b583690cf51ba62b38d308b53149c290862709ca28dc2ee8190825f1ba4097459d8b521674608471b95d2119434741f983f2345a072c3cb01c91b660b58a288dab190c63f45b78ce631622d8c2730e350be617c8c3a86e7116c32c86850f8a1f4c65b8753079218fc24583f30f961d2c1f087cf0ee22d3c53281d514fa04341cb8029096a12cc03c86d90e4a0cb41b986d50e8216fc1d9420b8b620d8c2db4207840e01841054d259a8a2332184c2fb0611278e31f89e29a07190c6814d178aa23492072c61d01c928a62a88a2899e7150c6944a038a62280a62cc36d18b133461478d1699970e5c69747eb872a1faa664c029199127be31e89ee96a70e545a94ba78c7e2e9a5bec39516f931ae3218cf298770e546654c238cc634ca610c53719a1304e42c8c6a945b35d45164b5985aa2d62520c29514811fa600287e895ab14c456a401d803a0d4a118c64104611d2626e87488213198c0844ab389ba2aca587c26f161d21e6016887896f7247c5bd4a558b462952534c0a914d1248604f8c12923f1684611490f8b3e30822bfc6710afd23c644f892091d3236c48743cd92b223c219ac033123d00d601a833480230a6c474400992c20024008432b87960f34361832a8e4f05740c9432b8e4e1cfc1958c3a94bb0a3452e4da9887e12aa570c3c909a614c41858ae08a0f141c3954da78b421a426d2c77b0d0d)))) (q (q (q (ReplayFast.packedGroup 6 0x20324a7c01d1671252e00e89dc9293007459b42cf803a0b3a4a2c01d14b1113e00e844e925f007451648f7803a2a3246dc01d13b522f600e8a3480df0074037489f80460fba43fc46508e60f3241ac9bf09dd200e26e8bf317510ade15b8b0c8f2b155c44347678abe21ea371c66b0cda0f32364c5670ca91aee688823a8a1f1854287459d8a8a13c2287c58f0a8a2f62286c47508ca11cc42d44b1843a08ea240c27d0d2111fe2c58541169d0fe61d4853708b612c2031c1f300c50e7e19483f2803b007443f439d814e216a1ccc5930d050d9e6d1826286cb060c500435d8d921f621a9c7d913ca2d4200ec36506ce0d74614801d04a625620b0c451148901b604d885a80d716fc29c81f100c7164c662401d80d6252c57f894907f220d412688f7048e22f4577894507920e7c497803f003a15442408161129e0c2c1a98945042a00742f2806d00c60e641ce84cb08fe11440f5820907c234743b3875102ca023437e8b050335120657782150c9e00742f2806d00c615a4576820906a611fe1cc839d09960bd4146828b08fd0d4e1b2836706ba0d4a1fcc06b157a252a1cfc06b19f6252a035c06b117a091c4e0439b8616162c1f082b794f21a02035c01d07360e7432882b7129233641d5841b083e25144978835049a23dc035894f068a227c3b38d1c80d70d941b3835d10b60a2c5d58c1b00d50ade327852b0ca200741ce839f056e25842ce86bb1a8623dc46d86570cd209344ae8b0f106a274c2188945125e0b9c6a48cb30b26253c0bc889e856f194410a864f003a0fe449784270aca157c15b894487f30fc43288803066e12b41b2836706ba30ec21942b7929e144c4a841618aae120200ec6e314be23dc15b894b003a20d42178160803b2554371839f0732007452f88f70c12159c497855b12a20adc4a58aff12920ca443f8a1d129e1834101889f02d6134c295803f15de2f9c4a242b792aa1b8c1cf8399003a297c47b860910fe28744a7860d0406227c0b5855b12a2134c2b3892f03d614ac1cd839d0f2a20d401f82b7129233644a2830b09e61dd43bf877d0fa61bf4398819b067e05fc0c1850f0a1a22f42ce82151b3e258411b88db053e199434f42b78f2a20d44aa8a5f11ee0e6400e839f0dc61834101889f0c12159c497855b12a221fc2958a1d129e091c45e859d12c20adc521895c856f122c12388bd0652190c01f816b09a632b463e87750efe1df465d8cbf0ea61f4c37e873104e226b41fc8a65041602cc15b4a4387e21e544aa86e3073e0e6400e8a5f11ee18242b384ad0ca210cc14683ed0d2d1e563718955073e0e6400e86090ab625443ca895d1486258431e8567125e21fc50e894f13a619444a2841f18651e564aa86e3073e0e6400e8a5f11ee182443f8a1d129e1834101889f0ab625442698567125e14ac656877513921e5445e8645030614541948abf12911e5650e894f0dc625541cf8399003a297c47b86090ab62544269860d0406227c43f852b0f2a31f465d4c339292307618583c909160ca40cb83f2968b02bc1fc4a5f86ce0d941ae887f049a30a250ec01d12aa0e641cf86e30ac218223ffc09f05390e3e1418690856f1ffc1c782b68ecf05cc0bb876694270a346678baa938320d4401c36506ce0d7460e479586ca0d9c1ae826b04e2216c474813905720bba00ec01d0dc7256443f836506ce0d74619459d873a0e7c62343538282216a117c63714bd05860a3879480d700843b3401d92aa0074550894e803b21fc0b0858112aa0d94036806b06ce0d74274801d0b6a193c302855b0ace25444978a43045e085432883530b3a0a3434682d913d208dc0c9800f02be18cc1fe83eb07b91676328821509d20e6c036806b073a2eac010817d02aa08dc11d82d901b20bd441a8bd1024600fc66c8d2b128a1b8c5128ad486a719bc14186931536099a117c8bd045e090447b422f917a0d94035828d05ea0bb41238835013204e40778a43142631b200ec87f12aa0d9448f859d193600744928950803b16042998cf10cb213a45a288f7045e24bc2b38a2b161620d44a5812906a6251400e8c9108b6106c45e8949091628721a9c39b00c60e64213834b06a60c64022422f99e22d1447b850b0cb213a41cd839d1a2e251466c89491a4a252c401822f1179200e40183671756085466d89c102ee05cc04e83030c653496035806307320e7455e8423098a1e54235814a9a2f14cc1cc839d15aa0c2c68b877d0ef2252c39887cb157a1a0441a8451007e131419f8417065225225a2ccf106ca0d9c1cc835d073e080c657860f0ace24bc692894b168a216a692c65900d6018c2568d17128a274c054814c9a2f116c51cca3915a933c668b8cf112a1345e4b08d430c4e0e6c1cf855b0a4133c64b08d430cea0e741cf86b700da01ac2858cdb117a0b5c657865101ba091c41a4cdb975605dc0b987e90ecd326e1b2836706ba0a5442d4c7d86ca0d9c1ce835d073e197c32c88e90d762582623c2c50d6d12061cd839f0901290e3348d4283632894521416186ca01b41b381b1123e06bc0d6816102ae070e141822a83630d9c1ae81b1038616d41b3806d035a0d941b3835d18360a0442d41c38386070454b81b0987702a442d41b180da0d9c0d881af02c2055c0e1822a9867094c614c835183b027c42d4bc788ee119c0094a6b8a86) (ReplayFast.packedGroup 6 0x339e5a28e1f104524360468ce71219387e5a28ba1168a09044138e27108620846ddc215045620ec490809b1c3e306c0aa8173108220f44fe8825056a36ec2c78545106224a45cf883e9c4f2d14712c24f1045388e48680ac9c430a6470fc695122e11dc70ec5a50d2d309e14f82a9054e209c14d821513d208dc141822b011a055401087c28e8b2e845d5431f8d8a2df43a2831e94ab11dc2338b748e93309c3a48a549c370c441f44e1988ee119c6a446958d2a1a4c34884671c2f166c6a44a478b1a291a1bdc663090e1a821bbc37706f534562df89c90fa6345270aca29130937e66fc885e99ff23244608d9511710c8e1918cfe9c1f11447074b6d8f961de43a58b6d07c1384e04f884a95d714bc5754125891e0492351c397072a1a8a535c58f03e629ac5b74e1194a6314a5fac53f06522fd2707c48b167d320e1308c8304cd372e1c285b2912b22b4137889487af0f5c0078dca8a0f150c1858507067933e66658cf90d3d38363a383e087af19bc10b82831b9608ac0ad81570c66098413383d71907046407749af84c208ac04c80a302ae1ee2172c1730f550b8e32c82e505be0b8a172c659164a26bc3eb82e519052da60c18b689c170264051878e9c1305d40bd87c09c0f027c4264c7988ca31e2702c18315e9380e42682411091372e10b8dca968b027c428809f1092027c5a2824110992ef60ba8bbc8cff19fc1f04b419682380653988b304922412539c24114e537fe32c859119950dee1bd84f6994f14942908155194d04be03c812e9bfb13f434849e7842e279a6fdc693044e1a44233859b133520d63a6861b106937d6453830b113530e60bd81750f1d2ef60bd87b891630aa415388b0960b02bc61c44b18e5e1eea019c53b065200ca033c0f704cd00ce582864a806300c4019806500ce35fc25882d8960b2c143d94b459bea2ef43284b058ea62d145824d1995ea0ca468c4df990ca219c6ca8856821b04341fa4df7818233bc6e14df59bde36fa6f9c4d30a6632b26f8c24f110137be6e2809f1bdb093c4244ad1890e114a563c631158e2b426f5c7c70d0937a604c80a30fa92c163e98b049bcf14bc3e34de58ee21ef267accf51349377604f88649baf026405187e4960b1d4c4e483f30c3a187c3508b050a29373629d835c977b2b645de8dbf813e2142682c4d3061634142794bbd977a2f6e04f8860977b29dc6df8ddd0852378c5ed8de5013e3704324821504d62c3c115801101b237845de4bdb8862192404f8dcd002237945ed87dd0eb6375c6e44de5813e107c42f4de3813e21726f0c1551559377e04f885e9bbb027c6edc24f10d1373610a82830456036455681551b99065e1858196977b08742588bbd04710a1e33782869bb321a4214885c8e4f08dc0eec1dd0e4d002623b80089baf2194692c32910ad00be0178d249bab15243254dd38132028c3d84dd182ee1f526e7c09901461eaa6e6c2151aea372e33780990146302a6e4c48b1a152e661c98b988e930e0c3a44125824a12d23a4ca550b460c8401287489b8f03645564dc5813e21a26e1c09901461f026e0c37310d536fe04f809901460364556818d0f5536f61b9893e97bb220c1b988808b9307542e4869c8597155c5ee423f831e0b2c11f473b8cd61cea697c4e51a5d36ee60d8a531b7320f41a2882497e7003c5f94db790da18fc42f4db591f609344414db38f4218fc3d74bf797ee269a6d1cda30d6936c62398d489b5f0a4450c4d49873a004c6a44dad8ce219cc0094dab894a1ada526c0bf14992d263388b489b4712940374d87840a18426bec143026a01ba6b0c9c105e535764d486411199128633984a10d61354663e88689a9301b43e14d45873a01b400987a2850f0a1c3484af390922bcc4374d43914a168462d4d3f90e2191c4414d318cd21aca697c18d0a4934a641c8643107d3496021806e998333043414d1783ee2e3258ccb190c7a19044634b17962e190431f88c09a23211c320882699f70c2c578451f954e147c5684cf1908e18fc41c499d933a18f431f897699b7211c31e883e99a3176c2718528993719a45ad4c7d88ce11dc1e644df8ce2137a63cc47318b531b6636898f0a8e24ea636c54d0a8224da563c221158d30a63388c2898cf0e7403680130f5d316e036839d00261f522a9c5530a9224da18fc3b309650c6e18f831b18770dbc619c06d00260bfa614c5db146d3096349822708ca0f32531c21d14c52fce0c689fc97d7004c3c34be79206166c6124bc788b60ada5adcc67146d2ce616286b5080208e411e821f19ae064a52ec2c5186e0bb40418a5d0c5635d411b81d713b929761628a370d6a319c2008d7c93b7276c4b049fb95d227ea4c1c983126a105c52e4a8d88a22a32579c4670b42266a4cecaf313392cde0578b0582fe0a7c11e4af38c8625fa547c15503212a362c08a489307106c2158982951719144384a7991f6190c4804a5f90be190c4324a5d9272190c4994a5994b221ec298888894b3152c29989389487222432188829307260c51ac64312e5007600e8bc6945b007452e4a1d803a361a500c01d1a5d277600e8b5a93b7007466849c1803a34fa4d6c01d151501de00e807692c300745f5495d803a31e24acc01d151d255600e8c5a8de3007437845c5803a1712495c01d1255254600e8af280270074009480d803a)) (q (ReplayFast.packedGroup 6 0x164c4378cb510912b7e6e28842948f0b74523408b8116292c4f34a479c02291c12288709497027c7014a479c0222324f3c82f104d278e0f98b8484b727242698b951a1e096a4d7c3a10699148e2948523064e14ac59947f18fe20fda3c2c0c119de382a2bfc30b0b1632e42bf435386a62e7219dc0a301320c0a045c08b067637ba3a8c09f10c5045e139811686770cec045467f82ea05ec00a451b87920e7a1f3c09f10cd022e0458b6c817719fc56a408b842a02ec00e83df05ba208c1f388450ca22bfc215883910620f243c2883f124a27dc5f98841107a07dc4d7808b13c608ea045c823108a1944215883115fe20e41e48925108227dc41e89af02ca0c2c10a8bf30c9e14ac34c8031106620b43ef83df02fe063c28d88b1105219944f389e905b2044c109845108da11841f089170e8e1d443a686330fa61bf44df83dd0d42066c27b84f30116124401c8a4693cf0f7c4f1c9210042023405649af8616085452588250b1e05ac56f48b193ce0494048802106051e1600e8651085620c457f8839104608543c2884116e22a84057883d047605fc63f4785803a2bfc41c8651085620c4194850b0792193c2958823042a20cc41687df0bca07dc2df8d150ad21e6c3c2823b13c602bc24a82a9165e06043ac875d11611e162df83290a1605fc40f8517015e1e144f487d903c62ec40c988290506306a1f3c833105a1f7c05d801d07be19640f089af107e30244188925108207dc2a88b55082e23b441e858b0616349c6b38a81075a0e942e187c50fa21f2c3e9871f0e960ba408383e719f12d564208831106620b43ef869910720ccc66e82cb107926be0f0867d042a1a6416e8031017600744d7823b015e2dc442081f70a7216fc5aa8cc50b262094069882096e32c2c57f8aa1106220e441e8329032e2cba5aac1e103ee2f8c29c883d064a01ec2c98824935f196433e82150d3205fc4d787750f8a1a0c4108e1f01a620942c98df3108229b6550883c935f27243e98b9d10822c2c57f8aa1106220e457a883c91630ca42df8537184617dc2f8851106ea0eb426c89fe855316fc29b881e83870db433b8b5481770aa414f80bb038622c441388cd042e0a0c33789ae838702ec153829f003a08540e18a6d157a08a46768099042a00845ec824f111e2dc43c74bd9934a370c5b8c66f02ae09823e4c0a30f9129b64148845050619bc6b1802104c2023c0ab87c28387085405d82a7003a070c55e822b054e33d412788730506223a40fc329165e33a428b47ff82d6163c49441c39052049442240bb8176070c0e7c2a91c0d070e05d81c314ee0a7c153824f039e00423a2ca3d0b2e1dec54247198502212225cc4d30a662f620e1c0bb0cfa070c0d982dd0ffe0a0425c86e79bb6212225cc0bb06772af400e40bb854e0f7c41480bb06750106020819a86770a9c41482a9104e0a7c171ca97042e27a411b808d0042387c05641c383860a9c634827f84fe0a0442542ab905209fc41241c385520a9c14f82dd03860aac1718e0110e10b8e10a822b01320b8c127830990de05dc0b9878e85c722ac0b98dc285570a7c15382a916da070e14d8217045600840e18099039e1ee40b98892839f026410b809f0456008411b81550f55070e0108827104a27a40b9808d0f85007600e88850d320b7400e8b45049a20ea095c17514d900a65d589e9046e008404681550fa900760958029003a05940e1824310e22eac38c888e838700a400e816505ba1a645a28845174208ac10c8d5e825700a400e816505ba1a645a2824d048221143a28826824b085c0e140e5849a093c42140bb8502208200ec69905ba2d1400e80290175034e14a822b013600840b9867a81772114126888e80531a6416e8b71168a00a40f08373107238bc411845b0cb2078434287cf0ee220c4092812b0f8a1f4c41987df07be09046598827107a02ec14d8821196a2094053892101a605d4155881f107d034e36b86e708b61a143e5874b0f8a1c3458083090346039205dc8210502306c490407b84fe05e4115402988b6196434c82dd16e2090c1268129190e0b8c1ca848f1c6e38e434287c50fa21f2c3e787d30e3e1b3c3a587710d3e0ba45bb84b9039e01ec719833b01a600a405d4e3984e638ac60c4e37848609344388215190e04a422d8659053e0b7c11c8685015e1f443e587cf0d9e1d2c3b884b91c660cec0694e33910621ec717c41b0ca1387e1408bab02aa24820f0c82104e6078460c4b7196e2339e1288c31849a2232142c28511552dc65a28b6d9c4a210a4ecc09b18610a16142886887170c2c5b68680850b0a145b841e1904a0a1449041cb83960e2c1be81e113b1007600e8ce7103b0934442401d99ce007438cc299049a212200ecce7168a387c121824d10e22eac0108e291c5e0a6c38c88491bf6222c04d866d0cd61e3c00e8e1d00251c6613682a7048609344388bab025207cc17487190fa62eec40e8e329c6b026c4fe4e33849a21246da888901362e7c61c8e3190f629ac4434e2f8cde37ec10b822b03e6008410b884901361e3c61c815502b6221c11d89fd13ce29ac2c783fd10f6194c5cf852b12522222714c86f1092294c7144dfb911637ec4244e2d8136029c00a4e2b909221bc1428e2981363002713c21704c113d617e82f709ea246a70fcce71c3e09444464e1f849a) (ReplayFast.packedGroup 6 0x29f60678a670d6a127c53e824d10e132d60c68bee940f112c5034c81814e320264cc915101227fa645c0a718151c6614f8c79191606cc1268243046b085c11a8c990e32098c1308237011e0574669836b00422eaa64cc675112100a601488c29917093471546ed8cba115c3764c4b9896029c4254c7f8b461a4233bc66d00d915ee33b857a912b2254168c27305a131e6128801c98d304ac4904c3b8a8e192a613c66b1a8900c6018869697ef034c5dccde3106d034e069801c9703085455c4b7182aa2f4a5b6c2151c692c6612088c2921b003c486489f913e0fbc18a8c3a962f00540b988a88c5b18b427284b683c708545e9806903c629f65e889e8933b07cc445401d803a26722bdc57b04cd00b660d8e2c803b00b419d8063003a222c31e892511110cee19d888094f70a5c5c04a73848e2132525c0ab013a1f024cec02d1119265e4b680a910d1147e28f896e92ef091c461493989b21442470c7851112154449c47858a6e14e443d469b8152212a30cc2471125090e16e824317d5147e054886a896f227c6ac42e58152027405582e487af12dc6708340879f02746c5433b81522122173c7ab031a2192016c24d00590b8e054886085c310dc1e783f285bf08ac10c8a6883c309344404025804a0bfa097c5a514f900c62d28916805b00b405280311bc600b208bc297143d0416052896e805b00c4538402b805a00ac28a40d38c6a0072018c699003a18f43208031022e210a018c01d0c8218fc31e80630d320b74082803101a624940978cda81a70854420897901a6265a082cd1111962c6458b88c9083e2382031c10504a2018a0e7c9bb144a364a082c1cf020a00743208870839f078408281cf003a18f431f82df1106212414c809b1c522eac61c816511122e7c718888485bf2bfc44142ab873a004c60542a78b162dc20e7c01d0c6a073c0f0c1051119073e2f2801d0c7e184c08281cf1106223c5cf8e3913ee11120e7c105003a18f44444105849a018e00e86350c8218f434c8063020a045e5fb89991bee232a082c1051495018e411801d00c61a64678863510862bfc320882705ba208414c8bab02ca36ea031c01d0c6a190431f869900c6045c4468871025e1e14441412f957e267208bc063003a18d4320863d0d32045c30a86130bca04bc4668b1914e62c5c4fb8b9f118a19e445c858b19f62db2097c12f020b0b7410a80310209045e7038117025f2fdc6fb8998822f0b740188217020b027c6db886501a7030420f8cef0ca60cec28f406380c6007431a86410c26186434c82dd108a209c3ef8843055600c410a81e11042073c14d80d3104a045c2d887c50e1a096453d8105033e208c2c98551193e0b9c09741cf85022eac0b289210afe306c41e4063803a18d43208699053e0a9c0088063039e03bc58b87ef013e0f5a0e7cc271085018e00e8635054e004414f863f00c6208c0e7821d1572220a031c01d0c6a0a9c008829f0c8218fc34c80630a561544155821705be2ae45398a2b11710b7e4bd8a2b12650aae66d8cf110862e7c4184063803a18d4153801105be1a6c170829f0c820f7c15581cf0c6a18fc31e8699043a2ae411c823712fa25ec4bb80bd031a33140318d671b661604451897502ee2ee2155c011108a209c03182ab05c51bb61e586ec86570f24195408b83e2022a611c5311a0914ce3228532863f312418f432b8c2e0caa351c6a319f1148e31c8522817714c405d49298a5a24a25fac64317e925566bf8954825f0e44097481f8c86207a60cc63d1a2930263218dcc96d3190c68c451f883e147a014c215005114ce2998b68980318fc6e44bff8c8e38125f9c21f17e52bce1c48af286cb18f41b24beb992a21c228dc6430a352e660168b9895eb190c57a4be38cd21a4a028c28b00a12f662348c78847f087411f44818cde12023cbc2150f2d202e421854f104503be04f821d0cde0a0c6b18261013235fc09280a302ae0da440580ee97ab02bc59742e585ca212a5d3c8ed10ad2e967168866850f169c1434b9d9bba20fa58ec3c9158a1d1c12dc3290ea62c7412d4b718616150c5644b6d8b1630643414b558ea220f2582c66f16092cce2d588f0961701b41ce8bea961319ac336885a960b04941418dfc9483251c1e48393072e0e545d349d9848e231205dc30b07920ca419f872b1376289405d48ed81363262469c9d910d50bde17b82fd09dd1ffe22b83cb16011e56424873590de0a5404d830904560864600432587ce210203dc21700f5022e29c87fe80c709cc031401d8116094400e8c3085532f5436a401d803a0b74045824d048621c4328842b15fe08546da887b064a0aa44454325879224945508889110e0ca436a8ac502fe1d1c582823a8553022c126801d05ba090c43883250ca210ac43d8aff1b6a193c06782a90f2a2b143a689bf0e6a05945b78e288e6b2ffc5d542a98bca21ec2958215111215a419482a917a60a7c0bf81e311a6064c3328175024a0a6a192c08b064a0072154c21513d208dc057817f055115fe2a1857e8dc322a45208866864b093434c83df111e196471c8325124a302422282cb174a23b2222c87b1116221c222873519150c9616e824d048621c410a80cf11120c945858aa115fe21ec4438db50daa05fc71a8848864b222471c888b16660c943708537161221ea599c88b088a))) (q (q (ReplayFast.packedGroup 6 0x368a341c59311310e6613883988a4f085c293457b94662dba1b3c45b07150af634188c70f5a2e72092c217024a0af454d857b06cd2196328864f086215a241fc1ff05d9204e512850e8f5b091c4444727842a19bc39382608d071a0c4cc8ddd107e094c44440bd842a003c05e8bbe8d071a0c480865110fe193c10a822b102621943d6809b02b2306c0aa894f13fa04f420d86f10ad12406341828b10c91a0e34189008f171de43c5487f842a08ac06c8ac48d072194054809f12d2034441f425984b22744341478b8b16150c2774741944a275c558470b86c21ed236ec09f18291afe15489048d4f112c5724505858a2e02136c70b1be5040e5c3826d0cd621fa06dc2f505da050c45e40658d4e02940328aa112cd019644080db12e224944b480650ca22af420f896512c614144b7874102061f5a282c28d01ba0bd2081ca2501ba2fd2032c2031142220406d897117be24c42a584d300ca09ac146896f0cb232ea032c20503fe284409a810300ca080c45081eb1102036c4b88bdf12621bc417788bf117a047446e8505008f006c02345058cca060c269863d02d6152c4028911128610bc20f896512c61c24245832917fe08c428286dd0f161e2405b85c70dfa1cc40cd820b0d7d036e5ef89310ca22af4327841f0ab6258c4b480db117e2ffc3c18a2517ca32bc5fa88a1040a07fc2ff8df3142225bc1648d3097cb04d40a18a11058e2f925fac2f5195e0a344508df312dd036e32882c513d235fc06d8d6097cb27cc2ec8d3a8b53156c2ea85a8979334243a0470b8b2e3692353c6a712d51c2624587090e161d743ad8bf48d4f0284433450598061a9a1b7c00702ea1412066c08d01990c6606a808d18f50c5618c831518650c0e1b78013073a01b417f830307dd0de62cc81bd06f213da5e1c5c10302145a5dbc66518c12bfe1948be495df17546c44ac5842a2f221ffc3ff06650aa615488f31916240a154cd7112060cdc15488fd154223fc3288d1f11f20c2c327852b0ab624042698dbf105610cc5b3890d015a2f0c5db8cf509e6241c3be8bc10d9a366c56242a99b7e33e447f890310562bbc47c8b67124a08544808aff055223ea67ccaa1120533d644b845b0ac2159c43a88ff176e23cc2cb8cd499a3023c131428185022142641c77b1be52e4664a882a96cf22cc1238874969333444f58b4895e32bc434046d583061b52226c65b0b0e1a021b0c9bb13ae2d9a133c217013e0264115802104ce055c3d54267842e08ac0108099013e19d41338c8306c211345c887aa99e30f0430744b787a618cc10c84b699db29bc5fb42b18562096408586a099d30d3c1d08a5099cf11946d8438b8b2e0e2a49cc5bb1271078e10a81e317a533966df882a99bb00744b880d1108d32c65748692991b2af43348b4498f30d841b685b2986319bc3494ac58d2e1a4c3368be6946728cc5624c258b1e24a2078c66f0cda03c25dbc8ff112e05ac43a499d82f605d418148d183de267244ac895120e225c13888d0972336b45c84b7b8222032a533ca6710ea094c4154a6784a2389248fc15513f905660aa8159046d1cde16682b9135200744834719828a35f45a2405d872e01742e54437886e0fd21f5c65f002109be110873682bf085400789fd02be0fac675426d94523092068cc7901a229f211acc8110d903460688c79049a09441218235002209bc1368e29111d08d6166871904691b6648f8b7b0b3622a22d8c58118b11116340861b0b39034663c80d114f90d1e2a18c8c82531ca419f4127842a27a411d82d3176d03a62068347006903461218251049a31e4068888f0d8e22343288849042a1b645f68c31053211dc23382d50d220aac53385790d6218cc1fd84a681a3090c128824d024e03446738849110a1cd407481290022197c2d88cb081a3090c128824d024e339c3288aff10921cd4074842b0022197c66e85b101a21112670c4591c35336e62d859b1309243e4878b790b36263a16bc11305ad128e25186b490ab14e442a4c8b8ace193a074c2151aea19d4166828104c203a45d581571915331633a82cd1989078e0f18192892f043c24b4cd3859a08da38cc1b31c55049e63c8a7d18f2033c093824d111e1b1c1218251053e08546188869198a1c62342c6850d2532662d284771491299e1138a670d2130c614c86b317da089c348846714cf15dc155c36f0555290e14b8a18888f003c0af8633088e0f7236cc2990db127d60af800f1b051c664f48d810d691a165338227088611e2155c06d05551266435846f13110a8e1ca8cd285432b14672851a84cb251c64c412784a21c6400882a505460a8432b8a43186209341378c79110a21f43f3812908b627d434287cb0f9e1d2c3b8812704ca1d9424c8b13110512661f884989863290c38c801104de0a8432b8c31049a32c6442888b08b6193c55086850ace221c3e58cb110f5290e150829f04861c64008826f0cae336c6708c3113d202bc328842b049a11162f2888310f611141e489f71486222442483290e6a0fdc2c98d8c99c3195c61886510856093466ec88b110621ec4928aa11486222458e8886996b32d44cc4cdb95fe30c2150c2510541334e1c98d0b128d0a861508c7914fb093444842a18e320044150829f04860934618801114fa197c1378cc511062c4c4424cc593d21ad465cc4010ca1) (ReplayFast.packedGroup 6 0x259240ec523130e097c47e881d15352e2e291898704be23f440ec9d3103a20ea54dc98112ca2214291898704be23f4068883b0ca210c449a8abf12e6261454d8ab111492a6e291825f11fa00744c48ae9131606cc14b8be304ba1a446a1846512ca0344622883a939705ac5b7425f84be2182461c28d045600844e1817d1426055450289fc84bf2624146888501362d6c4e58bed0d2e18ac336866b013e316c41d8c53071a055412388c30052363c16080f104bd272e291898713123844452828d110a11dc2338c5b0cd6385434885810b3e15dc4c08b8b11862f644e582470b7e20ec54d898a97b32e2c461898908ea259423b846718b6148c4c3828d0cd61a442cf89810b02221470a845116b6059432786510abe24d41858acf0efa1b341f083c912e6107c123883a9717262423b846718b6148c4c3828d0cd61a442bc847516b6026c32882150c66314c1ee83fd1bc1148e4c48bd911fa0a342918b8b10c211dc2338c5b19b633da632cc0b18c304d447b40d5851a2eac0108c33138605f450980d517e530ce2aa8a2c97172f6447e89890a460a3463286930d2e19b466d4523910a148c129883a8a472f6447e8c3313022e2c1718c61013e22946b4852297170b8c4c48bd911fa0a344428b8b0492094c461883b042a2eac04c8c61186637a40b288a5130207c4612852317e60db439d80c107b931c660d8c52986726241468c3297170b8c4b28bd911fa2e2c4c44523910a05ac0f885e505c625944c48bd911fa0a341248253118620ec10a8bab158e37a44c5815502b630944ac8bf300c202bc06085e112e60f242914c659c3a2612631cbdb107531864c48c45852e2d846f44c33983637a25ecc861013e20ec06880a912c928fe2088a3e89472514251806e913f2f6444f45d38ba601ba614c5e10a513056272821f0c65302e37882ed05822a4a601c59f14910c5e18b85650a052cf60c68abd167a08da50dc7790f3e1df43668c53143613940aa81730a5232742dc861c96b708ac10c8c52968b1d4c4e48c7095e30bbc0eb8111010601ba4c6c327066226344bc40039206000c4c24aef8146026400a425f935a0402001c00304bd2406001890093b7000c4ed483f800620fa43fc00310fd1eb600187ac8e33000c38c499d8006267225bc003096d0c560018314804b000c01240db8006036a316c0030c5922c600188b0958f000c64d4a93800635f2544c00316b528760018a1c8cf7000c33d4a01800628024eec00313b9270600189c0935b000c4d64077800601da4b0c00312c12576001895c92b3000c4ac46f180061bc22e2c0030b892546001895085ff000c17f430580060c121b4c00306d10dae001836a81db000c076435f80060d7a406c0031019253e001894e9297000c4a5494980062522167c003059d25160018944889f000c2274a2380062a2247bc00311ed28460018a92917b000c45e406f800601ba00dcac70182006a3f7c8a9051e029c04d8e2d162e288a002c8b3109a00144644107891e041c25a4405882210123cbc0030f2e302a2f1c00305ba28443e185e30d322d141af836906d61fbc5fb4835906a1eaa519c283186120d63e180d101521f923f7c4ad084a2f64181461d83e217c2006c5d9058e1ada005c45b0a860c2c2c588350c3a187c5784003801a002c0018a33001a002c00187ef0f1d178e31a801c8a17142c2f148e18a162382432c50b10c91c9e2858726817b142c05e42bd95de0af25a4cb490579239e47382bc83c7142c0f145a98b520af25ebc50b17ad03a628580e8824f142c093490d8a162432316c62d05792b8e57182bc8a47148c15e47498e920af25ffc50b1bf12fd665382bc85970b2c15e423f847e0af25f9ccef0579260e28589828e771cec15e4be597e60af253cc50b14f129662858a58978b142c6944a5f8a16297a59cc50b16712efe61482bc924b249415e4ba99a5e0af23b3c7670579077628581dc9007200c15e46bb8d760af22eec5dd05792e7e2858d848b6f142c2db4b6396c60af25cecba905792cd65cf82bc80ef01dc15e495992b20af2572c50b17892ace55982bc958b319415e4abd98c60af23f4c50b0fd12abe55782bc947f28fc15e418b83160af20c7c18f057906360c682bc86630cc415e45d78bae0af228ec51d0579176e2ed82bc8b9f173c15e44e589ca0af22b4c50b0ad1155e2ab82bc8abf157c15e45598ab20af22aec55d0579064e28581928bbf142c2ef45298a520af2292c5250579148629082bc8bab175415e45198a320af2273c50b09cd138e27182bc89bb137415e40358a1600d22aac5550579156e2ad82bc8ad7142c2b549f793ee0af2558c16b0af520d6185845b073620d41f04a9b8cd2194420f8d789423034450847ef848e1fba4fdc29913f528ee22b8c4494671eac006892082c326ec0b04a1194d21eaa3f7c7ef00061e5c6ba4a0781a22fda46dc84104c7222c130c2471191097e46d895105e9023e04786a6844b19d435986b504c615f4130825f044a281a131c00f0446281c13143998cbe0e622f1c1e70bc5274633482c50d6923862958a2b11c111163e7877d088926661488da692d3116c51d441d883a2cd2480c2f505de080445e47ff8cba1ffa463c66f04fa1a4a41fc27b10fe04f44d688bd107d21fe177887f05e922262d28d9690ff081445e47ad928a)) (q (ReplayFast.packedGroup 6 0x250c0548c12896322ec5d580d110660304010809917e61e5a232c07712ae0f5c31d88bb071e257c3348a8911e901de1c7895f0cd201dc496835906ae0d5402d805900ae2f8c228869110fa16042328943124a254c2a884b10a0f27dc61e44b186160e4c1c885070c3e237a232c35906ae0d5402d805900ae11d460943d7871e257c3348077125a12c411386910d26160423287170b360f5a258c35900ae016c1aa835700b201dc4968943096230f41c7895f0cd2153434844b187260e442a3830b067a12c4325454d8b021d241ebc54d12a50e3e1eb838f051a23d41288964871f01dc496869d07ae23641c7822a91b318d41cb8215042e22ec46c8c3b16ba1c621ebc38f072a0e5c1c88957003a23d4146822b17562a5c32789250c5622ec46c852b12a61a4432086650b02331a1c7c69d00ee24b41ca8393072205941c78957003a23d414686510c9e249443e852b12a6262450d894313a620cc01f8c0f07ae29060f5812305e9286e1cb839307220d141858b5f113a0cf42c08abb0e5611445f04989872a0e4c1c88423082e250c4a383c9061618fc58d4987930e051c09b8149106623dc12582ed129e22ea4c3c6f11176092443e438f80ee24b434e85470c6a059461d87b30f6a1f4c51289771746186c33284f111b216041c74973851a18d43d989890fa616044bb86908d3b21f41ac805700b60d541ab8059187a25cc34e88f492e7093c00e469d89ba01dc4968395072e0a346198c1b12a622c42a888d90cca27dc4ab835d8c6a0d7434e483b91ea0946052883a80ef01dc47a825112860344419835906ae0d5402d805900ae193604f8c1284a30294419807711ea0944326483b84a220ca326c07711ea255c2af8a2b0c9a20cc213883a80ef01dc4ab876f8abe193a1dac66d0e2e11b470e407786b20d5c1aa805b00b2015c03b89871436254c6198c3c80ef0a341da89730d260e541c8845109661dbc3af876d13ca1a442c08c430c96254c31a807712bd286e2a4887c92e70e541cb83910cae19ac3368ae90e2e18d44b98977141a25343ec845113ca1a5c32585a50a82254a1dac28d072e0e4426689431436293c32b866d15d2290438b8635066210541da846d12ee1a5c3ed8581070a16943af834b12a614ac2f74a4f8d26089c51ac4610e2d286e146866b0d2216042cd859f12a625344c38c430f3a1e7c51289e50c962b7431d8165175622ea266c4cd131711a434949898f761d7c62189878a9e21f24c2c4c5099e04540a4860f80de23dc2eb860e930310b40a384ce84b7190c12d44458c862c72019c63d006510a62c5844484b3197c12c42b18cca0ac20afc42902bd097e15f825e873f190c1cf489f8a722f0a204c11308111c663208bb6899b108444f44ad80c21c6221ac4ad08690536256814c88fb12b423e4479895a11e2219c4ad086512a625684a8894f12b4253447b895a11ea014c4cd0051131e26380288997132c01444c9899200a2262c4c50051133e2678028828b05140144149829200a2099c133005104de09b802888c7118c014446188c200a2261c4c30051051e0a38028897b12f4014440f881e00a220cc4190051105620a8028885b10b401444c1898200a21e1c3c3005112fe25f8028877f0efc01443bd877a00a224fc49f0051126e24d8028893b127401443b9877200a2237c46f005111b62368028876b0ed4014446b88d600a209dc13b005104fe09f802888e311c401444bb897600a2212c425005111a62348028885f10bc0144417882e00a2211c423005105060a08028884310840144977872a0e5c32b86690d3a257a4b9c5ab1565259650389428e2f004c036839d0e2d227e314866b0cda227a49ac3310a4923f641d88328a9b15345278c42885710ac014471d87921c723abc39507260e4420f842f128e00a422d83c90ead1e062c584d30f0122961cb83930722134c298830b1a0122161ca8393072200fc29f83410e5221863a989c907e6187c15d483b81a2250a15dc393072e1442078c0f100de020c080427984f2240409889ad12a20aec176481d8406113a251c673094510260888b42878b0cc4204425f878a097c11247d5832608da2bec18d1859149e309861b1362192a014c88517b620ec0148253130d113e50082ed02862512171c1d7151d087610e8cd284bf26b4227411789ba18ca014cc6300520b8c4b280d11aad00a60148c71130100a6171896501a223f46aa8029114a21845b0809b1ba22d6a014c2e312ca034447e888504be045c01486491be61de43e58861147a045c138808b002220fc4c2402985c6259406888fd1aaa0b8c4b280d111fa262c4428029058a25da014c247005106fe54b82bf0a4e19d40df45238c92195c32f801104ee2a5c15f8527037f0bb43598157037e15f212fc2e312ca034447e811704be162c430828b16b6059444285450c9e157c49a830b007e2b3c3be8731067e0c9c50d425f924a261208bc25f11fa2624291801d022e20ec068896513f6218208bc25f11fa221458c8523130e097c47e801d1312045c550898b13a627dc5cf8651157e2ba410a80a3017a1f542238dc6822f148c4c3825f11fa00744c48ae91316260440e8117110a22940b58a9b10762afc4e98bdf0c9e24944b98965126a28d419483c91846065c6858451090629242fd86b09537097c47e80d11716) (ReplayFast.packedGroup 6 0x5ec32b862b09fa02643c683010f0e19fc0f8855904922ef42df8b5106a61eec14f875f047217dc06c80d7135d13f60ba817b04a61f0c418855904921fa441344cd863a05d40bd831b110225b43f280990ff10e0e146831d02ea00dc336866b0c4e140c012806d07061a5a258c88d1086127612388ca88172124202c253104100de18e816515d219a4336866b0cde195c27485810b561a342d18b7909fa337c2d6868b0a0201b4009839d11e20c04401863d0b7e10143c3840b195214d461c81f111d617c4674829f055a1e9c01b8bbd0dfa066c0bf8ccc88170c7427e864e880b19ac33684e916f22ba4346831d09fa19a434585a30b5601b41ce80130602200c2df863d0b5a23c42c08537187207c4202864f1c111016581864a86b31d1c3a687d30e5e2eec1cb431d863a18ac510835915d200741ebc8751b7e2e4218ecae906b200741da8905063a27da1dac28d17550c76574863d06b2007418d866d0cd6189c5d5868d051a0a643f48509191a2dd418e80ac872f0abc55b83a9067a0d0c01e8878872b01a4408438f855a0d4a1acc35906362204315822b051a0d6418d8ae9140e21d21acc62b049e35b218dc66d0cd618ac313831b06b21424346822a86b300841c7817506b10e4e1468696871f19ac3368021071e13f4574806d0026178c3d8828d0a1a1a5a1c8c2530dc50e3e335866d0636189c28185ab13360294327891704a632a21acc09d06bd0d5e5ba806d00260e742f143558fd2284a1a6c7e918710d0663286f085770efc1a642a3914e15146fa889b007e2e4a132c09b014e027c031829504a22d843d84251813e018c04f80d1014e026c3e1829516c1018e41280d1112d016e028884c80b3116c385864a80af018c4ab835906ae0d5402d805900ae21f4129839480c70ed4327852b04a224b415d894300c6256c1c9839110fa099422d8c490ed21db43a9872d05460d0455f803f1065099643e835906ae0d5402d805900ae0e3c28383b504a224b41ac835706aa016c02c80570ca20e5c20b8264871f193c2958251125a0d641ab835500b6016402b838f080e09921dac64f0a560944496835906ae0d5402d805900ae0ed43288417128e190c1c78506876b185c031895b0576250c22d8c491a361daa128ce2f128e193c29585670aca157c4a9894d0c8609421c7c06312b60aec4a1839307220e3c18586150c86237c492858b12a50e5e15d894300c6256c44288330eae194215dc0a910b10946031895b072e0e4c1c88780810b0cc420240778992021426240638962018c328895680c70ed447a82bb04a2018c4a9807708d20f5c4b2895f093a31ba03bc2bb076a23d41288077093a257c4b283b5107501de15d806312a612c41da825100ee13242628085077a00d42058111099a02a4052814a899b0aec25884c9076a23d41ac835706aa016c02c805712860344419813b182512c61da88f50576094420c840f11f90f5e15d846d1469018e03b8637076a23d415d8251072e0e442f2853500c6257c334849d0d6a1ac40f38bd70d220a5c44e81f314a1018e1da88f506b20d5c1aa805b00b2015c031854c876b01dc15d83b512a60f5c128840712ae25cc31e84cc880f105c32843b585760a34203866b076911962368696880f0aec1468a29149d0f5e15d828d04a2257c5748a91093a2d5c52743958c9a20ca15dc87d07ae093c47a82bb12a601dc1eb828d0c6e21f42588977171231fc228894d189237946ea42bb80ee0f5c47a863710fa119415d8395072212c430989770f4a2e243b88406896301dc31b87d913ca13321ebc87d08ca0aec128839312ae12c44a983d711ea2afc7178833125a242c394872d0fa61e7c309c077072a0e5c1c88bfd0bde257c2c08a9087af11944ab84b112a60e5c1c881f70bee2e5c1eb44b192ae01dc1288b29125a0e4c1c88aa1157e28144a688331286134c18580d1114a237c47a863d0b020a34574869088cb094403b853d0a7e14e44ab892d1652254a15dc61b0c2601dc15d89c90f6611944ab824f099a23d2232c0770c36184c15d87890e620f5e1288393072238bc55f892d18a220ca128c07704a2119445d8569128e01dc321871d04a2253426982bb0f121d6c430894307ae2fa44ab425188ca22ec4a9871d07ae255c128894700ee0e5c2b2887d125a36544af8ae909621e6c68b88f5051a2a445c482270b3e16dc38b48bb87ae255c55083d712ae1c7403b89470c86253426982bb0f121d6c430894308ca159c496887d110a274c4194861872a0e4c685471d8a5611961eb864f12ad0f5e1eb894700ee190c23284b10f661332232c0770a6a1192266c07716a2192c232c95300ee0d641ab835500b6016402b886084a301dc4a38643072a0e4c12888f5051a11944ab84cd1286342c3a987b30e3a261c4a948618a5614bc5168c3c8e3b2d4403b44cd851a1332232c94708ca20cc34ec42f0ca1119603b86430ca210ac496888510f9094612889570ca210bc21188fc84a301dc3218395072609444a183c907e61d4c3d984650c95133623480770c861334349892d181225da258c643072a0e4c430446580ee14f443e43d791ea093c43e438f872a0e4c1c8871c80ef0d6402b805b00b20d541ab80770532304a03bc38f12be19a41ac835706aa016c02c805700ee255c1eb86390c76099423284b10a9b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b140f088f880e71ce43fc896d102223e4039896f051a220404180dd0456270c010817d02aa056c3288379106e02b421b8247117e2b1c5f28bf3129e100c1fe813d0a521cec0ed82f4886f1ce440888f900e625bc14687f912da037411589c300420de405688370c9e05f40aa88810ad238bc5b6862c86f31fe44b688650ff225b440888f9157e258c039896f01ba027c146822b0e7200840be815b02aa020c14f843711ba259c4b588810a8a22840f8858f11ce1944199842f0a521fa42dc86650c7e10e206ec0831102204447c807312de0a343fc896d0e7218bc3158215043219443488227117e16cc2bb8247106e21941c089eb0a51020e039896f0ff225b440888f9051a0bb439c82ef010608240eb88810ca2333406e86ba856311e40a340b194ea27b45d8407392ce1ce4450896b100a02c44b8843711ba0e643e287d10f961c1c3bc8881002f1f4c38682710cb2163c0b581f10a8a327c65d87050a1e0de427b862100e60abc00b82b10c3510de39c881111f22a64010888102fa05546cf876d117d02c640888f90162237413b81be81631fe44b6881111f2193c291896b12ce1ce445082710162157c440816b1a1902c639c88a104e21fe44b6881111f2193c295852312ce25ac2c7893101620ea457d81eb10ba0f461458a1c81631ce4450896b016207c444040b1902223e43fc896d080e258c328842f106e193c39c88a1110224c4295869912d6259c402891102d600fc2b480b10336091c30740b182d609c42c786f70df21bec3a98703144a1d043cf81b9037a0de428784f7195a124c0b3819f061e187c1e885f30b9a1e4c3c886bd0a0202c421b43d180e60ce430983d083c3078441b48119102378c56648039be223e23fcc88104a62ee23f4c9710e7225bc57482cb1522089c3d8c5b30f5f0db423c47a5866614823c0c137029225444a282ec8ee70b145ac895105d9077e14b89f8839b07340e4807d03bd014e1b182ed0582014c4a741df8226077a0e3c95d058e252c0e3476d848e2ee239cc73911f20a245b08d470fca05dc16f885c8eaf094c440473f866215b239cccbd04862ee2399c5df0d61110619884408e3b375c41b4717826e0524037470b842e3342371c9ad10b91b7e5748a42807b0a3401e8c7e8daf08f410f8192851f0a3c4ed46c598ea193c2b38881124a179436282ed05ea0a7c03288370c5a0d36160894f175619444d6814900420d3471184328d8b22042f288f70dae0bbc378829f0d8a22fa36bc94b026a044441b89e90c591b160328247106d1aee41b862d848e22fa307c17f185a22fa0efc1df00dd140e230846d06ad12de12788f8803703040a380df0036010e021894f15710f6e14581410de10c760a481370c1d0aae012859f0c660f6c155431b842a18ca042c3d301090b2e3348b88830318b425b417983021faa01bc42b142d009601e864915d2007401b831d063619a4336866b0c5205ec0ba8179004a0b2c43a899b0ca227dc55080350d890b2e18e8175004a05e401e864915d2007401b8165063619a431586270dae0aa46df88f30bca0ad42a8882b007e1b7c2ab82cb0a060c9c1998307067e1ccc37e819b192a05fc35d86528dbf00f43248ae9003a0c740ba86d71b7e20ac0bd87b1048e1fa445946d7863a05d4012817902f600f401b831b15d219a4336866b0cae18a414689f71542194434b80350d8a01b460f88f10f0e07c436b8479085e02b236bc5bf08e203ec5c682ef11ca1e6a362c28d06be119404c808d086610342548121072a0c5e08a82f2804b00f401b831d0cda19ac3138565062e140c03680248d8311b434e8916862f00f401b8627062d00f618e86c102ea00f2360c17b063900f6335866d15d200f41ab835f0d82241404c8a668d832ba418d845f803a093c503888080af015c22f468d80ae26e233fc05716990cae02b832a8c9b015c504461b80ae344a1e8c05707a1184e02b8cc88bc7015c36f45ad80ae2b4a159c057056515ae02b89fe8ab3015c40a435b80ae0d6a2a6c0570d81140602b877289ff015c39f44fd80ae1b12266c0570dad0e3e02b873887070b041a6c15503250cd61dc84ce807b0c7401e80d796e630e201ec34d063a05d40bd866f007a235404c8c16807b0d3418e817902ea05ec01e878d0132094c412403d869a0e0c18e84fd007a035c04c823384a631da06bc249177900f626680d7069a2ba431a8337070614ac18e817502f619a433586570c5218ac2a68027007e00f427f89210ad6140432587b30f6a1f4c4dd82af071e0cd41198239011a1eaa119c29f04661a7c35085bd090610342aa87af013220e22aacc0507921d845a9438f8c4e0e3a2a6c34d04a62ba41a6863501ae0cdc1c1852b063a05d40bd81650cd219ac31384ff0ad6192c3df86fd033605fc1c7c38f199a0c041608c288a0f05244a7450195de210227fc28d006e0c6c2aa869706ab0a3433583411c320d5227ec1f103d60a3418e824909fa026433f8c0b177913f601b831b04a6245c42088270aaa365c1aa438f8c5627121a6c31d02ea2fba06bc383063a035c704888d127a02642ac8843048e1fa446540d7863a2ba4337865701ae21cc43d85590ac60d34445838f10e1035e18e817502f600dc18d8ae90cda19ac06b85550ac61e1c03680991b2e0d5412488b881af13fc295817902ea) (ReplayFast.packedGroup 6 0x5e2187c30f0c25065e101806282e30f24185854b09a60ca4321819682a305440b841d580be04d408f804680f301e40ea831e8717196422d816b0715225617782f5169604740ec806e82330a340a382ee803f046400f48258522018a393c4d306160c4419545cb91e22172141c64b061620920e9c2830e4d06de05288be836b06dc0da8a8480bb134c0158b950a22074c5be85cb00ba1e4424485008267174444a8c6e81b304cc06c471d877a1c72454c4e5031a2b1446a48a783ea2a0a223c0a9088d22963358d9c914719bc01288e291431ac435982c9094d138e31384e30d22089c2d94573851a11a43358692878b0f4c1e2444b8896046c25345718ae615c244dc4710d25225e22686810b2a13fa111c4e1044618ca44ac6b30242129a437c98b0d2e18a43358dcb07dd1e962a387a50c95209625687b4902b2854073467f804a1a4a0edc2c503b5018e70988250cfe018a34dc2ef0d360bb2216c3c9085a01844ea88a48923196414f894f0d421a7c0388491092a37fa00dc147085a006c17782f5058a0b0c4a78087102a36a426747a5942a2b0a39fcaf105d90446088806e8d3704dc47b41db8e76076c47b467f84a621ba331cabd0e7e14a232dc421081e15b43d244ef801a1c5c26544c58d52127c47b860c8673134c2df8b6b09de0ce42f743438906122c2348421077a1312151c4870cc62b440ea8079020e19fa031c911019e196c1ef82a311521a6c45580630686224e2b3884b88661942031c65b054622a44558911019e018c492886f165224b4449821507be312c62a822b0f1b1bc436cc34d02b11866038894e85470a8c30c45e98cb217a467142a38546226c71788aa8c3321bc36c88971222186462a884b1222033c5d58c4b02aa2db21a1c64f11550a8e43786d9112e315415183370cb637d460d8c4a85471544488803f0d360ea415188ad06861cac4dd80e70cb51b66488824d10dd0a8e48882a3112e00740678063114227ec42542a390960a34455892f114e1a6c488809b10de225444d80a9014e22843c682190456059415188a9124a11f43be86cd1586114434986970cda1b6244ac911115638bc451891f112602d434d828d125e229c32785670abe22a40c18d03115e2ba444a491f8136244406783b5042a247c625492f9096009414986910d26119c4974943804a0a346fe83b491870854461492f8b3e2cca34dc69b0ca222aa34dc69b122224bc4378247189e224a497c86f125e22ac21584170bca244406782471126193c2b48be5189524be43788a90d3624b444983db109524b6123891091e3108c328476396ca2704327469b9222033c031865b8d362282170c65b0b763302059c32905c20fdc1cf850101661d8a44acbe304ba1a4423388f10aee34c43f9c6b1024220ea3d8cbe304ba1ec44fc44af918e12041c487b0832f065c28d84830d6216e46808511095e1fca323c2c50d6a1adc31586710bbe079411b43a384d6099c44a40398a7e0ca40c1864707920f843a3874d0ea627245a2872f164e145405b833d067e136c26c83a300721a32488ce13104923f62158ae2802f09c450587c50fa21f2c3838779002d201e4038a6291eb0b1451b86b711cb19cc25348df8e2e0bca46ec4c305e504a629b8329027e04a246cc49b08c2132a46ac3330a5122ee19389e1165d2296037802f028a0aec06f832717a9227600e8ad88ff31fe40ed8ad8903f16e440f47618b1e17ac51389e2887b1d8421e85010ec51abe35789bc910b217c6e0886c90fb116c543447d89a614c45c7430386d60da41af847d060521861b9899290b32ffc436474f941e1d3c49e483b887e129a419c21512b10b5e06883df17ee1b1a167c6b10d6a252416781e705ad20560a283bf0051200e0f38bd6863b0c7426547f9819e02945fb47f79836373a36ec6dd10a10a066a0827705011fa613e8c3109022d1c487401f803e040203cc07909691e86124824b14c11d965dc80a514dd1d060cf856a80f301e4259473b828e0bca39cc09d01560d7a1e7cb61079d1cce2a687648e3b0ee419047039836320237bc6370a72134c0b5858f13623752004c9a9051a26a457488910d221a4c2c08451001222bc5f489710c9e38bc2b2855f12fe26546b584b8801326a457486931332002443646e38132028c5b087a08d77027c423400988ce0022316c5970d1118865a5814c895b28944dd85410b162b2220ec41d018212b4497460f9376289465144b788d21a3a09fc5bf139231ac60c8b370a2d036609f806e817b217405e8881096e036403944fb88ce2fb205ec0bd117e13ec47c8241110113ee27d871d110202f431644fb80e631d460d40bd817a111e47c807301b221720ebc2c503ae07945b284bd0d6d0f662ab8bab183613ec0bd81e307b202b206cc28b183629a205ec96d11020b7400e8971159a01cc32785570ca208540f08739014602f455f87e51836027c06c8a6313d22ab414e82d3004a27d4223836d0e65078603981e1154225b20f0c8030c1e25c40f08c75140107860f081ff0dc50786307897103c204f442e440984ee1bc46a7840911ed183e5dc860f0d8a1d5c4b6461b811a253c11c460f91f237c400e425f84ee097a21bc28d08c901ce03987f912d90de6230846d0fed07864a28c7505d9076e10a8a4c81bb09c44da40838c6e1f1a039cde300e6)) (q (ReplayFast.packedGroup 6 0x16bc337882900a6344441381090c9e0924421410987e20cdc41e8545026e17942b4856d1576104c228883717c20c2c39587d7072d014e018884300a6042449288410c9e157c41889f7107a0b7441185d1026e0d14031828f104106a633489d1058a28dc28e8237047a08842008818821300c44218053021224944204109905600c44218053104604dc32785570abe20f44188821015220dc1a2825080a7014c084882b0352245c2d28d97104106a60298109105605ee41082930d2904260298031108604dc676884715d2193c32885ab0ace20c4084815f140a049c20086b10bf60b520afc43302be078a084c6510c9e34c435a89e90bf6100408f883b0d1d014e029883d174204220aec3291a621ad42dc8483179a187c1cf4117843a362440381e502ba064a084c67f114a256a029c03110861944327884109d215a420d842700a6038610a80d584562dc40f14053985620e441b83c9178a208c29c8031026e1f7c4168cdd00a60a5c03188550082163c44c87750b8216ec0fd83a70ea61fac1fa8299015e049a029c79d144a215460640319c4a20ac4ab8e2510560a340188025042a0ed460d817b0f860234048823904760e0c08b40319c4a20ac146803112bd01060f88b84806338944158137113600c4420864910160a34029866f153a038441e80c5106e192c3dd875f0f6a28943df86fd0f66208c116882d0212156436886f501aa018c42a889903e206c42c783af0be213dc0b385c30626061c02040d580a63894415828d057219bc0d483b503a622c40bb870b0609014e44d88370062210406281370c92202c32587b5144a20f42c18e2510560a344dd87b30fa61f7c4168829042a0ed40108ac717f233844238663055e2adc5b0856b0f8601c430d4031913638944158949107a255c146882b06aa1024378803101f6035410185a700a6245c348495f958e211a1aac823018a37543da8a25150a160434b83550d21255e0b283b492931924712803d1055226e1ef8e250ba122662c788988ba3111c41045ab8cd20a644a441379742025c574889a812f025c2e88ced10560a344b285ab076a00843318961026e05244a886c1929e0bb2331c823108620f442085410c6a018c4e1817d0b1e07c4045830517ca06346668d9f053e20a433284390b72198a2d5c827012e210c27cc249104506c62a081b116dd077e676882a812f025c03186c1105633b442381df052e2f8c2d08956812f025c26fc8f1106d025e04b8831055710ac328409787be1b04415895f13ce27dc4b282990d8220ac6768ae9108e193c3288215024e105c155868f08c2255c26f809707b90aae10a84f90b560aac5d981e292bf1744420883d080e20e455888229233134c4af46c18d8220f414689648d831b044b4891900c525a63608651084620dc20b8839085620c42e88841171218ac146822b02ca15ea360c651084620dc21588310616105c41c83c90ba2210422889570d820f844cc874d00c626fc4e5882292cb19fc45289568ba317444238ced10562594018cb89051a00c24b2c5d1108e33b4415846d12ae245c2cd89b692bf2b5406587748ba317445d08be28ba311c441042d58ba214ac2b082d51492256e70c882085ab20f426988230d560b1441582cd10520b544228b0f0cbe1944537883712b637cc23e806302ca2eac14a812717a232cc20b495b8ef21f2c4b48775082e032c41c495788c211b46a4495388a22eba4a6c55d16c515f62be87c292970a34563489b91362082062c0c50afb001c6af42b788b6162c15b40c58c7220e431a8847042a15f43e180c518ae299a2bec6370c6a211c2be8a6692932f8c5148e1886af166c2d28356928f294c031451194f6018a0bcc51702f21442497c63715d5227e2398a488bc714e42df83a9075e0e9c245848f0bc613645be82f9113d1fa64c982170fd124b660d8aee878b10441e2491f8d8a25aa488ccdd003a2b9a329c9a3003a0aa21c0c3810ca524061568271179123961de8980912b19ac51447f388c211b41e6478781a22b7a39ec013073a01b4180473598b21e7238ac0d110790c1627283048bd320e4068896289872f8c69887f3131511ee269873d17f90276498845b127d007e22d86590c92007447987d70fba275c3b886810e2a27c409182f505de007c008883f04f224ec2c98062803f19f41388063013602745b08951003e1e1a1a4c56510ad0c0e0128a1881bf162c2f4409d813a037c07d847b09861942090c24700b5037e1f68650813b0a2406f80a911e202745b080ab07da0c0a06fc28912c2037c0d9805b0242091c39a4121848e212206fc12108f6037a090c28916c2248206fc28916c22484144890112ba225455282f505de25440908821085e037c02380290692195224cc8e508da1262472cc1108e2216a3c5c5930be1123631a8de714790436246810c8ed30efc2634749804a1d222e2c5c500c51aa622d868087370c2c32c858b07361a0430f878b0f9512ce334879b09662a3459544b387521da43cd84b31796345a1b1c36306da2294601829308f1032e32183290ea6272457e851a812b0b1432386a911aa129c1b685df19ae28c411b8095019523561628069023e1b5e36b8c56915f19d415f86b2915b1adc47286b2862f0b2418b86b69157162c595461389ba155c290431f91ee17fc6d5417989b2) (ReplayFast.packedGroup 6 0x12be4ec883c86c723c4328842f06c5110e123887a86c702f41c2820306c61e52200c66b0a390f9e62a84af07b22e240568295072e19da1b1cc550a66357c20b812118aa14cc10a84f903c60d8c5e943858c9223c4328842f19b90b565f5882685870e141c483ee825318f409442639342222c13189a307ce21040688903051a2b1c130429797c6097434884790b6e10fc22189f710061ac2131c9a110ce2c54078c365133e1a64329886701e2098a066c0cd0632100c1fe8401194103c6146809b052e085404f8651175638b40ac815502b6253c16082c304762db409e83fd05ea18cc03f868b01e1018e16a806283a7074c03141cb8396018a0d9c1b310dd16de0d98c7889c706cc27143a383660e8a2dac78100c516ce3b980628b5f1b7c03143cf879e018a2d5c6e300c50a3e1478062850f0a1c031425f8366097a0e6c1cd00c50e560d9839484f309e403145a78366230a2d0c81d00c514ce5b08062824b06cc092451d9332018a112c1b3044914660d989c280f701ec03142078366081a27cc96100c5139e4ae8062898b2bb403144bf92aa018a15ac1b3056912be4958062883725440314409923a018a1f6c80d00c50f6655d8062809f013c03141a7834e018a0fec1fd00c50e5e2d0806286eb06cc2da429d836616ca0bec1b302f908260d98208835b06cc0d641af836606ba14ac5af00c507260e48062851306cc14e42018b4e018a0b9c17300c505de0bb8062811b0804031402d852a018a00ac365133e25ac4d08003002a268c329808d10ce0a2c016408d933e263c1ba88c907b2193c49d808d0abe018c144839716c234740bb81e3121a2c5a1ecc88b07161b821bac98f133e196422d888b06ea00441f68841072e018c1c5890104e224ec4bc826d16690dd61ec808d06e90f6654c802106ea1904116898f0cb2116c44581b307162cb40be893b0d02056c3e287cb0ea61de46f98bf511ce263442043758fde219a046c98f0cb2116c445838b165a24ec3408c830abd00564b589a10006116c1b2899f002a193c29183d9131e0dd4031808d04d609c40df801086eb0a241ba43d980060d944b58d35133e0f6449688da87b3193c29586510a46116c10a82c5185a315c0bf80af0e7e09ac1448063011a263c4fb85650c8e24ec46a840112f2207c47a408d8a56222c1368cab0abe24ea00ac90310ce25ac0688b1480070d944cf80031192222c328842f048e2102001c365133e25ac34e884101a2240c69a8365133e194421782150c9e101c5d5802117a6055400a8e2d03c602341ec818f0472270c161800287eb0ae46cf8a5704ee1cfa1f6c24711150e5e1448396875f26ec07343978132028c5b08014870715b455e436586ca0c921bdcb3b0a510dd65b08ba486cb094c4454363831e1c5a1accd1d00c50cf60f385de83832e2414685b70381017619483c908b60c2c29883e10e8e1d343a5875313921cbc4df87cb0a361a9419e8ad5089a0dd402e43558cda2fea181c30300c50b560128dae852f0a4c6cb86910cd619b460f42919b32352a11ec6350479094631a8541047b192c3da89bb17f108763308c5c8407099442841e5995e018a09ac28d026a28020e2c1c511fd074e04c80a316c20bfc2844135952604d4006883b17c5071e54982f2838b1fa4471414d8e2e27cc00684bf098901f603e8109171101f60e988430ca20fb40298109051a089c5c481370ca2193c101821d00fa155c1b185b71a9101f6146821d037e194409b823d0866014c32782031082042441b883d03ca17743d681c503821ec4342836d14a605344ae807d038d07164118109051a1a442c08b8912a638644cc806302d6071210ec23d1062014c328864f04062104084828d0d222e2409b8837043a38642cf89991b72208a10ec23d1062014c328864f04060a3409b8837043a2c14076423d80a6194432782031082157c2b281e5107908760298827108e20a4156813710823444327852b02120a34348858112a60ea405889f7104620f4185835907d1080e084828d0d222e2409b8a1f1c4218142b385fb03820bb417a843302260494250862083cb208c2f2864f09d2014c4138109051a1a442c08b89026e15a471781e502ca17ac3ba89c906ca14cc42385b90b6e22820f2c8370c9e179427485691c5e20e41e48053104e04245c4813712a60a34115821912420f8c0e087470b6e27241b28846838b33544188e2f0abe20e46b585ea829b294c327805302122e2421f84fb0d220db409b8177038a1f0c17682f5190a044c2738519029a1ac45a541c19712089c23c40ed952e12bc24088c702ee16bc0e080ed08f1074e02984f9104d0426410891705ba111c084888910810426012883d0212018c02988270cde20a43348847055a245c1b88d11026e1f7c41681d31086208c1a2808b0ede20c20e9c58f0a82192c3d987bb0fa61d7c1578ab706f61a8c0fa85ac821319bc48b866b039621040848822839716bc148820303962e0a084c1d3021220c20e9c1370cd2211c2f289170b5e19bc4148025107a19ac3138053104e074c41c87a11ade210c3ee87db15761d6c3ae8ce706ca20dc2af8c01064e2e720e9c053104e092471788428213014c4138109026e19a442389170b5e19bc41488391ade1f7455d87711c1d04260298827021209243288842821300943348847122e))) (q (q (ReplayFast.packedGroup 6 0x179455083d1124a322c06f88b910f603b441d8b89127e191c0998064801b003433989f30946081405586b10942126c11a813502c102ae00686730c9e17ec0e3400d8ca20034055842f029a28043b1828b02e102ae0e686690c92007c12f80110c9e249455083370156064c1328a050d8a04cc06f888701d20c7a132c193046b194419b800f086602a40b84193839a19a40558649003e097c008892515420cdc4e9809f0d8a04cc43140ab924a2a8400f8993111e05ac05589d3157e1b14570897c8157223c42280ab001e194a055c88f0ca2091c43588cd05162972006c1cd0ce219a4324801f04be004432789250ca22a8419b85fb0c0a180c1ba80df07a20df40eb800d140a1b14099886a801b19440e6864f0c0a180c2fd801f154219a4338837506fa075c18b83d1094e00340558a93032502ae32785fb0c0a0c5c3288603003e2a84334867106ea0df40eb88ad128a0a7c1c683d101be192412f8011124a0cdc2f28089015604cc424897d044305ac57040ab923e0194055804883af13bc35684bd05e507363278651039a17ec3028a3707a2075c450842f02e1075e32781cd0c0a17ec51b80ed00b50736324801f04be00444928aa1066e2a440e38a370d660b244a288f701be18341e188a1140a03b40e641c7952227cc324801f04be004432789250ca22a8419b85ff01be05840e38a05082e03b459c81cd8d8a04cc46641c787a2064c46f82c502e1064e00781718c8e21220b0c3d11542037c324801f04be0044492833713a61a7455f86c5026621240b8897c81db2afc1e880ec8267296400f852308b609c41368cab10f503b642482471041037e06f8cfd05d90336176828b0ca227a461680cd001e075c46f40cd985a249450280cd0bb22ed40c940df910e037c074c2c5095d037e67e844e80d3071c39d80690bb22afc456407b86da01ea066ccb9188d003e64582c5066600ec2d485d9001e03345bd8762819b0b1436b400f801e08843ea407b8ce204ca01dc2c51a7a23d2013c0130cc1007e1328c550a66007c4908dcf04ca31542998d5f003f009c00f826518aa14cc15b864e804f13a411a826518aa0b7c2da86490076037c0138665002209e407640278b6a0b7c11a803b019a009c05e8265003e38bc0678c550a661924327855f0b7e078c07881650cee2a64315801100f605843eb87db13761d7452280e91a95058665b8719118103c62f589290eea07ac3e98c0705d9037e2da82df046a00ec06680bd04ca007c71780cf18aa14cc327855f11a6078c22d80df1a0e03a64608183110500ee645801e804f08d416f8581004e00ec066c0f1002900ee00f82350d32099462a8925032e07942b382ed0c22182c08983c10ba6142a013c02704ca007c71780cf18aa14cc327855f03c6016a013c58b0b020b7c05e823504ca315429985b5004e122c36d88d30eaa05841ec4027803e38bc2e8401f84ca31542998ba704ca007c62a853305be02f42da80270cee18ac03d8ac300761d34492819703ca26fc56a82ed0b02073203dc45108b61a4c469403b84ca009c33b862b003e08d42da82df017a3154299803b01e21a445c48cf3007e2bca01dc8d307360052013c01f05be02f418582650c9e14ac11a8c550a6616d4324816502ee01ec0668ac317c21d343b587d7137e13cc27b84d10c2a0bf426a80270c42234a013c8b101e200446798b3f055e1634013803b16f903362da80cf05be09943288433046a1a6462a8533017a114422d88d3118e0f9c3498213051e026c09883550c520c6418084a9081901ee00f82df017a0c2c13285b518aa14cc492847d0efa1b3456180e708a21444469401f84ca31542998d650b6a033c16f82650ca210cc3278235017a31542998649189a2a84262830300f627dc1ac86310436234c00a80110b7e18f4066845b0cbe03a42418bfd141a0ea400f8348846b099462a8533046a09fc132864f18aa14cc1b485571ac90da62da80cf05be099432880bd18aa14cc327827f09ce16cc15b84330632048c1b483eb189a13142d7863111a603a424184a5096a106c3b582ed0b6207321f5c9d9110d0ade2b28d6484ff0adc2da82df017a099462a853304fe0da6228845b1962234a15bc26518aa14cc16f85b50c9208d427381bf00220adc50e813108350ade05e80cf0ca210cc11a864f0abe159c0e0801511a6353415b41c195d2070213fc2651c5e31542998ba70f2a0b7c05e85b504ca38bc32880cf18aa00fc679824704fe297402d427f84ca315416f89a3119e1bc44928197069a0bb2132c2df017a099442882df017a034413288210c9200741b4827f10d50176321805c84b7195c12d4369981a16ac04c80a305be16d4606894704ba2f8c1b4847884ff0b7c05e85b508b6192406888210146026455f87ab10be05cc1e48d7304fe0fac5804695916622fc06888268d0b192444e427f842e09fc11542b78cbe0ada331c61b12cd0f3e189872685cb0c4c56542df85ca0f7c3318c5505be0f3a331c6631a3d19de62a822a8cc702940548849049a2082330c06d073a20d2329cb9b11990b5616e882f05a9191e53988208bbb090c53740cb8792134c18580cb1c1916d6328842f11e216d405e82650bba2082310c58b0029186e38a88fe8bbb034442845b586c631542da84e68887110c41845d1848e220a28ec2471079) (ReplayFast.packedGroup 6 0x1df43a9873101aa220c424891307b6014206ac03f048e0cfc02d832907b6217a006c07b0bca00a41548001001a211c550899501aa23c448f830b0c9e14ac2ad889109a600fc00f840702d62bfc4bf40d5808e179401482a901aa281448f845b001a2a844ca807b1122007c2cb816b19a9035600685e500520aa406a8ae70d890356006897f00f6000442380471542265419b83df08b60c2c1e4843307c219543a688910ab61cbc01f8329138d01ee645807b154224da03dc0470c92179401482a9001a250442b883f002202dc00f8925147a1f2c3bc8df310f5011e2f280290552011c03d800101aa036c32985e500520aa4023807b01b60004090813681b713a400080db003e0f6c2d340db87b621aa06ac5e500520aa4023888f109211c4620407b9542179401482a901aa264a023c5e500520aa4023807b15420356431829306aa243c3488d97184d02e6000851c80f7011c5508992808f011c03d80b90bca00a415486c501aa11cc62040d581aa19ac61f40d594b6212205cc047111d01ee023888f0bca00a41548047051a0f7c2748001188237ec146801f0c5619ac336868b0456266c28c80211b2e02b2023c5e500520aa40008047108a04240bd4047808e01ec5028b29127e179401482a910ae0a4c4928001048e016c1da86f10db223b203dc047000201ec449864e80f700a41ef84470dd2215a023c4e90bca00a41548001066e007c023807b017202a4065c5a70c8d02e619b8001109501ee4358651015210ca023c01f02d6179401482a9124a00fc19b8001140a1b14123847d00b61dfc367804710d60a2c46980658f1a2eaa023c5e500520aa44928001051a1bc4091834d1a561cfc4f44039865208542a5803f03c62f4c0a7817f15ea2da43c48731067e082c1874029801a0004324801d108e192400e8a7c80032a84000400f84d62212000cbdf001e08b400686490bca1a7401480010072004403d80471aba24fc076888f13520ab40328c1d1249011e05b801f157e011c492407b932a264c156806500f602de138801e80f70dcc55f8974808f179432f8597008e0ab44808065140624ca023c00d1282224403d830b0a96116c6bd4039805209dc06a80db040a22f2000c0a5001e00a44928645157e1a7400685e5123e011c4ca8937101e246c44389750a7e060c24583290e12146c3ac872f0eba082c28a851709b613642e380cb046202e405b84cd09fa0004326830d0071032e146801f0cfa0b7414d88a3038a28cc0928480808f00a434e89250bca247c55f800d008e220c448815f10f5011e2f2891f139e007c55f8135124900a6007800d0c921794154801d1122179412082a8801f00342f2800f085e2f7c06586550ab6037c39d829f00ca00a44a788c5117221c41b1840704422302014c00f085e2f7c06581470caa037c39d8047001a0f0c01484cf087e2afc255404780be047402340df828e23dc30381d50051032e00685e50195003e492800f01be0534438415f89160a820a6c00d0682274c55f889104d62f74146888e81bf1924007800d0bca0aa400e889081ab0bbc63080da81971a14154407b93a61b12007c00d0c92179432889d30d0a10c420f80bd0552003c4a0874f11720d04135828d1b79003e2f2800d0d0a0aa400f800f12fe25d4460838b06820a34076400f8bca003434282a9003e0884462834104d60a344308994801b0354550875101aa003c328841f124a007c06f83df19160034065814d00f60e8c04e893f1be6165c6bb407b80f619a442b8c9909f62c2a0a6c01f026b05ac5708dde81970354327852b124a194420f801f01be322c007800d110621ec5708165019618ac33486750456027c14440cb81962464228845b0b02292444740ed957e25f206fc0d513a602f206ac0d5017a00342f282a9001e03b406a8069026a116c068801f01be057c34485970299057e00685e5055203b406a8069026a03444118925003e037c3e587791be6053641086630ac231a209ac273003d037e2c085e5001a0aa407680d500d2003c4928c8b019a280c550866281ab037c09a80ed001a249400f80a9042a281414480d4826b04d415e8117998a045a09ac5e5001a177415441338a32333a076c5e5001a0aa406f805301a202f406f8c8b001e2494502815f0ca103a634c871b113e009a06fc5e5001a0b541544069908a03444b7400f80d2003a066c83101a224c2055c561110d003e2f2800d0552007c34e800f01562a84492864f0ca223c4331852b082e07842cb80d115aa208c41c877504820f2448c825b0d2902ae066869d0bca003415480ab1089033634e85e5001a0aa409b80ab81a223c405e400f8d3a179400682a914fe21ea006c649001a003c32b86690cea004400f8aa10ca2322c492893710f624fc2698df304e226fc13680cd130602ac20388f1041e24cc36283c90c4903364e6809c8157003c3398671001a01a458588b90c9e0ee41628651138223740eb406988561b22007c0ab001e17fc327400f801a003c645887a801f322c00680df019a003c45c8069048e20c2034c0ab001a1abc034400f858a01a400740cd801a03b445c82c5157e033206fc00d13e61c5c3b180e9117102ae0068a370d660b244a288f701be22e405580e9801a1a7422140df8ace33c2055c6b3059223dc14f8649115e00443588a37001a)) (q (ReplayFast.packedGroup 6 0x8a401d886b18aa165c431859310ce09ac2c0803510d201cc31b83df015a1eac2708c3502560dbc295856300b2212442b8321028e1c7412483350996213420c84830066217a011c581007621ac04a88670b26162c4318c1b098a086c3d58021004608ac3178508812b0254055c035081621a204ac581007621ac3fb88630b2e028c0cb80990f5605cc0e481a715260792039c03b10d621b4039845b00c6208404a80cb0156164c05c40cb85ba00d4434863704d60a0432f8deb0a7a2122055c063104221b405580b990ce2804630844e815700d4434886d00e600ec435845b01922d4204ac063104200d4434886d00e600ec435845b18aa16841928b510f6a26ec4eb8b0700f716042c58863098a313431781d280c700d4031886880e700d4434807310ce14d401d886b0c6e00f44268215058a30b462b83f50e7e213c62a87c7073101ce01a8869007a21340ed840a80c7094c424403d806a01ec434403b8076009416e803510d218dc5e0803d00c619fc4528691044e219c42d85810a6a10fc32587bb0ebe01cc049c84d00f709244244073806a21a429a89d1109221b42df861c807701cc337827d0076219c51982170902089c143859b10b604945a34073909200ec433803510d20f7c124884d00cb00a416e8bc1076a0d04099403b909200d4434803b00bb0924426403b90c600ec410805d03e205ac612894b10d9017641285c515260b040fe82ec807700d41298868806b19240008867109200d4435805d007621b400e863d10a201cc03d885d0c9e019443185691c5e2b5c42f882109160f24123884d0a26024c106829b0cca11ea032c03510d619443278001007621b40398649003a214402e88490aca216420f806480f7000401d807300ba28145f4885880e71a7401a886b0c9200ec436801d10a2017442480010c9e1944215856900cb250c323403b80ba00d443588490002193c328803b11e210ac217885d0ad2208432380d11286214201dc03510d6194434c805d000200ec42b8431084e208442e80d100f500ee328884900ba1924032885d1bb22814410803b00e50196000803510d6017434c83df00ca01ee0e0885080cb0f7c000886707520cdc01a886b0cd2212402e853910a61f8c0fb84b301a21d4c4e48821157e217c52f8d250a36057424186b10b72079c0fc817917ae177c1b887af0d1d017601a886b00ba217403286c710da193c2af885713ee218c424800110ce007c0b5807b0d3a0a5c5358bc080f7212402e885d006a21ac327806510da194441080d110a2091c0d4805a80cb27dc431805d10ba00d4435864f0abe215c424800110ce192400e8851003e0d1434e80ca80bb28144fb803510d62124000801f13a6208402e886d15d209344288bc11522097426185db053901764e98821003e27dc01a886b1092192400e8851048e169c02d403580ca218c4fb800110ce212429c806510c6007c2c981f10c92017432786510aca215c595879d006a208457b8dd8806b00044338849003e07c42c9805d0a72019443180350c9e159442b8b2b0f3e1cb43ce89d7075221b401f824d1986214442f8523140a1aa442e405d80ca218c00f88490002219c02e869d0c9e19444788565082e217442b864710be297c1e48329022e049c14d80af0fe20e6202ec00110ce212429c806510c6007c2c981f110da0e1431e85bf10a217c4203879b10be0174410864f048e159402d8d25027d01ce1268850806b0194431800110ce007c2c9884903e219644f784830916217c5d68857006a0fe466c885c80cb00044338849003e0194045886d02d617b43bc87cb09d22194410824d073221444278281037d0196424801f02d60004433854503e21f8c327855f10ae0194410803f00e6066c126817f10a2091c02d83f5185a0a6c00b886c80e7212400088670a8a007c0f886f90df628943cf89cb1156172a032c6510002219c324869d0016376202ec3f10002235c5ff869c80772084424800114e6025401d405184e607cc2c9868915f21f3429b875f0bea184a023c58b0dca1dec2ce40398a8621ea014c2010a22303434883030cd600a403982d7008e00e40148201181a1a44335866d0a22072c03e809f0562079201cc039040230343488303005201cc16b866b0a22000402381cb0721011e52a8850807308046068691060600a403982d70cd619b443a81cb133500a61008c0d0d2219ac2868510801b233c12388908003014420380390002179401482a900a22a8441e8a05123e011c006807b10460e2c00f4051800200e4416807b066e011c2f2883900a201941ef84330caa15842ad805d10790196000803914e1014601c800109be00e400088231072011c006865900f6249453686d5088a209a01cc5e500520aa405586c5015201442f28029055202ac3628a0500f601944928531001a000442f848b197e171c424885310be00e432340ab924a011c032800d00a2196403d845b003e165c51c4065924a01ec19b85e500520aa400080ab154202e44ba8a0510c60a2c0328d648173179401482a91542003402380510c92218c41f8011016e02a41b9891e815702e4055864e81732a8405c88c480a3179401482a900a223c436240518c9e179401482a9000215840288887095e0f6c431405180f60c2c2ad852b008e179401482a9003e101c2cb8ad50eea) (ReplayFast.packedGroup 6 0x2441180d7111e09cc22d86890f8a1f2c3e689c90ef21d7c028887b11ce28ac2b288e104ce221c57c80110bda134c1d3865f02ca05bc0b48bab04560cac545820d0f51035e049888100ce21d406888230c92007400480db0002007c06a82d7013e0a5a033c093003e000406a80670012194432780d7111e2ba4548825d05962b1c077829706aa266c2cf85790aee228435883fb1c5e0ffc675856904322d22077c46109762d5c4cd40d78c9203540338009037e004432f801f04e2024c440864f0a56037c000888b01ba1f343e7875f0ee2035c22d8b13110638bc43d86cb14822caa06bc0d5003e037c3248067001206fc0088093110203743e6875f0f8a1d4c386865f04e2193c29586510002222c3f38877080e10bc2158883104621ec1e4800f07a205040f58c3705de17c42fc88711a7e0a7c1d683a5041e1b6c12c82570ae2042c21d874080cf024c44080d501ae306c4438219045605540ad81650c92019c0088665003e037c000888b0fce21dc078864f0a561d9c5b7830b0af61dd43be877911061f4c39886cd0f3e101c67083e517f22d7c1d486170b8616f45578ab703ea15aa06bc0ef01ae03bc01a801e81df0354115821b01db1e3c053c0a7001d019e06a8a970042019c3c7809b8136003a033c0d5152e085c03a8093176a055c076888f146619bc03340ed8126220406a8a9702ca306c443801f01be0004445865901e2193c3b3800b0af6101c44140df8002222c2c085930b1e223c44380250d21035606a833a80870854282804281b72234068869d10450356055887501a22982028c88d0002222c00588870752116c00f859301a2234459588230a560e0402840d388b61a22065c2dd018301d453340bf89f6003a021c043083902e609d800e814707c432c85930d52028c4f740ad83161492055c28b001d028e29c85bf0c7a1f143e689c90ebe178c2fb40a18142003a04ac46b001d02360f885930119020e0ee823680b30a640074009801e002402c889080530504007400d850e00a2004cadb134e033c0048095132a2444484864f11e200344b889431352020c00740958012269c00f88910002268c0b584070ca223c44bf842b12e215ec4a04009819e00244888908812702a40074009934e007c44880011346003c1458703132a05ac2c780a912e200044d1864f001226a4005887d0125002633e8cb10012114466a89408127157c4a0408d8aa22caa041c00113460854145809f013608ac3818c8102ca26540aa8d9f13fa0a6c05b865f1a1a15fc59a894080f70f6c0074075813e003a031c19b00ea0ec202cc2530d7500d6010817c801f003c42e803510d221240528404807b09cc316402387a628fa007c03510d2020c0318821001e213c011803510d2024c13b82170572367c52b89590132063c0c680bf1546050c0e181ad07d9003e01a8869081600d44348083007a213401a8869001e18d431c886d0a0a217a007c03510d2003c424854f011a0164435845b0cbe37ac5a7826b04e201ea046c03510d2024c01a886908160234436803510d2020c01a8869001e02ac2828849012a217c2a787b51645023602c886b006a21a400780d30c6a214404687d70fb2275c4f28399007a21346278b1f10c5023601a88690126008c01a8869042a21241298821011a217c553809901460b9a046c03510d2085402c800f01a6214431a886b0046214c3f1814712b221242a7864b0f6a275c1cc849118aa023417540ab828e139a04ac05910d6003c4eb8399109e09dc15f8224812315040e7400f9092219c01a8869049e094c1248851104221341a0802300b208544ac820502862d9400782b900c209ac0488c55053e0264051803510d221b431a805910d6196410a80230cf60c140c688a90b72173c34f81af0fae058c4eb8175147a218a048c21501822fcc04c80a30cf5003e011821512b208140a18b6500b22e0439d800f05d501962c08ac880bb275c5128cad0b2e34da02cc03510d2024c02c803510d22124127825310a2208415c80ee80b300d443480591bda2f0202cc03510d2024c02c885100ba219c01183df0122019202ec05910a2213c05580ad109200d44348863012a21b431a83df01722c24232805d052902e605580ad109200d44348863012a21b431a867d07be1a4c348846109320e5c02ec16b0362215c02e83b50036146450940ad804a19fc452822708c2216a055c8490046025401e884d10da02ac431809189ba00941da831b01222672055c03510d218d42a7864b0f661f4c55b82af0f6a2894426802310a61f8c4ab82510ab2133403882531066208204ac6690d26089c011867d006a21a404a846109322efc049409587be00d44348479087e274404940839bda2142039c48508a5008e011885100b300d4373403b8f6a26ec3d98753085a01ba019c2750e2613fa011c03510d200ec43580ab0066218c3fb80230a7614d4065885710ce114422d88e4804700d4434803b10d601cc01180ab0066218c3fb826b01062a02019c0590156008c01d886b00e6196401a88690c6e14bc5a78147091a09ac1388033109e21fc43340598156008c01d886b00e6196401a88690c6e31543fb88630a5e2d3c0a381e510ce00ce2df86370c960d4c3dd829f0ebe317c1754023806a21a401980230132102a019c03510d2028c20540238046)))) (q (q (q (ReplayFast.packedGroup 6 0x18041784025804a01942ae802700021e845e78341086a0d2c1a883c100890096032821f0205008e01180250109040e55481030aba179469986970d260c542d2890f0c4e18a432b83ef0e7a148420885b918ce0d0c1ae85491335019604980650cda044c5c440d9842e044c34b406581b21d2400080bd020235141e68b0b0616151c31a8c3b0f6a26ec512806501fa1e92080c5a501ff085c108869681fb11441c940f98aba33c2077c0d101262042074c903004e241a027c04f001d037e31a8ab70a92163c0f882af047a16b2051c161014502ce0498168801306fc0e2800880b30f4c16183228093069437f8c2e806f001c6904025823e082a003c025000e27da012c02504d6001c5e08281120e197c01b88f3166a2b8c47d8b13085500de15488ff004a09ac1a34025800e339400f8dbf055200041eb82151756009447f803509ca05640aa8be510ea363c59a854511e600fc4e5830b0efa1cc4366833f1b420c9c1e385290636079c0e38801041d00961eb8bab02ea029c6a94007804a33946df800701c205c2012c025000f38bc003402591f60f241358025003e0aa402c89070b26348c06940258556001e012800710e900960248ce5003e0f7c000803710ea05c410a8ae5045609ac012890701be116c1b0879c814707dc19e81f4806f36fc4254007809200940248ce5003e36fc15489070b26101c12388b303c6306c0ba826b006e001a012c025178219fc11388a502262dd2024c04911e6007c15488ff0b1e0c2c56a8c210efa23ec366840707d2002c2288907178232c2024c65110ea0f5c4798049082e23ec1948ce5007e007c00080ef055216fc29b8129027e0c2c3cd88ff0be216042c98907004a03a2024c3d7003e0aa44798dbf07be23bc3fa8345014610cc47f890700b22b945d54037806e007c3e5874b0f8a27243a982a911e614dc43a806b0ca2105c47d8a7907920ca41cf83f71272043c0d940078002081c06782a911de2a0401b88f3025e00fc4fb81710ca208545d5841711f629e40f18bd30792001c0c48049050203e407e80ff0cbe1a1c22e80b30e52330c1d080890996075c03740b386521d4c4e489390165032622d80c91641003e080800e844311bc007404f809e003a07bc0f7001d03f607e800e81f303e400740ff81fe003a07dc0fb001d04f609e800e827304e4007421f88ea003a10dc27b001d085e149800e842311dc00740eb81d6003a107c69905b1083634c82da84171a6425442018d3217820fcc6990955002635c800883ef1ac400441f58d6a00220f0c6b30011076e35b800883af127c00441d5859200220e9c2c70011073e1698008839b0afc00441cb858a00220e4c5d50011071e3558008838b0b3400441c38ce600220e0c671001106fe33a80088167190c05941b3980a10f209fc63f027d06be10f8b3c835b108c32d412584fa04920d4c67f0365069e29687608343161417041998a9e18720a1c0010285051633381448327151444c40418a8a01020c5c635163d060e0008b8682070004081417b803e0a120abc46102ad05e60008c9682e3090c5b341278aa6049a0b7c91f02d3204447c41638a6e2caa0b0c49b0011057e42180011081057610a8ccd0e7e08e20abc66d171102a600f896c813f0b7400780a9013e186a054c0a912cd054e0b584d7034208440b38153033206e20a7c45b0cbe09c4274893d024e32aa016c02d001d053665a8d9e8287116c00781431349052e482807b093905162c48d908287050c149889482870a4c63e8b86828320f42a28840827700fc42141318262003a09ac6f10a0e1a6a099c3c11b0d04be481855111e504ae1388010824f19e4000893d0a96264208ec463001d044e233800e82230a343178305004208aa05fc093017901a60348906804f009c33680be821706840d1868c812f08dc11c818f0221009e0138009012e0d5c0138009012e042c28180590d2d042e33580e981e21a3a04bc09701b3166c33589b6812f000404b8c97086e0f3205cc4d50b1213c204bc09701720e4a04bc02700120364074809681eb16941ce80130402168c0be83b481d31694129899a81b3051c2d2828d0de204bc124899a804f19a40138b890216118405c407790ea03444404027804e29240858077017319f424c4077804e11845244027804e042c33485a501b202e408e8b75093601da06cc0270cd2000406c8c9681731694013810b0cd2091405c80d98936118403bc4c900ee0b3a05cc013073a01b43cb4027821600042f28027093602e42d28be7192e093c4cd40b9804e12ec52440278cd2009c26086b10bfa2922013c10b0cfa03a401386b70bb20362013c10b01720184013811d01b2132a013c0b9021619f401380d1026e0514074c4cb11b21262013c0b90216009c212814506f2132a013c10b004e03a405e40278172018408585a5004e236406cc0d9001d02e60858669017202f44c58469096e109426585a50226052c07a844707aa009a05cc10b0cfa02e423084988173049c06881370172132a093c6690216047416784ca823b11842368b74819b033447941178bd223ea085c59b149203c6238800e81bf23cc06f890681df07bc15a890281bf023448140db920a035e36e887480cf2234000888a80a3024c44080d5003e037c000888b0c921f9c43b806710ea007406880db11a2) (ReplayFast.packedGroup 6 0x2660df81d28107001c04680e3013203740b5813d01061bdc4d0413d81560b742f281910461037604c800700ea0372091c04914e10376055812281330234003807501c60394055819100b6091c0af88450b1e37cc04c877900221f2c06e40f385da03cc17a40e380ea001c146819101c608cc095c00700ea038c14681238322045611a882281e704f409540e3800e0a340c8807500fa034609080e4813306fc0e6821b03a607d417782ed022a288a044c6910306044c0bc40838b2e040a039c1850ddd0146188860e8093116c0794039852a083a003c007019e299c09380d1000f001c672807500a60b52017c09b03ad00263af8192800f001c068822e800f001c53780a5000f082c0178123011a05a40478007045e032c10981ef02d600e4034881b124e269400080150a8a163c1a2893f11ce21540d3877f0efa1de42dc85bb0b821c7c3b8879f0012064c0fd82d100220e9c17482a50ad60a7c0398170800f05a4047808d1c020004003801f002a0b54120816b048500f64658001119100be11780cb01ca014411780cb011a05a404781e303de05ac01c8069134a1fe40008099002a081c2c78345127e239c0d388550b721dfc3bc87070f3e064c1d0800905a206f40dc804b033a00bc0e781e903121f22017c06f005e0222004c2150e6e020c0044039811a014411780cb03c605ac0f78169011e116c2cb8273007a1f443e587cd0e0e1de43af81b9097213d401c815f0fbe04bc0a0804101c6059c05c81d1009100e6046808f08b600f43e6875f0b2e1f2c3bc84b9048a05ac13981ef0fa21c1c0dc819d09ea00240088039102e053c0718015158a370a071c16b04e6165c0f7845b007a1f4438381b9033e068c3e587790f8a054c25c87cd0ebe1f3c2a280e2807302340b5808f0cbe0d9c139859703de116c01e87d10e0e06e40cf81a30f961de43e2815309ea12e43e6875f0f9e0004473801500721fec071c16d03f601042e687930f221e6435e855909fa038c24486ec801308540df81c5001209a45c0844a848b16e40e48041002901460b4808f011a08bc0658a4705aa084c000805102d600541208243868a233445c845b007a356c473422f806e036a0e1c0f10385086634882270aee0a720e0c02701e2071c26589ab05390306324808d0a822cc2047c0c103820862027c08f009d08a6129888e843308a410c80c1045e092c438823b81aa064211bc415110508d6125887084630924002422f8432094c114c229018201d40c08826845329841248218843f09dc0df8e268433024c06082190156064402d42198432023410f8225911a01d45bf421f817a00040288075080e0054328842b02d6091c41c857b106108660608c550432007c0c888ca8433007c10982471119084e00f8ade842326ec5128b10841f0e5c4cd40c18182082e43a80cb01cb014444640c1818203920fec075026d039609381fd049a02340b5807501ca057c4788651106e10ac20b88310af617a20fec0c103c7049c03a801f01c9034606880b2826f04dc42241d7814e20d2019c9d700661a22093c037120900ce4eb8a251a721a0422683110cba197c0194039811a049c01c888a81f3157407c837f00d901ee1de855d00f626120e9c1cd03c1071e078839283832ba40788b88824b19bc5198125090103de27c850701ed04e609c82ef05ea075447b408d811a2d520d5c65908aa121c03c409f8a6a16fc5a887b70f150236046809f132106460e5815c826313e4098813d08361b0207bc2ed05de07f438b409f84a6221a046c001003e023420380750ca2193c21585690322027c5d58be5004214643d1409f80ea0fac41e408d8126027c47f80ab01ee264c000898f003e221c59689670c9e023449b80750abe38bc41e80e113b1023622d801f0e6a02320c8c09f015623fa07bc1c10322027c47f828d0002263c00f822b00ea35940aa815b110e07c40e38113042203dc07d8d4505de0bd433581ab072a076434888e30b0215dc0eb8a9f03a5075e0fb86510c660fec41d41d3853e199410688eb0ca22f4c11d83fd1829071e04f88ff051a221c0498075107a19f451987e1026204f40378247118a0b040ae4191813e23fc146867d003e01d40c8802901e228cc10941c38136132c353800e838308646b24191800211a421181a880f31ecc3e987bd0ee2041c03c406d839204ac0368190836731b459889910a8624f20c8c1c903c106060e580ab02b905c65c0897c80b3103c02c41618822060422080228297024c22f413f81a22042099cc55026904be00085e502be03444824129805204a2095c1d503a601ba094c0ab05e9047e32c89b2821f21143a2883c820714bc11741018a9201743da8dd480f701d403d4095810a0404533407b8002025403b8843010a299c03d805a80ef00040818077111a0214080410380020934129814a8203094c43880d5026903d61c380858492092c411406d8c4e070c0e0873d0a41019609589a4808b009457481c903c207dc0ea81d3039623dc0378045171226dc21f859b073a1cf40368013060a064429440458b4a0eec3064025851a009433681130d2500960228025112a04040364045912a04040094025804a2254080839c804b01942ae800106d60c1418082ff0f820d7c012894d126a175c0c885d70aba0d0407a8133129e0114037834f0262)) (q (ReplayFast.packedGroup 6 0x154271807d007e066c0bf85290b72086401e865702ba32dc460405581c233fa028c045000e0074093804b00ea004c00180e503e202340b580050b1e24fc45c8929140a0ed45f2803480970114003801d024e004c00180e503e202340b580050b1e179405e8929068a24fc45c828d0ca20ed4271815d004200f40be818d17e614a420183328027001c00e812701ca01d412380128093001449f8025800e007409380030bca00a40788217038e231c349866b004a0a72022c093008900964d58024808b001449e80030bca06cc40b8923000e0074093808d0b1e25b402286590016039404581f1139615b43ba877d0ef21f4c39887cb0f3e00a42c886810d0601045f8845108ae0e841d685b919960e3c28087250092012c4658abd17dd012e32082b316490126003808d09061254263897b065e106409d89c6808b25b40028007003a049c00185e5134a0114072856d051a01244658bab02ba1464010803d157a1f02024c003011a001449e8007068a007409385e5045a2dfc015c02b024a0462022c08d000a24f44b6830b000617940d98923000e0074093858f0b7e134c56a87750efa1de44e486cd0f3e352c696817f01ca07c445b85f311960e946cf8011028a36841f483cb00ad00f600185e5000e08640f3866b040100ae146814702320bd41ca81d9041900160038003011a00ac00280e5011623f2002c817000e0074093800500060234072808b002e0044112814d00b500ae049802b0006001c002801d024e0234072808b00ea2cd401e8045100a005c0088a99014e05f45f28120808b001c00e81270156000c04685450cb2163c6488120807b001c00188370bce20e2015c093000600140038659011a163c4b686a90f961de44468545195a187c5e34025871a070a002c00700060014072808d01161dba009c07d108900160468003000e007409380050b1e2694072808b03e201d4421824700b60ed428c8bef02222f940c681590662367c294829f002216e433280410872204c3ce40058a8a0392001c0050026024c0014005800a0094067801301290096000899707be004c00280cf00ed001604680250b2e00ac03a882302d615240038635000a20c40138764800b00140098049007a02f4210807a807b004c02480050aba0ef4015808d00ea208c2a4882d004a001c31a86590202192c228845708ba1ecc3da831d0fa6289424184930b9100160468075104605ac01280070056012416e867d0026043c1358249026a0012015c00115bd009e1858a2f0c9500960128365004a004c01380cf0129009e00981fc804b004c003814b01d204ac013899f080e004c0138157051a001c01480f102522e241ca866b03f20702009c03d06ca004c012803d01261d5a012c7650027001c0098659011a165c01e863507be116c5a786a908be0404295852f0f8a1f4c01280ab0c6a01d404d80a71046092c00281af0f1d009600383df08be035a009c0bf000e014400980250055004e009802b809608a401e4013807a023429780070c6a134c025864b0f66272401587b5008e28944dd87bb00a2052c0098165076a092c022401397f23014053809b0a5e134c055810305ca02e42c0869101b21a5c07f80fd090219ac07d8b7707c623a400986f10d1a188c08580730f71014601e804b019e299a025c049015601d442281091712089c4db81131c2d0126003807503bd00f601e80490cfa024c00a404984c602fa01ec001132e019c00380490cb202342cb80010d520e2c3e5893d0e961de46f98c930aba25ec198804b007a01365d48bee8097019c03a824702bd0126003801d0d7e04ac1468183000202243358d50808f11642cc8050808b233410b8004800f012400382530095001e02a804b0092001c022801f008e023c046804d003e205c49182dd00ba091c02d8ccd03ba087c008865f132e15142c5845b0d5201943e587830ef232240b383cf178d017600f81cb09390156022801f133e0174003404b811e001c02380e5008a023402e80c11116162c02a809318aa026c05385330fc901260478047008a001c04680490096162c03a82130a92092402d80c50245012e022821300960122036c30b075d01260478047008a084c003808d00ba0304445858b0eca012431d805b01920312032ca2505ee00ca02ecc55032e03ca023c0e3008a001c62a853311a5011604980dd008e0234047804500ca092412985450b1e001c02d8075106e031402440478126011a026c2471196072c65a8ccc808f01140478065011a19f406e81f10a8a163c0b58083000e02f422d805d0f3a1a0c4538041048a0e9c04c801104e2197c1cc80470e0a1f443e584d50e0e1de40dc816d033e01342e687210da5019600380ab0322016c03a80dd01c62e6a022c04501ba012e003824905ba02ac0c88004808b0374003807502be0114055819104c10116022800701060004046808f01ba265c0e480990022197c33e800100ca165c0b58143029e1a1c2ae80f90fa207ac47b820503fe1c1c0de81d500da012c0ed83b70236284430480ab0712003a022c083000e023c0958ae9136e0a34022821903c207dc2db899f04c60754328816f0826129a095c9a50002268206ec007011e023409580e5111e165c06e80c100aa0cea064c049019218ec441887103962e0206ec0d5047621c412581391045) (ReplayFast.packedGroup 6 0x1ecc3e98635023e11440148003053e253c592821d00e20efc0278555046e131a00bc08500b5004e04682f70006001c38787110de6153426a858318e616f42ba801902a10036001888f01e20032007c4bf0292025a006cc5502ae00e434b400b98aa007c2998a4a801300740934005800e001432c80e50c6a0234001845b001221dc3f380751046002c43d808510e200340078b4f0c96161c2ca87b300f21f4c24588830662004c00b400f800e003c6438882801f02340038635001621ec0018331002e003c009401786120d62009c26f0ffa0eaa007c0070cb202343eb89bb13ae1aa427680e6801b1f9c43b845b000e196431a808d09a614bc5a7864b0b0e16543d981ab00f2272424782f9125e14542e3817f0ad61864666400b8616205461d4009800e117c43a40059116000c006888e8007000c1ef800f014229c2001c08d001605ac0018007000a179406086350b1e01d40078837004e0022007c00504a6002a004c075000e000c2f2808d0b1e00140608009002e18d40058dd50f761d7c0118683020205ac3da8a2506ee059c17b87bf0dfa022c0f8883708ae004c2ac86f50e86061c031400b800e002400180050bca030431a808d00160a0c19d400b812601d400580070012196400180050bca030431a808d0b1e005c43b87e701aa2204411818b023e2a5401487b30f6a1eec22b845d04e21d4c3e989bb144a1d7c439800f00460084441801b05d607ac1ca85f917e214043918743065a0ec45978071015e02d4037823f10e1008600380030bca02342c780050182002400b800b110218d40c587b5095a0c1c512800f0cb22a5413888730052035443d8415066200846cf82b914ae031c0c782eb00de020415d402180ea0454002401b853e22f410e86a100e2155200bc6590c6a2d3c05e400f800e002432c80050c6a02340018a95036a027a005c005019621d2004c003000e001431a808d0016005c0b58253011606c40078009026e006c082400998760ea400487ba802f002c01080170a3d0086007800b066e000c00380050bca030431a808d0c92163c146802502ae192c3da802113762894271856d162222042b9846913361a5c0d480590e7206b419980ad0401009603a800f00160cdc0018007000a17940608635011a19242c78c3b07521eec010875f0bde16e42b6808510e20ed455e80348047000c00380050bca0304023808c80431eec3af87b5144a1ecc4e48003000e00142f280c1011a163c19c400f800e052c00580171a41002e002800b004a003c1298136801f003c04680050006001c012808b001618d400d893f00262334021883312fa018402f81050076375200dc0050c92000c2f28007051a04640158bab003600f4010838302f9003e0028a67000e052c6908007029602340028003004a022c00988b3001e23ec10a890702d618d42c78dd50f661ed43dd8753144a1d7c2ce804109a216e45e0822b1ba6055445d8528801f0854553818d1ba5002e0018007011a0094045800b008a00c440d8927127e25f40078331017a10444ef802308920582018c0050092012c12980308097004c005808d0006001c04588b90fda22d4460800f078a22fa024c00b009208541da80a5004205f40aa8aa71012258c48a800e8093004c3f688b5001e06da022c0250016023400180070116052c48388ef0fea23cc47d800f02d2008c3368160804b223c0228003000e00142f280c10c6a02342c7802510f621c41da81650a3200843c7815b02aa01d432581030a4e1ecc5f287d302b20cc414f837a808b011444740478b8607b2022c00500ea0094125807c804b001c0a58874802f000c0038005011a163c31a8c3b04221ed2009c2490009002e04680050006001c045816b0bca030431a858f09162c8429387b30f6a1eec1ae87530fa628943af85c314ca002c2ce400f800607c4046816b000e00142f280c10c6a163c11e8dd50f661efc3da87bb0fa61c1c51280470ebe037c0b3849309ee0d6c0cc819306261c042e181a50375002e453861f07e604345cc4005811a000c2f28007003a049c02280e502d6004c32c800b080e23c405e8029015604a4177839503b2082403f8087000a15fc1cd827108a2004400784cb01d607e2002c007003a049c022800b011a0394001801301160014203858f0a8a00a405582ef053e04a4199865903e21fec49980170c7e004421c8a9907ea029c04d85b905c60c14294400b800e0074093800b00b6004c003865900060234072854500920ea464f8271002209ac00e8127011600945d54049800e0074093800b01ca000c0468013011600143fd88b9002e004454c80259b3e00840c6817c8017024c04680e50006004c012800b0ed90096003808d01ca000c2a280130cb219f40b580050b1e24c404e86a908521f2c3668779191e32b2009c003011a03942a281f102d601140258013080e01d43288137084602f4024803f13961dfc37e819b02fe0094466821517a50096025802480930124025c003011a03942a281f102d6001c00e81270b1e004c025807500a20ea40c9879b0f4e1e743cf87d30dfa2894396850f00aa2114466803f1216066c0bf8ccd1b3e0a7c4a78011177601c40588ab7055e21e202ac08d01ca000c00383a903261e9c37e879b0fa6011400e812700ea15140f8816b000a17941468a050666))) (q (q (ReplayFast.packedGroup 5 0x1d400b8a67042a02ac115800b800e026c053801b0015007624b8b2e802f01d400b84b08037094c3e140198f0e2412002c00517dd005e5a0805b01ea092453b4003898a000a009c9430005003e1118002801b27dc001400b9872000a003cc1b000500160ba8003800a02cc003800300160032003c007012600143ab400d800a000c05440078eca001600383df08be003c43a800318aa04c40078005046a0032007c00d04a6001600383df08be003c0028874801f003400383df08be1b74002c00f000a000c03a8845076a251c0bb8aaa801f298400383df08be003c02d88b2801f0924006c003003e000c00383df08be049c00289a5001a0ed40b98bee801b232c006824701c900360018212800b000c00f800707be117c06d807500260014129800d000e18d404680051baa1ecc3e9865908b61ef43b881070f6a26ec17d89d71392152408f85950b0e11fc1ef845f0fbe0a8c03683af112e140403c84eb0dd61d0c24582f91072003c10a801700e2253c4ee8ccd156a063a00bc3b30259003e00780048027000c62a853317dd0016003865907be003404680e5000a18d423f400f801a001c31a808d0cb2116c2a48deb04d611fc1ef845f04610036001800d012602a4001801f000e024c22f800d024e000c009800d01ca003403a8843048e232c001817b002e00340088923000e196433e809308be049c014800318aa0234099899f0eee151434080330f961e743a587790032329449e800f044204741e6856f011a1d2c3bc854502ce05b440b892316ee32243618311147613fa00bc451001a004433e80070126117c0938029000631540468133133e1ddc2a280170e8e1dd43cd8019001e364c49e4019811a151400385bf0bda17c40f5819505d60a7c14840178006001c049845f001a049c099899f08a200443e98019001e005a00cc7d313920854003808d17622b046a5400f801e2f945f7400f842a00a462a800f082a253c0278768802f023400680070126117c09380030266267c2a2867d0eee0854421802918aa24f42b6830b007e005c644872b0f96271c5058327009a02ec5d8897b053e12fa00bc9bb144a0a9a009c01f18aa269420087f308110036006801304a61d92009c093110200360068013000d0036006800318aa092407b805a801b001c00680138006024c22f8202801b000c014800d03ca222a006c0750052000c003800d0cb2005c046858b0a8200b431a809308be062c08f8a950f661ed43dd845708ba1f4c51280910ebe004c13a8255055e21ec00c82eb03d617c42df802d05d6106c10a84bf04722f9406180ec80331f9c046858b0a82001c0c587b51376) (ReplayFast.packedGroup 3 0x4fc0af81f302d209cc2c980d30f9a1d7c008816301990046000809302d2001c002813f02be0024139859301a61f2c3a58843161a0f2471781168013001c10980ef0009001e0008a66800b000401b8a671209000e0008a67001100060008181000d000603a8007000a000432780130156005a000c007000a000432483f501ca004405b8093001a19f40038215000601ac00a400780ea001c02d4019801a0db40514007803202ac072809b000e091c2be401980ea03d2005c7530e6600746854005801600140688842802f001c469400b815603d40058baa801b003400d809312da006400b801b000b02ac0028baa8037)) (q (ReplayFast.packedGroup 2 0xaac06688230f0a06840098117178a0ca43ff800f1052197c1cc8c9f0f8a0e94005400f8002026c002802f0026000c0088007012605a409781bf001e00641ee40138022001c0028093027e101c42140118002024c009801100d1004e0008005012604fc02986950482208a008c001001a001400480070126) (ReplayFast.packedGroup 1 0xea00040068003000a001c0048011012605a409f882d1086057c09b81f304e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h14 h28 h44 h58 h64 h74 h84 h90 h122 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1222,Z2203,Z2895⟩,⟨⟨(R u71 Z366 71),(R Z3990 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1532 90),Z2381,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z702,Z4074,Z702,Z702⟩,(R u101 (R u65 Z1698 65) 101),Z2586,Z3524⟩,⟨⟨Z924,Z4147,Z924,Z924⟩,(R u101 Z1935 101),Z2753,Z3784⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3939 u14 14),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u121 Z1277 121),Z2260,(R u57 Z2927 57)⟩,⟨⟨(R u74 Z479 74),Z4008,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1554,Z2420,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z751 71),Z4096,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1760,(R Z2641 u123 123),Z3620⟩,⟨⟨Z1028,Z4163,Z1028,Z1028⟩,Z2011,Z2788,Z3829⟩⟩,⟨⟨⟨Z163,Z3956,Z163,Z163⟩,(R u28 Z1399 28),(R u101 Z2307 101),(R u57 Z3012 57)⟩,⟨⟨Z529,Z4042,Z529,Z529⟩,Z1584,Z2472,Z3324⟩,⟨⟨Z800,Z4113,Z800,Z800⟩,(R Z1843 u44 44),Z2658,Z3689⟩,⟨Z1109,Z2056,Z2813,Z3866⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3973 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1495,Z2358,(R u57 Z3116 57)⟩,⟨⟨Z599,Z4058,Z599,Z599⟩,(R u28 Z1611 28),(R u121 Z2523 121),Z3427⟩,⟨⟨(R u65 Z854 65),Z4131,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u101 Z1891 101),Z2684,Z3746⟩,⟨(R u71 Z1171 71),(R (R Z2138 u44 44) u58 58),Z2856,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1231 u84 84),(R Z2220 u123 123),(R Z2906 u128 128)⟩,⟨⟨Z386,(R Z3994 u84 84),Z386,Z386⟩,(R u90 Z1537 90),Z2386,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z714 7),Z4078,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1723,(R Z2592 u122 122),Z3577⟩,⟨⟨Z954,Z4151,Z954,Z954⟩,(R u101 Z1939 101),Z2760,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3944,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u90 (R u74 Z1331 74) 90),Z2265,(R u121 Z2940 121)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4013,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1560,Z2432,Z3251⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,Z1773,(R Z2646 u123 123),Z3652⟩,⟨⟨Z1054,Z4167,Z1054,Z1054⟩,Z2028,Z2795,Z3833⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z3960 u14 14) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,(R u28 Z1403 28),(R u101 Z2316 101),Z3052⟩,⟨⟨Z540,Z4046,Z540,Z540⟩,Z1589,(R Z2484 u128 128),Z3333⟩,⟨⟨Z804,Z4117,Z804,Z804⟩,Z1863,Z2662,Z3708⟩,⟨Z1124,(R u57 Z2067 57),Z2829,Z3875⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3977 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1499,Z2367,(R u121 Z3132 121)⟩,⟨⟨Z631,Z4062,Z631,Z631⟩,(R Z1630 u64 64),Z2541,Z3469⟩,⟨⟨Z871,Z4135,Z871,Z871⟩,(R u101 Z1898 101),(R Z2696 u84 84),Z3758⟩,⟨Z1177,(R (R (R Z2143 u10 10) u44 44) u58 58),Z2863,(R Z3900 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1253 57),Z2251,(R Z2911 u128 128)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z3998 u84 84),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1541,Z2394,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4085,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1729,Z2615,Z3602⟩,⟨⟨(R Z964 u84 84),Z4155,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u37 (R u7 Z1962 7) 37),Z2767,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3948,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1367,Z2269,(R u121 Z2944 121)⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,Z1569,Z2450,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z787,Z4105,Z787,Z787⟩,Z1799,Z2650,Z3658⟩,⟨(R Z1075 u69 69),Z2033,Z2801,Z3854⟩⟩,⟨⟨⟨Z288,(R Z3965 u14 14),Z288,Z288⟩,(R u28 Z1413 28),Z2329,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u28 Z552 28),Z4050,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1595,Z2488,Z3352⟩,⟨⟨(R u1 Z817 1),Z4123,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1868,Z2666,Z3715⟩,⟨(R u7 Z1145 7),(R u57 Z2080 57),Z2834,Z3879⟩⟩,⟨⟨⟨Z334,(R Z3982 u84 84),Z334,Z334⟩,Z1509,Z2371,(R u121 Z3142 121)⟩,⟨⟨(R Z651 u69 69),Z4066,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1656 u128 128),(R Z2563 u58 58),Z3483⟩,⟨⟨(R Z885 u26 26),Z4139,(R Z885 u26 26),(R Z885 u26 26)⟩,Z1905,(R u37 Z2712 37),Z3762⟩,⟨Z1195,Z2170,(R Z2881 u64 64),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 (R u90 Z1270 90) 121),Z2256,(R u57 Z2922 57)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4004,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u90 Z1545 90),Z2408,Z3211⟩,⟨⟨(R u71 Z745 71),Z4090,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1753,Z2621,Z3614⟩,⟨⟨Z977,Z4159,Z977,Z977⟩,(R u101 (R u71 Z1988 71) 101),Z2772,Z3825⟩⟩,⟨⟨⟨Z157,Z3952,Z157,Z157⟩,(R (R Z1390 u92 92) u123 123),(R u37 Z2284 37),(R u57 Z3002 57)⟩,⟨⟨Z512,Z4038,Z512,Z512⟩,Z1580,(R (R Z2461 u44 44) u64 64),(R Z3263 u123 123)⟩,⟨⟨Z796,Z4109,Z796,Z796⟩,Z1819,Z2654,Z3665⟩,⟨Z1098,Z2051,Z2806,Z3861⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3969 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1470,Z2340,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z576 74),Z4054,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1603,(R u57 Z2499 57),Z3385⟩,⟨⟨(R u65 Z845 65),Z4127,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u37 Z1880 37),Z2676,Z3721⟩,⟨(R u71 Z1163 71),(R u121 Z2106 121),Z2841,Z3883⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z3986 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1528,Z2377,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z690 74),Z4070,(R u74 Z690 74),(R u74 Z690 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2568,Z3509⟩,⟨⟨(R u90 Z908 90),Z4143,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u37 Z1912 37),(R u101 Z2732 101),Z3778⟩,⟨Z1201,(R Z2195 u44 44),(R Z2885 u64 64),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1223,Z2205,Z2897⟩,⟨⟨(R u71 Z368 71),(R Z3991 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 Z1533 90),Z2382,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z705,Z4075,Z705,Z705⟩,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3528⟩,⟨⟨Z926,Z4148,Z926,Z926⟩,(R u101 Z1936 101),Z2754,Z3786⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3940 u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u121 Z1279 121),Z2261,(R u57 Z2928 57)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4009,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1555,Z2424,(R Z3235 u64 64)⟩,⟨⟨Z758,Z4097,Z758,Z758⟩,Z1761,(R Z2642 u123 123),Z3644⟩,⟨⟨Z1032,Z4164,Z1032,Z1032⟩,Z2022,Z2790,Z3830⟩⟩,⟨⟨⟨Z185,Z3957,Z185,Z185⟩,(R u28 Z1400 28),(R u101 Z2310 101),(R u57 Z3013 57)⟩,⟨⟨Z531,Z4043,Z531,Z531⟩,Z1585,Z2474,Z3327⟩,⟨⟨Z801,Z4114,Z801,Z801⟩,(R Z1844 u44 44),Z2659,Z3690⟩,⟨Z1111,Z2057,Z2815,Z3868⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z3974 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1496,Z2359,(R u57 Z3117 57)⟩,⟨⟨Z618,Z4059,Z618,Z618⟩,(R u28 Z1612 28),(R u121 Z2525 121),Z3433⟩,⟨⟨Z859,Z4132,Z859,Z859⟩,(R u101 Z1892 101),Z2685,Z3752⟩,⟨(R u71 Z1172 71),(R (R (R Z2140 u10 10) u44 44) u58 58),Z2858,(R Z3897 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1234 u84 84),(R Z2221 u123 123),(R Z2907 u128 128)⟩,⟨⟨Z387,(R Z3995 u84 84),Z387,Z387⟩,(R u90 Z1538 90),Z2388,Z3192⟩,⟨⟨(R u7 Z720 7),Z4080,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1726,Z2594,Z3578⟩,⟨⟨Z956,Z4152,Z956,Z956⟩,(R u101 Z1940 101),Z2764,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3945,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2266,(R u121 Z2941 121)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4014,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1562,Z2434,Z3252⟩,⟨⟨Z778,Z4102,Z778,Z778⟩,Z1787,Z2647,Z3653⟩,⟨Z1067,Z2029,Z2796,Z3835⟩⟩,⟨⟨⟨Z247,(R Z3961 u14 14),Z247,Z247⟩,(R u28 Z1404 28),(R u101 Z2317 101),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨Z541,Z4047,Z541,Z541⟩,Z1590,(R Z2485 u128 128),Z3335⟩,⟨⟨Z805,Z4119,Z805,Z805⟩,Z1865,Z2663,Z3710⟩,⟨Z1126,(R u57 Z2070 57),Z2830,Z3876⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3978 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1500,Z2368,(R u121 Z3136 121)⟩,⟨⟨Z635,Z4063,Z635,Z635⟩,(R Z1653 u92 92),Z2547,Z3475⟩,⟨⟨Z877,Z4136,Z877,Z877⟩,(R u101 Z1899 101),(R Z2698 u84 84),Z3759⟩,⟨Z1182,(R u74 Z2147 74),Z2869,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3930,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1254 57),Z2252,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z424 65),Z4000,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1542,Z2395,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u71 Z739 71),Z4086,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1732,Z2616,Z3604⟩,⟨⟨(R Z966 u84 84),Z4156,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u37 (R u7 Z1971 7) 37),Z2768,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3949,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1384,Z2271,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z500,Z4035,Z500,Z500⟩,Z1571,(R (R Z2456 u44 44) u64 64),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z788,Z4106,Z788,Z788⟩,Z1813,Z2651,Z3660⟩,⟨Z1076,Z2034,Z2802,Z3858⟩⟩,⟨⟨⟨Z289,(R Z3966 u14 14),Z289,Z289⟩,(R u28 Z1414 28),Z2330,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4051,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,Z1597,(R u57 Z2490 57),Z3372⟩,⟨⟨Z833,Z4124,Z833,Z833⟩,Z1869,Z2667,Z3716⟩,⟨(R u7 Z1148 7),(R u121 Z2093 121),Z2836,Z3880⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z3983 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1515,Z2372,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z679 74),Z4067,(R u74 Z679 74),(R u74 Z679 74)⟩,(R (R Z1657 u92 92) u128 128),(R Z2565 u58 58),Z3491⟩,⟨⟨(R u90 Z895 90),Z4140,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u37 Z1906 37),(R u37 Z2714 37),Z3763⟩,⟨Z1197,(R Z2191 u44 44),Z2882,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3935,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u121 (R u90 Z1271 90) 121),Z2257,(R u57 Z2923 57)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4005,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1546,Z2411,Z3229⟩,⟨⟨(R u71 Z746 71),Z4091,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1755,Z2624,Z3615⟩,⟨⟨Z993,Z4160,Z993,Z993⟩,(R u101 (R u71 Z1997 71) 101),Z2781,Z3826⟩⟩,⟨⟨⟨Z159,Z3953,Z159,Z159⟩,(R (R Z1391 u92 92) u123 123),(R u37 Z2291 37),(R u57 Z3003 57)⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,Z1581,Z2462,Z3319⟩,⟨⟨Z797,Z4110,Z797,Z797⟩,Z1831,Z2655,Z3666⟩,⟨Z1099,Z2053,Z2807,Z3862⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3970 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1472,Z2341,(R u57 Z3110 57)⟩,⟨⟨Z579,Z4055,Z579,Z579⟩,Z1605,(R u57 Z2503 57),Z3386⟩,⟨⟨(R u65 Z847 65),Z4128,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 (R Z1888 u5 5) 37),Z2678,Z3722⟩,⟨(R u71 Z1165 71),(R u121 Z2109 121),Z2843,Z3884⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z3987 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1529,Z2378,Z3155⟩,⟨⟨(R u74 Z691 74),Z4071,(R u74 Z691 74),(R u74 Z691 74)⟩,(R u37 (R u1 Z1677 1) 37),Z2571,Z3510⟩,⟨⟨(R u90 Z910 90),Z4144,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u37 Z1913 37),(R u101 Z2736 101),Z3780⟩,⟨Z1202,Z2197,Z2886,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1228,(R Z2217 u123 123),Z2898⟩,⟨⟨(R u71 Z369 71),(R Z3992 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1534,Z2383,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4076,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3531⟩,⟨⟨Z932,Z4149,Z932,Z932⟩,(R u101 Z1937 101),Z2755,Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1280 121),Z2262,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4010,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1556,Z2427,(R Z3236 u64 64)⟩,⟨⟨Z768,Z4098,Z768,Z768⟩,Z1763,(R Z2644 u123 123),Z3645⟩,⟨⟨(R Z1049 u5 5),Z4165,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2023,Z2793,Z3831⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3958,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u28 Z1401 28),(R u101 Z2311 101),(R u57 Z3014 57)⟩,⟨⟨Z535,Z4044,Z535,Z535⟩,Z1586,(R Z2482 u128 128),Z3328⟩,⟨⟨Z802,Z4115,Z802,Z802⟩,Z1849,Z2660,Z3696⟩,⟨Z1115,Z2059,Z2817,Z3873⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3975 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1497,Z2361,(R u57 Z3118 57)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4060,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u28 Z1618 28),(R u121 Z2529 121),Z3439⟩,⟨⟨Z864,Z4133,Z864,Z864⟩,(R u101 Z1895 101),Z2687,Z3754⟩,⟨(R u71 Z1174 71),(R (R (R Z2141 u10 10) u44 44) u58 58),Z2859,(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1235,(R Z2222 u123 123),(R Z2909 u128 128)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z3996 u84 84),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u90 Z1539 90),Z2389,Z3193⟩,⟨⟨(R u7 Z722 7),Z4083,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1727,Z2613,Z3589⟩,⟨⟨Z958,Z4153,Z958,Z958⟩,(R u101 Z1941 101),Z2765,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3946,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1341,Z2267,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z488 74),Z4015,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1566,Z2435,Z3253⟩,⟨⟨(R Z779 u14 14),Z4103,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1788,Z2648,Z3654⟩,⟨(R Z1072 u69 69),Z2030,Z2797,Z3837⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3963 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u28 Z1411 28),(R u101 Z2320 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z543,Z4048,Z543,Z543⟩,Z1592,(R Z2486 u128 128),Z3337⟩,⟨⟨Z806,Z4120,Z806,Z806⟩,Z1866,Z2664,Z3712⟩,⟨Z1128,(R u57 Z2074 57),Z2832,Z3877⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z3979 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1502,Z2369,(R u121 Z3137 121)⟩,⟨⟨Z644,Z4064,Z644,Z644⟩,(R (R Z1654 u92 92) u128 128),Z2553,Z3477⟩,⟨⟨Z880,Z4137,Z880,Z880⟩,(R u101 Z1901 101),(R Z2699 u84 84),Z3760⟩,⟨Z1186,(R u74 Z2156 74),Z2875,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3932,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 (R u90 Z1265 90) 121),Z2254,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z427 65),Z4001,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u90 Z1543 90),Z2401,(R Z3209 u122 122)⟩,⟨⟨(R u71 Z740 71),Z4087,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1749,Z2618,Z3610⟩,⟨⟨Z971,Z4157,Z971,Z971⟩,(R u37 (R u7 Z1973 7) 37),Z2770,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1388 u92 92),Z2272,(R u57 Z3000 57)⟩,⟨⟨Z503,Z4036,Z503,Z503⟩,Z1572,(R (R Z2458 u44 44) u64 64),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z790,Z4107,Z790,Z790⟩,Z1814,Z2652,Z3661⟩,⟨Z1087,Z2048,Z2804,Z3859⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3967 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1447,Z2332,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u74 Z573 74),Z4052,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1598,(R u57 Z2493 57),Z3382⟩,⟨⟨(R u65 Z840 65),Z4125,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 Z1873 37),Z2674,Z3718⟩,⟨(R u7 Z1149 7),(R u121 Z2096 121),Z2837,Z3881⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z3984 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1521 u14 14) u26 26),Z2374,(R u121 Z3144 121)⟩,⟨⟨Z681,Z4068,Z681,Z681⟩,(R (R Z1658 u92 92) u128 128),(R Z2566 u58 58),Z3500⟩,⟨⟨(R u90 Z899 90),Z4141,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u37 Z1908 37),Z2722,Z3775⟩,⟨Z1198,(R Z2193 u44 44),(R Z2883 u64 64),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1274 121),Z2258,(R u57 Z2924 57)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4006,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1550,Z2414,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z748 71),Z4092,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1757,Z2627,Z3616⟩,⟨⟨Z1023,Z4161,Z1023,Z1023⟩,(R u101 (R u71 Z1999 71) 101),Z2783,Z3827⟩⟩,⟨⟨⟨Z160,Z3954,Z160,Z160⟩,(R (R Z1392 u92 92) u123 123),Z2299,(R u57 Z3010 57)⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,Z1582,Z2468,Z3321⟩,⟨⟨Z798,Z4111,Z798,Z798⟩,(R Z1839 u44 44),Z2656,Z3668⟩,⟨Z1102,Z2054,Z2808,Z3863⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3971 u14 14),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1489,Z2346,(R u57 Z3111 57)⟩,⟨⟨(R u74 Z585 74),Z4056,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1606,(R u121 Z2516 121),Z3388⟩,⟨⟨(R u65 Z849 65),Z4129,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1889 101),Z2679,Z3733⟩,⟨(R u71 Z1167 71),Z2112,Z2850,Z3885⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z3988 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1530,Z2379,Z3158⟩,⟨⟨(R u74 Z695 74),Z4072,(R u74 Z695 74),(R u74 Z695 74)⟩,(R u37 (R u1 Z1678 1) 37),Z2580,Z3515⟩,⟨⟨(R Z913 u84 84),Z4145,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u101 Z1933 101),(R u101 Z2742 101),Z3782⟩,⟨Z1210,Z2200,Z2888,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1230 u84 84),(R Z2219 u123 123),Z2904⟩,⟨⟨(R u71 Z370 71),(R Z3993 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1535,Z2385,(R Z3183 u58 58)⟩,⟨⟨(R u7 Z713 7),Z4077,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1712,(R Z2591 u122 122),Z3534⟩,⟨⟨Z943,Z4150,Z943,Z943⟩,(R u101 Z1938 101),Z2758,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3943,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u90 (R u74 Z1322 74) 90),Z2263,(R u121 Z2939 121)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4011,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1557,Z2430,Z3237⟩,⟨⟨Z776,Z4099,Z776,Z776⟩,Z1765,(R Z2645 u123 123),Z3651⟩,⟨⟨Z1050,Z4166,Z1050,Z1050⟩,Z2025,Z2794,Z3832⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3959,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u28 Z1402 28),(R u101 Z2313 101),(R u57 Z3015 57)⟩,⟨⟨Z538,Z4045,Z538,Z538⟩,Z1588,Z2483,Z3331⟩,⟨⟨Z803,Z4116,Z803,Z803⟩,Z1852,Z2661,Z3707⟩,⟨Z1123,Z2064,Z2824,Z3874⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3976 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1498,Z2365,(R u57 Z3123 57)⟩,⟨⟨Z628,Z4061,Z628,Z628⟩,(R u28 Z1623 28),Z2537,Z3443⟩,⟨⟨Z868,Z4134,Z868,Z868⟩,(R u101 Z1896 101),Z2690,Z3756⟩,⟨(R u71 Z1175 71),(R (R Z2142 u10 10) u58 58),Z2862,(R Z3899 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1248 57),Z2250,(R Z2910 u128 128)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z3997 u84 84),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1540,Z2392,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4084,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1728,Z2614,Z3601⟩,⟨⟨Z961,Z4154,Z961,Z961⟩,Z1958,Z2766,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u28 Z1349 28),Z2268,(R u121 Z2943 121)⟩,⟨⟨Z493,Z4016,Z493,Z493⟩,Z1568,Z2437,Z3257⟩,⟨⟨(R Z780 u14 14),Z4104,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1791,Z2649,Z3656⟩,⟨(R Z1073 u69 69),Z2031,Z2799,Z3839⟩⟩,⟨⟨⟨Z287,(R Z3964 u14 14),Z287,Z287⟩,(R u28 Z1412 28),Z2325,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z546,Z4049,Z546,Z546⟩,Z1594,(R Z2487 u128 128),Z3339⟩,⟨⟨Z811,Z4121,Z811,Z811⟩,Z1867,Z2665,Z3713⟩,⟨(R u7 Z1139 7),(R u57 Z2076 57),Z2833,Z3878⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3980 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1504,Z2370,(R u121 Z3138 121)⟩,⟨⟨(R Z647 u69 69),Z4065,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1655 u92 92) u128 128),(R Z2562 u58 58),Z3479⟩,⟨⟨Z883,Z4138,Z883,Z883⟩,(R u101 (R Z1904 u69 69) 101),Z2700,Z3761⟩,⟨Z1193,(R Z2164 u122 122),(R Z2880 u64 64),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3933,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 (R u90 Z1268 90) 121),Z2255,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z428 65),Z4002,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u90 Z1544 90),Z2406,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4088,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1750,Z2619,Z3613⟩,⟨⟨Z973,Z4158,Z973,Z973⟩,(R u37 (R u7 Z1974 7) 37),Z2771,Z3824⟩⟩,⟨⟨⟨Z141,Z3951,Z141,Z141⟩,(R (R Z1389 u92 92) u123 123),(R u37 Z2278 37),(R u57 Z3001 57)⟩,⟨⟨Z509,Z4037,Z509,Z509⟩,Z1574,(R (R Z2460 u44 44) u64 64),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z794,Z4108,Z794,Z794⟩,Z1818,Z2653,Z3663⟩,⟨Z1091,Z2049,Z2805,Z3860⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3968 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1469,Z2335,Z3105⟩,⟨⟨(R u74 Z574 74),Z4053,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1600,(R u57 Z2497 57),Z3384⟩,⟨⟨(R u65 Z843 65),Z4126,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 Z1879 37),Z2675,Z3719⟩,⟨(R u71 Z1161 71),(R u121 Z2102 121),Z2839,Z3882⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z3985 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u90 Z1527 90),Z2375,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z685 74),Z4069,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3508⟩,⟨⟨(R u90 Z907 90),Z4142,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u37 Z1910 37),(R u101 Z2729 101),Z3776⟩,⟨Z1200,(R Z2194 u44 44),(R Z2884 u64 64),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3938,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u121 Z1276 121),Z2259,(R u57 Z2926 57)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4007,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1553,Z2418,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z749 71),Z4094,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1758,Z2630,Z3619⟩,⟨⟨Z1025,Z4162,Z1025,Z1025⟩,(R u101 (R u71 Z2000 71) 101),Z2784,Z3828⟩⟩,⟨⟨⟨Z161,Z3955,Z161,Z161⟩,(R Z1393 u123 123),(R u101 Z2304 101),(R u57 Z3011 57)⟩,⟨⟨Z525,Z4041,Z525,Z525⟩,Z1583,Z2470,Z3322⟩,⟨⟨Z799,Z4112,Z799,Z799⟩,(R Z1842 u44 44),Z2657,Z3670⟩,⟨Z1103,Z2055,Z2811,Z3864⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3972 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1494,(R Z2353 u14 14),(R u57 Z3112 57)⟩,⟨⟨(R Z597 u92 92),Z4057,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 Z1607 28),(R u121 Z2519 121),Z3390⟩,⟨⟨(R u65 Z853 65),Z4130,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 Z1890 101),Z2681,Z3739⟩,⟨(R u71 Z1169 71),Z2117,Z2855,Z3895⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z3989 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u90 Z1531 90),Z2380,Z3178⟩,⟨⟨(R u74 Z697 74),Z4073,(R u74 Z697 74),(R u74 Z697 74)⟩,(R u101 (R u65 Z1692 65) 101),Z2583,Z3519⟩,⟨⟨Z917,Z4146,Z917,Z917⟩,(R u101 Z1934 101),Z2748,Z3783⟩,⟨Z1217,Z2201,Z2892,Z3918⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
