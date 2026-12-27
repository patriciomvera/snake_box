import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (lf 11879702699) (lf 121510599237829) (lf 62129454063665)) (node (node (lf 46731190542357) (lf 1695811) (lf 46731190542357) (lf 46731190542357)) (lf 1126003273486385306) (lf 51133398294557) (lf 8523604031)) (node (node (lf 121508719730829) (lf 131956831289446) (lf 121508719730829) (lf 121508719730829)) (lf 96716463925156082222497824) (lf 15504023779) (lf 3277119)) (node (lf 15369347237) (lf 1925325) (lf 16040960235) (lf 3506545))) (node (node (node (lf 9740205138888510980100) (lf 123156845821996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62126769446957) (lf 999917878962176198) (lf 1085498367919390896)) (node (node (lf 10256777044239291965446) (lf 131954818023496) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 12685107373) (lf 139103322218709) (lf 3326211)) (node (lf 14966595743) (lf 55530505183301) (lf 1062977070778040484) (lf 3457353)) (node (lf 15637733541) (lf 15906480325) (lf 62129722662957) (lf 3473789))) (node (node (node (lf 647185) (lf 125356540198966) (lf 647185) (lf 647185)) (lf 16174686353) (lf 136904298930389) (lf 712759)) (node (node (lf 31338296188937) (lf 16643981391) (lf 31338296188937) (lf 31338296188937)) (lf 35738356244535) (lf 105785658228184424664121374) (lf 3244303)) (node (lf 53330676293649) (lf 98531217821735768159698950) (lf 62129454243941) (lf 3424599)) (node (lf 102816082665643) (lf 62128917192781) (lf 139104396091565) (lf 16107044871))) (node (node (node (lf 11879456909) (lf 136351925076026) (lf 11879456909) (lf 11879456909)) (lf 12282282134) (lf 6376104027) (lf 16846250171)) (node (node (lf 102815008792731) (lf 126458199326806) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117047) (lf 1585320401457250336) (lf 3424547)) (node (lf 123708011454609) (lf 119310502125705) (lf 16175145191) (lf 3391845)) (node (lf 90673421238057828838834188) (lf 8265082710607389065360) (lf 110621361578709332299202606) (lf 125354526933016)))) (node (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 990910679573217428) (lf 13577312605488510795824)) (node (node (lf 1253525) (lf 15435874371) (lf 1253525) (lf 1253525)) (lf 35738222026781) (lf 68725987057741) (lf 140203773386943)) (node (node (lf 8117414155484147122316) (lf 136355548954736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11806208975238511067168) (lf 1876069) (lf 3440961)) (node (lf 30239724199971) (lf 128657491869900) (lf 16040943843) (lf 3408249))) (node (node (node (lf 109961364504713) (lf 136350985551916) (lf 109961364504713) (lf 109961364504713)) (lf 11879702701) (lf 999917328870719638) (lf 2056403)) (node (node (lf 100615985504407) (lf 14227767375) (lf 100615985504407) (lf 100615985504407)) (lf 139100906021021) (lf 139103322218653) (lf 3482023)) (node (lf 14966579351) (lf 55531042021381) (lf 7449944167) (lf 3342667)) (node (lf 15637717129) (lf 15906480269) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 1302673) (lf 138550679928886) (lf 1302673) (lf 1302673)) (lf 12617810068) (lf 136903762026649) (lf 16712007896)) (node (node (lf 119307817394327) (lf 17046683727) (lf 119307817394327) (lf 119307817394327)) (lf 35738356211759) (lf 123710025162911) (lf 3162391)) (node (lf 106113677910169) (lf 126458200178887) (lf 62129454243913) (lf 3211615)) (node (lf 128655344124075) (lf 101553310987325458780586000) (lf 130307497500845) (lf 85772107743256))) (node (node (node (lf 11879587985) (lf 12885549120) (lf 11879587985) (lf 11879587985)) (lf 66524816023577) (lf 14832853203) (lf 208915598770236)) (node (node (lf 14698143899) (lf 139652339056726) (lf 14698143899) (lf 14698143899)) (lf 140200551866551) (lf 123710025212065) (lf 3227943)) (node (lf 8265006124671624773776) (lf 8560262142083443769540) (lf 136905372803301) (lf 3539301)) (node (lf 130304812916909) (lf 1745107) (lf 132507192090799) (lf 138548666662936)))) (node (node (node (node (lf 78582687194285503361908741) (lf 102266124582956) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040452263) (lf 1761367) (lf 132507192107217)) (node (node (lf 10537345173) (lf 17046683715) (lf 10537345173) (lf 10537345173)) (lf 68723570860061) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 4228112411) (lf 139654620758136) (lf 4228112411) (lf 4228112411)) (lf 106115624304816) (lf 1603340847750348836) (lf 3547567)) (node (lf 10847144912193109417990) (lf 6241755205) (lf 9224444023324234498218) (lf 3506553))) (node (node (node (lf 9887797121270329483268) (lf 105565330604086) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607919) (lf 119311441764505) (lf 991335)) (node (node (lf 14429708439) (lf 15033172047) (lf 14429708439) (lf 14429708439)) (lf 106115557073053) (lf 139103053652125) (lf 3178761)) (node (lf 35736342749209) (lf 125907840344261) (lf 127008828350631) (lf 3375445)) (node (lf 127555161342088) (lf 778319) (lf 139104396091627) (lf 12214255623))) (node (node (node (lf 1695919) (lf 12482895930) (lf 1695919) (lf 1695919)) (lf 12617810068) (lf 136903761928345) (lf 16712007896)) (node (node (lf 972861642219094152) (lf 125358553464916) (lf 972861642219094152) (lf 972861642219094152)) (lf 34638576148511) (lf 8265145767599913156766) (lf 3424537)) (node (lf 106113677893785) (lf 44535120437257) (lf 66527500738633) (lf 3342687)) (node (lf 26941055082509) (lf 114912724066449) (lf 9298240007368015970476) (lf 105563317338136))) (node (node (node (lf 1237141) (lf 123158187999296) (lf 1237141) (lf 1237141)) (lf 1414164371881811994) (lf 16846151899) (lf 139105067180221)) (node (node (lf 85837127663781805736280084) (lf 136354475212896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551833759) (lf 123709890961569) (lf 3457327)) (node (lf 2886000675) (lf 8560262142083443753096) (lf 15638241481) (lf 3260783)) (node (lf 8707709976289488437388) (lf 1744981) (lf 140203773485287) (lf 102265050841116)))) (node (node (node (node (lf 581639) (lf 11543371820) (lf 581639) (lf 581639)) (lf 35737416622125) (lf 122610110881991) (lf 132507057660081)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 68723570745373) (lf 139103053766869) (lf 3195139)) (node (lf 86441664369572614550798358) (lf 106115489988768) (lf 130307766132933) (lf 3342661)) (node (lf 127005875364007) (lf 14027432133) (lf 68726792478821) (lf 3375485))) (node (node (node (lf 94568470151309) (lf 13893025846) (lf 94568470151309) (lf 94568470151309)) (lf 106114751766673) (lf 136903762043081) (lf 1040471)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 16980091053) (lf 1826911) (lf 3178765)) (node (lf 53330676293661) (lf 125358017413317) (lf 1044962122311188646) (lf 3490133)) (node (lf 58827026571307) (lf 1827023) (lf 139104396091621) (lf 14362001415))) (node (node (node (lf 3288473609) (lf 123157785346106) (lf 3288473609) (lf 3288473609)) (lf 105015642742935) (lf 9150562459341049888920) (lf 16980598971)) (node (node (lf 32437673631771) (lf 138552693194836) (lf 32437673631771) (lf 32437673631771)) (lf 106115691405471) (lf 1585320401457348688) (lf 3391773)) (node (lf 123708011454621) (lf 119310502125765) (lf 128108608659657) (lf 3473761)) (node (lf 59927477723173) (lf 132506252353737) (lf 62129856929895) (lf 13892780056))) (node (node (node (lf 1728663) (lf 136352327729216) (lf 1728663) (lf 1728663)) (lf 138001528627387) (lf 53332555817045) (lf 139104999932092)) (node (node (lf 103914386186381) (lf 131956697071716) (lf 103914386186381) (lf 103914386186381)) (lf 1581121) (lf 1013431976714764448) (lf 3227961)) (node (lf 55528357404677) (lf 876623) (lf 16712016073) (lf 3408241)) (node (lf 3154468903) (lf 1531274456545656852) (lf 9372026984762365821102) (lf 10469629980))))) (node (node (node (node (node (lf 1161964990027055108) (lf 125354795368476) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 11879702695) (lf 121510599237781) (lf 13577312605488510992464)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 1126004372998013082) (lf 53332555767885) (lf 1720444884026638398)) (node (node (lf 8117288054694580748428) (lf 136354877866086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 11806208975238779568176) (lf 15772459235) (lf 3350935)) (node (lf 1876133) (lf 1794255) (lf 15906726115) (lf 3539313))) (node (node (node (lf 10268844169) (lf 125355869110316) (lf 10268844169) (lf 10268844169)) (lf 62125695672337) (lf 999917878962176150) (lf 1085498367650955440)) (node (node (lf 10671562903) (lf 136352864600136) (lf 10671562903) (lf 10671562903)) (lf 12685107357) (lf 123709890928797) (lf 3350935)) (node (lf 10671579287) (lf 55531042054213) (lf 1044961022799544484) (lf 3162443)) (node (lf 15637815463) (lf 13758931085) (lf 68727060930637) (lf 3506557))) (node (node (node (lf 647199) (lf 126456051843126) (lf 647199) (lf 647199)) (lf 132504104607889) (lf 123709622493337) (lf 2039929)) (node (node (lf 10330428900450345598996) (lf 16644694136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35738356244527) (lf 105785658223678075989245982) (lf 3260687)) (node (lf 88521357631641) (lf 127008023060679) (lf 66527500755045) (lf 3539287)) (node (lf 102266259734699) (lf 62128917192777) (lf 132507057627309) (lf 16643981319))) (node (node (node (lf 10805715081) (lf 138550948364346) (lf 10805715081) (lf 10805715081)) (lf 35737953558553) (lf 6376087579) (lf 16846119099)) (node (node (lf 12550643867) (lf 131955757547606) (lf 12550643867) (lf 12550643867)) (lf 140200686117039) (lf 1585320401323032608) (lf 3457315)) (node (lf 7084274890716363292816) (lf 119311039013061) (lf 136904835915977) (lf 3424613)) (node (lf 90673421238059478307602444) (lf 8855378520966094717072) (lf 110621361574202983892762670) (lf 126454038577176)))) (node (node (node (node (lf 2483134469) (lf 138548935098396) (lf 2483134469) (lf 2483134469)) (lf 12819226795) (lf 972894631594852500) (lf 13577312605488242360368)) (node (node (lf 14295441557) (lf 16107044931) (lf 14295441557) (lf 14295441557)) (lf 68723839311931) (lf 53332555702301) (lf 140204511707358)) (node (node (lf 8117414157133615890572) (lf 138554572243056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11806208974138999439392) (lf 1603340847951945796) (lf 3473729)) (node (lf 56628003266595) (lf 1679437) (lf 16846282987) (lf 3424633))) (node (node (node (lf 24740957888517) (lf 138550008840236) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783085) (lf 123709622509781) (lf 1859795)) (node (node (lf 118208171548823) (lf 14228774996) (lf 118208171548823) (lf 118208171548823)) (lf 12953559213) (lf 139103053717709) (lf 3514795)) (node (lf 14966841503) (lf 97926090784102505085681668) (lf 131407277777063) (lf 3457357)) (node (lf 96768164659336) (lf 8707854109071898083468) (lf 59930162339885) (lf 10200743943))) (node (node (node (lf 1433745) (lf 139650191573046) (lf 1433745) (lf 1433745)) (lf 1540260) (lf 136904298930377) (lf 2040040)) (node (node (lf 88520954912905) (lf 17047347326) (lf 88520954912905) (lf 88520954912905)) (lf 35738356211743) (lf 140202833862815) (lf 3211543)) (node (lf 123705863954585) (lf 1646665) (lf 66527500755017) (lf 3244383)) (node (lf 1417261) (lf 101553901283135817486237712) (lf 139104127393965) (lf 94568200896536))) (node (node (node (lf 14027071633) (lf 13893107776) (lf 14027071633) (lf 14027071633)) (lf 1405189058732695576) (lf 16846135515) (lf 208915598639164)) (node (node (lf 981886983952629915) (lf 125359358771296) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551866543) (lf 123710025179345) (lf 3326247)) (node (lf 8265006124671624741008) (lf 8560226109437932765320) (lf 132506789388489) (lf 3359083)) (node (lf 6936768500368374268044) (lf 14698602707) (lf 140203907735783) (lf 139648178307096)))) (node (node (node (node (lf 73735) (lf 105564659515436) (lf 73735) (lf 73735)) (lf 16040583343) (lf 1540282755446259734) (lf 132507192107185)) (node (node (lf 117108525703317) (lf 13422420040) (lf 117108525703317) (lf 117108525703317)) (lf 35738221912093) (lf 123709890978005) (lf 1148555359906676926)) (node (node (lf 4228112407) (lf 139654889193596) (lf 4228112407) (lf 4228112407)) (lf 106115624304800) (lf 13134568226422339960868) (lf 3178821)) (node (lf 12282355879) (lf 5167947789) (lf 1941613) (lf 3539321))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 12953460909) (lf 123709622509769) (lf 991319)) (node (node (lf 14429905047) (lf 15034081376) (lf 14429905047) (lf 14429905047)) (lf 139101174472877) (lf 8265136760400524181660) (lf 3211529)) (node (lf 53330676293663) (lf 125908377215173) (lf 131407143297191) (lf 3391829)) (node (lf 127555161325704) (lf 909391) (lf 132507057873069) (lf 12482723847))) (node (node (node (lf 113261375897744) (lf 13893058618) (lf 113261375897744) (lf 113261375897744)) (lf 1499191) (lf 9150593986187843240136) (lf 17114833147)) (node (node (lf 972865490711134344) (lf 126458065109076) (lf 972865490711134344) (lf 972865490711134344)) (lf 96114251522628260181950494) (lf 9371954918371161129118) (lf 3490073)) (node (lf 123705863938201) (lf 12101532530700077023300) (lf 66528037642313) (lf 3375457)) (node (lf 59926672416805) (lf 132506252353741) (lf 9298226494919463764140) (lf 10201096216))) (node (node (node (lf 1269909) (lf 125357211287616) (lf 1269909) (lf 1269909)) (lf 1414163272302936090) (lf 14967070875) (lf 139104127525053)) (node (node (lf 85837127663781805736280076) (lf 138553498501216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7084410014100092207262) (lf 123709890896033) (lf 3506479)) (node (lf 1306066984232058915) (lf 647245) (lf 136905372803273) (lf 3285391)) (node (lf 3288719403) (lf 186923151433796) (lf 140203773485231) (lf 105563585773596)))) (node (node (node (node (lf 1122313) (lf 13892943916) (lf 1122313) (lf 1122313)) (lf 62125695688749) (lf 122610110881943) (lf 1085498367919587536)) (node (node (lf 30238650343447) (lf 123158724870216) (lf 30238650343447) (lf 30238650343447)) (lf 12953559227) (lf 121510733455517) (lf 3227907)) (node (lf 10805829787) (lf 565315) (lf 130307766132901) (lf 3227975)) (node (lf 126456052433063) (lf 14832771277) (lf 59930565189677) (lf 3391869))) (node (node (node (lf 112161730035853) (lf 116560447045686) (lf 112161730035853) (lf 112161730035853)) (lf 132504104607917) (lf 119311441666201) (lf 1040439)) (node (node (lf 18143619768341) (lf 15436734566) (lf 18143619768341) (lf 18143619768341)) (lf 16980091037) (lf 53332690034775) (lf 3195149)) (node (lf 35736342700049) (lf 125358554316997) (lf 1071984270166769830) (lf 3539285)) (node (lf 32438613270563) (lf 1958095) (lf 132507057823949) (lf 15033171975))) (node (node (node (lf 5435957257) (lf 125356808634426) (lf 5435957257) (lf 5435957257)) (lf 104465886920854) (lf 9150593986187843141784) (lf 17114816747)) (node (node (lf 50031738724379) (lf 139652204838996) (lf 50031738724379) (lf 50031738724379)) (lf 140200686117051) (lf 12986944728738600452128) (lf 3522845)) (node (lf 106113677861009) (lf 119311039013063) (lf 15638257893) (lf 3490145)) (node (lf 59926403915789) (lf 123709085524113) (lf 62129856929839) (lf 116558433779736))) (node (node (node (lf 115459056910484) (lf 138551351017536) (lf 115459056910484) (lf 115459056910484)) (lf 855787295844155546) (lf 68725987057755) (lf 1139548160517701820)) (node (node (lf 121508719730843) (lf 136354743648356) (lf 121508719730843) (lf 121508719730843)) (lf 35738356260913) (lf 1013431976714698912) (lf 3277113)) (node (lf 1315075282931302404) (lf 12175328519692063703106) (lf 9150666052579048063176) (lf 3441009)) (node (lf 4228243499) (lf 1531274456545656852) (lf 9372022478413690945710) (lf 13892812828))))) (node (node (node (node (node (lf 872488965) (lf 126454307012636) (lf 872488965) (lf 872488965)) (lf 12819243183) (lf 121510330671253) (lf 13577312605488510992432)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 1548349) (lf 68725987057749) (lf 140204578824415)) (node (node (lf 8117414157133615939732) (lf 138553901154406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11806208975238779568160) (lf 15772475619) (lf 3375425)) (node (lf 15369347237) (lf 1925327) (lf 16846266603) (lf 3252619))) (node (node (node (lf 13490069641) (lf 126455380754476) (lf 13490069641) (lf 13490069641)) (lf 62126769446929) (lf 972895731106496662) (lf 1085497268139327664)) (node (node (lf 12282175639) (lf 138551887888456) (lf 12282175639) (lf 12282175639)) (lf 16980091067) (lf 139103322218701) (lf 3416479)) (node (lf 12819095707) (lf 55530236715013) (lf 1062975421309026468) (lf 3195211)) (node (lf 11879620745) (lf 15906611405) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 647215) (lf 131953610063926) (lf 647215) (lf 647215)) (lf 8855301943827497320592) (lf 136903762026697) (lf 8121032761)) (node (node (lf 10330428900450345598984) (lf 16912449615) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35738356244511) (lf 140202833862875) (lf 3293455)) (node (lf 106113677910173) (lf 117661570236615) (lf 57731273498697) (lf 3490139)) (node (lf 128654538801323) (lf 53331750363153) (lf 139104127590605) (lf 16912449543))) (node (node (node (lf 11879456905) (lf 139650460008506) (lf 11879456905) (lf 11879456905)) (lf 66524816023607) (lf 1558297154291458074) (lf 2072701)) (node (node (lf 14698127515) (lf 136353804124246) (lf 14698127515) (lf 14698127515)) (lf 140200686117023) (lf 123710025212121) (lf 3178789)) (node (lf 8264866511433774596240) (lf 128107668906181) (lf 16712016103) (lf 3457381)) (node (lf 97318390292645) (lf 14430150867) (lf 132507192090855) (lf 131951596797976)))) (node (node (node (node (lf 4630618117) (lf 139648446742556) (lf 4630618117) (lf 4630618117)) (lf 16040452267) (lf 990909030104334484) (lf 13577312604388730732592)) (node (node (lf 1286293) (lf 16643981379) (lf 1286293) (lf 1286293)) (lf 33539064438813) (lf 68725987057693) (lf 140204511707326)) (node (node (lf 2214846487) (lf 139654083887216) (lf 2214846487) (lf 2214846487)) (lf 106115691421873) (lf 1603340847951945764) (lf 3506497)) (node (lf 56628540137507) (lf 5436448837) (lf 16040943787) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 139649520484396) (lf 42334217805837) (lf 42334217805837)) (lf 12953460911) (lf 119311441764553) (lf 16779067602)) (node (node (lf 118209782161559) (lf 14362001487) (lf 118209782161559) (lf 118209782161559)) (lf 12953559197) (lf 121510330736797) (lf 3522821)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 131407143526599) (lf 3178833)) (node (lf 127555161342116) (lf 663631) (lf 68726792233005) (lf 10469212167))) (node (node (node (lf 1433759) (lf 105565599039546) (lf 1433759) (lf 1433759)) (lf 1540244) (lf 123709622395033) (lf 2040024)) (node (node (lf 720660063086346376) (lf 117661971955796) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823350956087) (lf 140202699612375) (lf 3277079)) (node (lf 123708011454623) (lf 57729796874311) (lf 66528037642341) (lf 3277151)) (node (lf 26941055131661) (lf 123709085556937) (lf 9298240007368016167084) (lf 100065759117336))) (node (node (node (lf 14027202705) (lf 116561118134336) (lf 14027202705) (lf 14027202705)) (lf 1531963) (lf 14832853147) (lf 1711436585126035516)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 140200551866527) (lf 123710025179297) (lf 3391789)) (node (lf 8265006124671490523280) (lf 8560262138234951729288) (lf 16175145189) (lf 3506539)) (node (lf 8707709976289488486564) (lf 1761491) (lf 132507192058031) (lf 94568469331996)))) (node (node (node (node (lf 188423) (lf 11543273516) (lf 188423) (lf 188423)) (lf 8781505959783715651750) (lf 122610110882003) (lf 132507057856721)) (node (node (lf 14295441557) (lf 13893173320) (lf 14295441557) (lf 14295441557)) (lf 68723839311917) (lf 139103322218715) (lf 3162371)) (node (lf 6375596055) (lf 869299194305052832) (lf 130307497681093) (lf 3195205)) (node (lf 15503581351) (lf 7315496973) (lf 62129722712165) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 109963377180726) (lf 112710479126669) (lf 112710479126669)) (lf 11879686289) (lf 136904298930391) (lf 991287)) (node (node (lf 118209782210711) (lf 15301640271) (lf 118209782210711) (lf 118209782210711)) (lf 139101174472861) (lf 9298167940976811278492) (lf 3227913)) (node (lf 35736342732825) (lf 125908377247941) (lf 1071984270166999238) (lf 3424597)) (node (lf 1400875) (lf 1712335) (lf 139104127639781) (lf 13422362631))) (node (node (node (lf 1187857) (lf 116560715481146) (lf 1187857) (lf 1187857)) (lf 4228325431) (lf 8265118743802991411352) (lf 16980599019)) (node (node (lf 972865490711117960) (lf 131955623329876) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115691405495) (lf 9371950412022486253726) (lf 3522841)) (node (lf 106113677893777) (lf 12101532530700077006856) (lf 132506789404901) (lf 3408225)) (node (lf 59927477755949) (lf 123709085556881) (lf 9298240007367613317292) (lf 109961363914776))) (node (node (node (lf 1728661) (lf 126456722931776) (lf 1728661) (lf 1728661)) (lf 105016045559979) (lf 9224371956933029675162) (lf 139105000063196)) (node (node (lf 85837127663781805736230924) (lf 139653010145376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9371810785588751483038) (lf 123709622460577) (lf 3178801)) (node (lf 1351717) (lf 876621) (lf 16712081641) (lf 3309935)) (node (lf 4228259887) (lf 186923151433748) (lf 140203773452463) (lf 10469531676)))) (node (node (node (node (lf 40133852209157) (lf 116559775957036) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446959) (lf 119311441649815) (lf 1085498367919587504)) (node (node (lf 47830836387863) (lf 125357748158536) (lf 47830836387863) (lf 47830836387863)) (lf 106115557187741) (lf 139103053766813) (lf 3252619)) (node (lf 10805829783) (lf 581699) (lf 128108474179749) (lf 3408201)) (node (lf 11879637157) (lf 15906513101) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 253969) (lf 117659958689846) (lf 253969) (lf 253969)) (lf 12953460881) (lf 136903762043033) (lf 843863)) (node (node (lf 31338296188949) (lf 16107044943) (lf 31338296188949) (lf 31338296188949)) (lf 9298023808194401632412) (lf 69825498701911) (lf 3162383)) (node (lf 53328528744465) (lf 1630279) (lf 1071983720075411622) (lf 3359063)) (node (lf 58826892337187) (lf 1712209) (lf 132507057823917) (lf 15301640199))) (node (node (node (lf 5436219409) (lf 126456320278586) (lf 5436219409) (lf 5436219409)) (lf 12752183462) (lf 9150593986187708924056) (lf 17114816731)) (node (node (lf 1270064576834289691) (lf 123159664394326) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 106115691372719) (lf 1585320401457348640) (lf 3440927)) (node (lf 123705863905425) (lf 114912455614601) (lf 136905372803303) (lf 3514795)) (node (lf 90673421238059478307651620) (lf 132505178546321) (lf 69826572574823) (lf 117657945423896))) (node (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (lf 1126004373065261226) (lf 53332555816989) (lf 139104060407996)) (node (node (lf 121506840682645) (lf 138553766936676) (lf 121506840682645) (lf 121506840682645)) (lf 35738356162593) (lf 1013431976446263456) (lf 3359035)) (node (lf 10773348923200854310916) (lf 1695949) (lf 1925227) (lf 3457393)) (node (lf 7449600047) (lf 121510599237843) (lf 1974385) (lf 116558702215196))))) (node (node (node (node (node (lf 1409359877) (lf 131951865233436) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 990910679573217476) (lf 111225344864161882050265136)) (node (node (lf 10537345173) (lf 15301640259) (lf 10537345173) (lf 10537345173)) (lf 35738222026797) (lf 53332555767837) (lf 140204578824383)) (node (node (lf 8117414157133615939724) (lf 139653412798566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11806208975238779502624) (lf 128658297356515) (lf 3408193)) (node (lf 1368103) (lf 1925339) (lf 15906726059) (lf 3375481))) (node (node (node (lf 13490135177) (lf 131952938975276) (lf 13490135177) (lf 13490135177)) (lf 11216124826914795126800) (lf 999917878962077846) (lf 2056419)) (node (node (lf 14429659287) (lf 139651399532616) (lf 14429659287) (lf 14429659287)) (lf 139100906021037) (lf 123709890863261) (lf 3449251)) (node (lf 12819095703) (lf 55531042086981) (lf 1892455) (lf 3244363)) (node (lf 15637815461) (lf 14832738445) (lf 68726792429645) (lf 3359103))) (node (node (node (lf 9961593105864873607174) (lf 136351656640566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684927125) (lf 119311307448473) (lf 206716307046456)) (node (node (lf 10330428900450345582600) (lf 16913129596) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 69823350956091) (lf 140202833862871) (lf 3326223)) (node (lf 123705863954589) (lf 126457663258823) (lf 66528037642343) (lf 3162463)) (node (lf 128655344107691) (lf 62128917192721) (lf 139104127590573) (lf 17046683655))) (node (node (node (lf 14026940553) (lf 109964048269376) (lf 14026940553) (lf 14026940553)) (lf 66524279136281) (lf 14967087323) (lf 208915598770268)) (node (node (lf 120409073885339) (lf 138552827412566) (lf 120409073885339) (lf 120409073885339)) (lf 105015911309487) (lf 123710025212113) (lf 3309861)) (node (lf 8265006124671624773784) (lf 119310502109321) (lf 15638257865) (lf 3506533)) (node (lf 103915728511147) (lf 14698586323) (lf 140203907735787) (lf 136349643374616)))) (node (node (node (node (lf 4630814725) (lf 100067101294636) (lf 4630814725) (lf 4630814725)) (lf 12819226791) (lf 990910679573102740) (lf 132507192107241)) (node (node (lf 1745045) (lf 16912449603) (lf 1745045) (lf 1745045)) (lf 68723570860077) (lf 68725718556749) (lf 140204511576254)) (node (node (lf 2080595991) (lf 138555109113976) (lf 2080595991) (lf 2080595991)) (lf 106115691421857) (lf 1603338648727093284) (lf 3522881)) (node (lf 10847144907794593103878) (lf 5436448781) (lf 15772442795) (lf 3473785))) (node (node (node (lf 9887797112474236461060) (lf 102266795671606) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16174686383) (lf 136903762043093) (lf 1040505)) (node (node (lf 12282224791) (lf 14362992726) (lf 12282224791) (lf 12282224791)) (lf 16980123837) (lf 139103053717661) (lf 3547567)) (node (lf 18144022470681) (lf 117111747322053) (lf 131407143526567) (lf 3211601)) (node (lf 127554490237064) (lf 647239) (lf 132507057873125) (lf 11543085063))) (node (node (node (lf 1695903) (lf 109963645616186) (lf 1695903) (lf 1695903)) (lf 1343636) (lf 136904298930329) (lf 16712007896)) (node (node (lf 972865490711134356) (lf 123159530176596) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638576148527) (lf 140202699579551) (lf 3408153)) (node (lf 88521223381137) (lf 57729796874309) (lf 62129454227529) (lf 3318163)) (node (lf 33538393350181) (lf 132505178579145) (lf 8855504637150434525356) (lf 102264782405656))) (node (node (node (lf 7674638256168252833928) (lf 117660629778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1414164371881812010) (lf 14967070931) (lf 1711436585126035516)) (node (node (lf 51129237069837) (lf 131956428636256) (lf 51129237069837) (lf 51129237069837)) (lf 140200551833775) (lf 123709890961617) (lf 3522861)) (node (lf 2885984291) (lf 8560262142083443769480) (lf 16712016101) (lf 3211631)) (node (lf 8707709976289488486540) (lf 1794259) (lf 140203907735727) (lf 100066027552796)))) (node (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (lf 1450033) (lf 119311441748119) (lf 132507057856689)) (node (node (lf 14295474325) (lf 116561655005256) (lf 14295474325) (lf 14295474325)) (lf 68723839311901) (lf 123709890977949) (lf 3187075)) (node (lf 6375858207) (lf 106115624206496) (lf 125909316706469) (lf 3227973)) (node (lf 15503646887) (lf 100344827939109294114897932) (lf 68727060930667) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 12214460470) (lf 112711552868493) (lf 112711552868493)) (lf 16174686381) (lf 123709622509721) (lf 1040487)) (node (node (lf 963870386419859607) (lf 15302516836) (lf 963870386419859607) (lf 963870386419859607)) (lf 12684992669) (lf 9298154428528259072156) (lf 3326217)) (node (lf 53328528777241) (lf 116561924391109) (lf 1071984270166999206) (lf 3473749)) (node (lf 32438747504683) (lf 1695943) (lf 139104127639725) (lf 1695751))) (node (node (node (lf 1140957193) (lf 117660227125306) (lf 1140957193) (lf 1140957193)) (lf 11437260579666835849238) (lf 9150593986187843240088) (lf 16980599003)) (node (node (lf 1269787) (lf 136353669906516) (lf 1269787) (lf 1269787)) (lf 106115691405487) (lf 1843297) (lf 3195163)) (node (lf 123705863938193) (lf 114912455614661) (lf 136904835916005) (lf 3440993)) (node (lf 59926672416781) (lf 132505178579089) (lf 1957999) (lf 10201194520))) (node (node (node (lf 1269911) (lf 131954281152576) (lf 1269911) (lf 1269911)) (lf 105016045559963) (lf 1810525) (lf 139105000063164)) (node (node (lf 103914654638235) (lf 126459138850916) (lf 103914654638235) (lf 103914654638235)) (lf 9371806279240076607646) (lf 1013431976714764496) (lf 3359031)) (node (lf 55528357404707) (lf 745551) (lf 16175145161) (lf 3342703)) (node (lf 7449485359) (lf 186922681532436) (lf 8855513644349823500462) (lf 109961632350236)))) (node (node (node (node (lf 40133852274697) (lf 117659287601196) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 122609976631495) (lf 8892402629997261095088)) (node (node (lf 47832447000599) (lf 126457259802696) (lf 47832447000599) (lf 47832447000599)) (lf 139101174472891) (lf 123709890928845) (lf 3293443)) (node (lf 12819112095) (lf 1613893) (lf 1062977070778040516) (lf 3424585)) (node (lf 11208532105) (lf 14832738501) (lf 68727060930661) (lf 3441021))) (node (node (node (lf 385041) (lf 123157516910646) (lf 385041) (lf 385041)) (lf 16174817457) (lf 123709622493385) (lf 843831)) (node (node (lf 31337759285257) (lf 16107823216) (lf 31337759285257) (lf 31337759285257)) (lf 1564735) (lf 53332690001951) (lf 3211535)) (node (lf 53330676293657) (lf 56630687899719) (lf 1908841) (lf 3408215)) (node (lf 58827831877675) (lf 53331750395977) (lf 139104396091597) (lf 15435874311))) (node (node (node (lf 10805715085) (lf 131953878499386) (lf 10805715085) (lf 10805715085)) (lf 12752183446) (lf 1794139) (lf 17114816699)) (node (node (lf 10671595675) (lf 125358687682646) (lf 10671595675) (lf 10671595675)) (lf 106115691372703) (lf 12986944728738600452128) (lf 3359011)) (node (lf 123708011454617) (lf 128107668906183) (lf 132506789404873) (lf 3539297)) (node (lf 90673421238059478307651596) (lf 132506252353681) (lf 62129856897071) (lf 123155503644696))) (node (node (node (lf 15944596496389) (lf 13422362691) (lf 15944596496389) (lf 15944596496389)) (lf 1126004373065261210) (lf 68725718605909) (lf 2089087)) (node (node (lf 121508719763613) (lf 139653278580836) (lf 121508719763613) (lf 121508719763613)) (lf 35737953509409) (lf 1013430876934635680) (lf 3440955)) (node (lf 1417381) (lf 1794253) (lf 1630363545496281130) (lf 3482023)) (node (lf 91277957943850287122169894) (lf 117112149942421) (lf 62129722499121) (lf 117658213859356))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18d44838abf10952bd631385710a412bce056825e95e3156c2904aef847e1892576c20903912bae32380c30f221b4e3ae86d2929b189c281894d0ce92ba6130825d01320afc061830112b325643684ae784ca09a4573498f8296263a573c84b0fd6156605682608a7314041a185590a712b8e11085a515c52b962ad81ac95c70b043348ae192ee0c0a56fc16d0cee0e7c5384add8ad2192a56dc13f15b3275c334473d8f521cf256bc15b047a0c5a56ac29b04952b4e02382d30d861dcc3804ad1926e19a2567c12100d2014a566c08f08192b2e15789dc9593179c2d8861a958f0fb42104ac5859a0c0a561c3e7080d2b061178052957b2b0455e88069583191c29f854d0a8e154c40188050fee140431986350ffe1fbc55fc343032e14e255ec647157a1fdc29f862f0c6218cc31a880d100a1ffc3f785eb0686065c29d4abd8c8e14fc2a8854b10062014280862f0c6a20343f785eb032e14da55dc6270d19293e3298a4e957315dc3124ab78caa0e22121c2af0cf108c6121823100a52ad62d88aae95670f740294ab1814e108a557c5bf07111c8e034820700a51a5e34b872306f52ab61128aab878e1832537c3490ace0d120b6c67d0cf216c42df8a6e82cf059c024816c9553191c2a8862f11fd2a9e2f7822f0c452a96160866b12ee0c1a551c79f0e6b1e3439a4aa1841e06c254fc3330a3d2a762ee860295370d0c21447258e4a0dea54cc17f152f02341284a95857629d2549c2a104fd2a461438862951f23cc14a8820951b0aec48a4a8b86161c1c3528a898e660fda543c2eb05da014a542c4c70d1d2a0e314842295030afc166827f0cb2197c48942d985ae0b62530c11b04fe0a0408f8a6094ff0a1448a4a7d855219e253dc2e904bd29e62bc8a6294ef18ac2044a75811a0932539ca55067529c632a8a6f8cae0e22536c31314d70b8c172805294d312142714a678326014a532c22f0361298e228865094c3082c0294a5f8a02147a3cec1850b8e148236cc79d0db129762dc852094b713dc27f812102c529660bf82370365295e178825e94ab0e841cf867494a705fc5044a518ca619d2527c5eb0d19293615c89149497197c1414a49868610924adc95b0615291e2d48668948b25f42894a43888e0ccc04583e90815290615f8282947f1dfc3d04a3d8632047c1884a3b8666148a51cc2e10d1928de155824a85b30b640294a358eca1dfc39b4a2f832628ba4e5c9cb09b528ce1028a31823e014a517c2dd04b528b6116819303611b6e35786da945708b40294a298ef2289e3ce8760944b0a64146886294471a943aa84e29443170433b4a1f87ce102250ec4e30d4e1d5a50dc6770cfa19544a84a19852e19ba50bc95b06111b5e3cb86d6942b1c1c376c79d0dd9284e04789fa9423138c4e5c9cb0e6525f64be8760941f283c119823710ed283e409823f104d2836119817f0355282e2e3867694130ae41254a0792fa1b62502c17f1045280e3b086a50ef21832500c247122927fe228844711ad27f604a89fb87d201ea3b1c78d0ec527e615789f78306092a4fac2af135d27ce2218095081d27c6353873507f527be04a844701a127b6228843b11c927ae11f8622934316d44d046c98f2a1b224f4c56f0c95279e04a824c93cb10bc32649e38bbe17644f0c04706f61afc3cb872493bf128c20449dd8ca619da4edc5570c9527660c1889c93af25dc18549d589ba274e386875b8eba1d6a4e8c4490c9d273e26e89cd8f36272e3ce875493930f9421249c792ea1de24e2c1831387023c12749c18cb226fe15289bd849a01cc13f49bb814a097a4dcc095136f0abc12649b58ade193a4d9c487027213723d3c7a90f4d26c614289af811e09324d6c58f0a0d26ae32c862c93531e343c549a787d218b24d2c5010ab614da4d1c4bd09b917e60cb825d0a7214ec28282130bf11d063c68740934317141c4499f87ce18b24cec2850b2619da4cdc3e5084126663ce86ce932f022c1f48408932b060c4c9c089049d2646248866a931f0574029498d89220fd24c5c01b01891ac602380210d7a1e543584989812e0942363c3ed08511a8e02386a30d8d261e24684dc930b05340b080528e7310f444c46ab8d561ce24c1c1c903dd260609f897a92ff25dc182497d8f3a1c1a4bdc30512f319ac4bbc70712eb1e743cd4973889219324b8c183049d25be1ef84fa92db0fbc316496b88ea01dc21449698a0e18b24b3c63f10691bde3d486f692c7060c4b1496580e209824b1c56d048206cc033862492c30294130495f8aea192a4aec30512b71e2c4acc78d0e11255e07a80f10056036434ec003008e1a643cb86be8d37000c34e869a92ab1dfc3b249538e760c04387c6af0e1d254624c84ab0711253e3ce8732929b125425283889297012402582f2929301f41284947841609d40e14945894219d24a1c2af0ced25061578318927f0abc48a493d87be090431146a186f61ca400186a30d4124ee142824a92730a1433449378f361e743c44935846e1872499c047044e1af43ca86f492630aac497c17f049524b60ab814700a524ae2b08197036124a619183f2924f12742588388924b0f0424584e2924711f425d84dc9243210c2a38844923f0ccc203491d923a23dc2a388f8923b15342a18900923721042a68844923324543f3491784420c0a48ac0890499) (q (ReplayFast.packedGroup 6 0x1b0a55dc5eb15762da25d4c62f15cd11b6235846d04fd2e9e3198ba58c6a20f25d1c85910ca12f442b4ba18abe17ac31144b781da12da541c4c708662a0c34743f9863e01f41fc4b9f837e09ba5cec3bb076e14ea533c25f04ba02a45334b9b814a03325cccb8f04b92e5e0c9825c972b188c31283a50b020e225c9c46908ce108257bc62f15ed2e461cf839b06d12e3e16f82dd00a52e36314868a971708f45154b898d221a3c1dd858b04ba065c2fb4b8785de0bc40294b8587760ed431146458c8a14325c1c54d0a191e2e3c5878d0f3e19aa5c0c23d00a52dfe2d485a511f12df6280853496f715ac28f4b79832e14e25bbc5eb0d152dd62808b6896e7026425c842296e316340e24b6f84822db601281b08d2b1e5434a80028e2f1e1438b4b6b804e06c235ac7850d692da62f5853496cf241c31f884a944723a4320884a8f37288c3cd40cb80c6032c0144b658aea19425b1c40d081e0f9422d4729891a19aa1bdc72906f52d86047840a96bf0a8c53a4b5d8b02188a5adc2a104a12566062895906152d661f2842d08112d5e24c84749463098412f820f14612b462a6859f15a2191a5aac25b033e093a5a9cb45154619aa5a8c28b0cd128761e18647143a1e2a5a7c2ad04912d360ba81aa96971d942864b4986460fdc51a850a968f0a8c125436d804e0db25a2c48507e91a7604d869c96870c8c2854b418cda2cfe55183f495eb10d43264aa987862a5a51fc5750ade28fc4864a978cd22a264e3860c947f167c47f422b847208ac0294a1b8eca142a4a8c13709c51d9651f8764924f167c33446d18f1a1b4201cc6531196195435288db12a218a401c86d5811e102201cc6530d4a236c01c88f5020e244421586708d5f1abc36a46bf844209a43b041078882193201cc6530d4a236c01c8911020e159448389e513310eae35f8046820f194c01c864b122100e632988cb0caa1a9446d895114e226e447f81070a7e15342a8890d114e16fc0b6832f079e0aec15c83ab0c4a090401c41078ca6232c32a86a511b62544314810715991a9e134822112b5041e32989b9124e1fac08386a511b6232c538865910ca195419783a10732229c50d8285055e0aec15c887d101a20b4134895b1552085c110878b121a1a9c31286210e12158418285fb04222a224dcc6531196195435288db12a229c431486270b8a0cd450d840d048e1492493c6530d4a236c31488cb0caa254404a84090892244421886718c6623a2083c6531196195435288db12a229c409681070fd62bd447a8671101a04e44dc887c8ce3194c4658a710d4a236c32a8951020e1fac3148093081a0e8415d8a1a820f194c35288db020e21f409a880d09ab0aec085c0970499041e3298655119629c435288db12a2041c47a810b055e286a085c653119629c435288db0caa25440968a970856195c338839d062613ec09584d4820f04b44658137027e203443e8927056a0ea4083807302152a5e3148a9695eb18a42218a9789fe0e642034a89857e0b0412e884a8d530f2c023872d0f2a1af2352c6530d52229c3528b3712211a9632988cb14e21aa44538a890d4a23fa544c5c503062bd2504c2bb152d1a963298a890d4a05d45048ae7167b098459ac071049d28263298b3d0fd62a243528175166a21f431a884b032e2a541258a09120e2034142882d0a8604d459f890d04421d8259eca890d4a2afe0ba89929513194c59a8a8910f91a9632986a9114e1a9429f8abe8d4b194c35488a70d4a2cf44864b3f8ca61aa44538b3d8aee2afa59cc19704b92afe3198abf11d1256e09c876192b6191a352c6530c8e1e2435287610a1a168459c4b3b811a203259cca5310592cd632986a9114e2cd44258b370c6a244259bc5790c952cd61578653049a092c0388261032e0684483864b166718c44884b2f873a0e6c33e4b2d80e20932354c653119629c435488ff0b8a2cb45978910966315542904b2f8c4e060c290855b15ed2cb632986a9165727a447f4b2993a6138a593c9111637257c48646a98ca62c6c48886a90c952c961e184e29647143c590ca3507ed2c7e03e824e96071a945814b1d952a203258dc6530c6218d4319890710962c5e4748b15832e2c2e0598260951309a413287eb1096264c48a8a950cb2195c3148247014a097c03d812501d51aa619186530d5224445448b0b055e21f458a86a50f122c5c0d08b1904d209943f5896110952c6629f8646962f0c8c3548a89049d2c5629f8b03162705d412747278e4e0dea588c13506092c2e1268a898ca6244454481a100e20984573c63510952a26329891115121a943c4824b0a7e194c157887d0c6218d43198907109623a40cb8ae70c8d2a2603e8a8896071d8428749998c7a23a2399c9990e651aa629f86530c9a1aa4338824d049601f40ba8b0a8d531934191865316221d943548737160601f412682bb101a02043f5844f11ea121c1f94b0387f62c0c23b88f50cfa121c15d880c962314fc1918653162205d4504882d12be24342d0850a962314fc587c3230a1d2c3639b86a90eca143a585c3230b26144c3b286a90e6e0fec58188f5090e29d44064b098646153c2894b07827e030a582c48715fd2c0e22588a716030c8c1fb4aff86460fea493c927056a19f257ec43d0c992bee227864c95f30acc33e4af78c62241a55fc6270c62) (ReplayFast.packedGroup 6 0x29ac5154ab790a619f433b849d09622ada651c3c31423020409b8487142128ae0a28a2b062132860aa8c9f847a0c6264ec1a112c9326e10985f69933142c51a83f2992f18f442b4c939926192a64ac56510b9324e57a88570aca18f442e4733826a0fd439980c2992302041fb4bd9890e0f0c09c8bd898471dc46114c8f87ca18b2646c13701852b7e2dc867715be189c28f4bd989c62f643064c8b8aca192a644c409073e0ce252aca550671321e01c8c10990b15b452e4c83888e102a099c2cb02660c12631c28b18c532062bc864e98ff08842d28c7d860e183463dc6e10e152cfe0408491167e30f263cc2210b4a0c1c63bc9770cd131d6622881298e710bc4cd4c71841e08443464c6f81c609fa560c241158131ae6358565120a18f457a88e6958f131c5634c6d82fe0a84125472781e203d408880310d760eaa38ac7150e4d31ae04088f3026e121c2ba85790ade242c45288fd078628465088afe98cf0ccc633852298d3131c4cd4c678c56102a4ebc9d70cdd319615687f0938f19a44e3860498c70a1414b8a750fe131864aa87a10cd1317e33489c70c053176040849113e230f262dc23b05560c6262cc2ad0499315e21a8648883310643484c55985e314e615824c98a311fc627cc410cd504561558114989b23b457a88e0989729d43f64c49890a27c43334c478dbe1cda622c2b714e9273661e89cd188904be06c812f01e131161e1813714d1278e3068605078e0f044f14981890a0f0c33383550dc61e7a168c48513010b3e16882cf0d3d27c64f8879e98870d5c30d4c418f3e30fe39a83f28a730234402423990b614e4427411586260c6411c8a6a821b043408a84dc987b0a444c84c3b8bce196c3454c398f5a1fd44f04c27898e309a61bc185146d30d63e0888b13c130ce09d830a9863201c15b8826985f200415b8820985b0ab415587ec985702344004c29875a0ec426c4887875a0ecc30147bd916a221c3de89e0984f10cc27c4c2587d618b2611c1350d7d2fd618c8bf5062530861708312983f04ec34f4c1d82620c1260dc7130de2130260cc2e104b9305e4638388982b04fc1824c1391560e22608c5b90ce92abe6068aae981f0f4c27d4c0d8b721714605c8bf07112abe47c88b7155d30261ec84fa980f201c2dc8802972b2e544094c05827e1d82538c7d914e1300e14481390609004e00a80130189300615782bb0fe52ffe1d683b30c152ff615c82bb0fd92fee1d683b109c10e461fa839107ed2fe609882c506092fde098811501850ca61fb83290d312fd616f823097a704dc24383c317a52fce142828917e309345f7c08d10152dee23c83f486630cc45bd416d918605b201bc03713052fb631c88e497d719542da867a97d30aec33c4be786320c4c16f822a97cb2f5c4764be3944e1c723b4c7690a1d2f862c085f697bf04fc09a880097bb20e41c44bdb929e2f5a5e9cbd30c152f663ad878097af020424383f497ab01e43164207840e17da5e9c7810eb6138a5e3c5c10cf905ce0dd8172972b19e432b867d170b172c2db8a6f90d60e22525c5a116111ea62b184390c911e5e2b188988abb1574325479582ea092a3c6c2bf0f0b12e4347477f844218323b8c7710fda0a1c3f8477d8aae14043b9c5230a420e8419b477185120a4c408476d8aba19223b5c5f10a691d7631484088e9f0f7c27f4747843a165c4f0474587be1892395c6a30ea11c962f885050b211c8633184748e3f140c316470385d2292a372c3a5074210320bec6950d361b9439385a702f9178e32b85e286930edc5374347876e0d221a2c3b706890c761db834680330ebc18e80188dd71c0c37546b78e061ada023c74f008d000e3a780028e371dcc3b846f98f0a1be2374c7850dd11c563c2871a8e231e5c39246998f2e1a62379c7970e291aee3cb86ba8d5b1e5435646f18f2a1d1a008c71100211bbe38886ee8d831e3436046e38f1a1c7a232c75d08c90e5e3bf83968d8b1dfc36246bd8efe1af2370c77f0ef91b7e3bf87208dbb1ea436e41738f5205ca2bfc76d0afd1b763b5857e88cb1d1423243978e560e5a0ffc6f303fd1b1637881fe82e71b7c0b946c18dc205ca35ec6e302e5046636e8118808f1b1402346ad8d7a011a34fc6c1008d0046356801080071a7c0014957851a255a5b7cb8517291a7600a869c954b0a2c5524a1d8aa62872353c2930d4d2b8e14a8ae294c3013c53046b180261ac25abc57716dd178e1f38b568bc3150c286418f8766178200bc017031d064600b819087970eb41e5432d86360cb2261c3b30bc513061d884c286830ec4260432b86360caa010c0130041006600c834087930eb41e440a1802a0282567c2e9178d1c8e1dd872287c70ee456743b5876a0f8a1f0c3b507c10826104819a8bef0eec2fb44d38772134a268c3b909a117ee1dd85fa96e308345b84bd1906a154c4224bcf85c20c5a5e6c4c709f12f2e1a1853497930d0c1b646c38d86011a5e3c65f0d2508560ca82148d331a6400146fd8f521bf2519c06914652f163138536978702cc12f4bc1898e0f6421984f6816b02d412f4bbf88d6119c3474bbd874a0e9c0f74bbb972e2e225dccb3f0cd5109e0568426976f009c06a4937926e199a5dac39b074a18825d9c6610b0e09f25d8c5eb0c392ebe025804905ed2eb62f8868c9757175c30546c38ee6))) (q (q (ReplayFast.packedGroup 6 0x37264af87e513d21f842cf8c8b0fc6192c29f8b370faa370c3ef8dc51b8f1f6c4f28dc09b8b1214660ccc11685370e57a8dc18c7a1f726dfc221199536f6631829518da1f2a3cdc48d02721e6a6ddc40b08120c7c23b8db99982142a644cc89081536de1e18db2955b167c334879f0ec6142c190831b16861e8437088870f461d6c1e18aad18be36cc65a85d90bbe1ff43d684b910b631cc3ff4db5811a093a6d9c137091a1e6a6d8c84904c621ea6d7c1751ab936b64338263106936ae31e88e69b53357444f4d5f80ee1c0a554caa911d6208c47b8d5f078616946d3c549152d2aa62cf8d5d0a9e23b46b08aa8848b06b40d782449b4b064c177825c9b4718f44804acf8a8a0c8c39a876315fe143c03e8b12882f197c1748acf04ba097c0c984170bee36862c4862c9b3f0fa4038840c9b3b16943344d9b815e295a666c139090e33326ccc63b0c7220f26c9c5411b25365e22586509b2b11dc2438c010cf1364e2cf89c69b2318f44694b3583062cd26c7c2971b0936366318d8b98da312a6c4c34706d5361e151824c9b0b02042488b409b0705d40c18d4d11d536060408cd09aff19ac33484910b4a31526bec44b19012f6e5ed87069af71964152827e9af32a543f74a5d830629726bbc477090e2fa43f74d75980209326b9c28514e935c614a8a469adf10e441e4d6d87420cea6b5c86f0442207a6b4c86d044220726b3c63911bd359646d86391199358e31c88e09ac321d411088249abf21cc11088229abb167c6308d50973306c40128b989ab721f4131884a8d331a640de86dc9ab30b541884d57810212442d482991681355632088489aa7257c3f24d518b3e35326a7c63b0f9935362a0850c9a9718e43ee4ccd999a13726a4cc2b049d351e5f7824e9a8b18e44714d438c72207a6a0c24b049e0a1469fc07d16a534f61dd83b90d1534ee0b283169a7302bc12f4d378af2009c0d94d35804a06ca699c4c50cba1a3a0d7c1ad00ca06ba698c48d139d0d861b083449a5f1fec1c44d2d8c721ffa4d0c8c313412ad64618ab49a572194148880c984b19746124b8d876e0ee41dd8b8d085134a6146827087df0fbc03984749a4f02b421889c896972d2c5234d258ca6343c527823105c62aca34ac6950e260caa691c5f505c61a32690c0d5023a034268fc55514bd347625885bf0cf507260f881eb0b66072268bc1551a2d346e2f285051795346611f81ac8473065c30588610aa6153411c4d17828a014a54cc2851531345614289f695672e846878ab29a270b84189831119c21c8a536c467177e29b43454b758aaa2dd2688c4c70d15343e2f5868b02561a32686c3bd0c45342e2bb8622964300941b5479b8f3619ba37ac323164111ee1f2842f0811089e16482cb0d461ab437a866b08f6122466b837b044e34262ce86689a0f04fc1854a2b8aca28aa682c42f0c9d340e09f830b0e0e25d4680c4850cd5182e305882f191618fc42e4cff847a08b411f8a6b06260f8c34786910cb633f664585f699f7253c5a24cf9809600a23a3c2250b461d1a67bc2e3130933d623d84890e2133ce1568a7499e304fc677c48509b9277e04b89de99db020c34c4be38a162f8c1a94ceb8a02066a674c43d1925339e23d866a99cb253c1f94ce386060c2c09982c90282278242dc4bf09762782305c95f0c16217a427c48d1511182e3258579109e27a442d860b10c6167c29f8ce310aa2d0c3b1879f0ece1aac19183f700fa24e41264ce38c9615e4427853f0c9a182c431897313ca11043e7885710b20f0c31c8865011e093c0d0817f04ba204415f8c7f05c2213263fcc63027e31fa295c65b0cba097426886910a5615d42fb4ce1823a097a65bc155028a2e3c65b4a89951219ba66fc41b04bd331e0968cc699bb0c7c2064cdb8af2335266cc5970cd1335e3a3866899ab11143274b53890a2d4a4e7c9cf0cd5334e09b898699a312445dc4ccf92fa0c1a624c70712ea19ba363c0b30d8d1a0624282d10cd61e8c3ad868109b9311e62383549303167c191854f189202fc4c04ccd953a1d52665c59f0a9e2a5a21cc439190129a62428a690eaa33264ba866a998f167c1e18b4314d21d6c3b34cc58cd21d945a14cc3849e09340ba82850a1a33063b2866e997f05d44e14cbd812a093a65dc31f0a1532e614a8302996f08ac1884cb587861382659c071084932c61cf833a995f065c1304cad8d5a1ae40174cab81a601c406a4c9787ca101a649c5650c9d2e8e282862c956f12642044a2b8af20c72305c60b12be217a305ca2b109a182c110899d94a62042305cb37109e322c42e8549192621641e18a2b109a17f4325856f10b6325c3e7813f133a182c3bc8781144e1d6c27084e3097211dc655867f1746279442a8bd316861fc42c982bb156d32ae43280390d161a3c33a8c9b8b02326a4ceca2b109a324c42c8c970f9e04fc59b884f191621742a483c30bae177443280390d161a3425c82bf09c21d7c3ac870f0dc20c1c4ce860c992f322c42e864d087a325a654c68b0d1a12e415f84e113a60c22653c4b90d1532962d08604992b195c24c8678953b253c1fa4a2b8c9632545158c9694db0b8c2fb4a2b94562bf43e74a2b8c9614fc649885910a615bc2ba85790aca216c42f884f10ba27941e1885506460abc65187f119422adc2c9850b0ec61dec54e886514da) (ReplayFast.packedGroup 6 0x2e665cc823d045a34ea1afc42906be108a5ccc1970ace2e626adc5b50ced28b60258029145934ee5c780b500a50b9e0c982e704b933de1888313045a345a20ac0bd1ab6322c20a4cdf81022c1251aca351611105631b841499971cd44944c9d87d2103264dc63711a5324631b890498ff0afc5e14c4787da02cc130825f00f6064c09282f4959f0c7436347fb8b121f661f6862c878b0f140a084e285ff353c3f5425b86420c9435041a390d61f641318838817f0984093825c817b257c05f80bd117e242c6e780bd017e242c645864d05fe2cdc43b826304b6211205fc0bd05fe27a459b87fb034602fc4af887711de2284131864b108a322c29f8901159e0a542d48dc511aa023c4b3824f02ea14343b1879f12712b3e413817f0496093c49d8c31011e1ca424688d5159e1e7a0d1c0bd03452ab64af8a69908a322c31f89008347257c64581a31202260631f88448ff702f44af8c8b082f2bd448083558c7a238a05fc95f11f102f617f89e9166e192c3268c8b017a0d5405f88f710e6098c420841715ea18f446f4417913a14fc47583c3027e105c22a808f049e06840bf825d10460afc1748c7e882f17f4217841711a2318c53440bf86aa02f4326864b0a7e322c2fe82ff166e167c05f8435085e1fec20b89811136219c44b8c63090a330c03e8b409303167c4c08871119e2d0c63187651afd26061e1898110da234c09f8c63063a2ab46658c451ad1105e20b82e919bd1fee6d68d3b130236c205fc0bf0ff626ba554c65f05d21a323fdc285017a0d5405f8b370c9a110464589e9011e093c0ba817f155236a205fc0bd0b3e0d5464582ff166e02fc3fd889f112e259c1428d850fee35740ba8db48ff70bfc6458355017a1fec5a7cd911199286e6d7824e92cf192c1258c9d04991fee2cf864b0a7e1fec4378b431b1e1d8c3ff879f127229d23fdc3230b3e192c29f8c8b0c7a21d46c787fb050a286c33447fb8a72093205fc0bf0c7a105643a826310850d5605e864d191617f417f8b3703460d5420a844115ea1fec64d88bb0c7a22ba3fdc2850b3e0ab43fd896715ff1ffc4c2c63d1009259e2cf86690f3e259c41d863f11a5259e39a832319211fee44b8d850fed10563268355191610544b3889e882b322c20a883f0c7e23b220ac59f1916261420a82ad0fde18fc40244158b3e261420a8a750ff5105657f859f130a322c5a7880519fe105418c83110096018c16d819b0c1606ac1478dae969f328420aca6b08292bfe2cf898513022bfc455881b0ff6025c0bf8b4e95ff33fc57f8bf386320c441718d1695ff24c43f649859b6e0a14148860b09d7197c16d8d3d082b33fc188435593d2227445b8931104616941aa8cff06320c4417182db130a345c30588eb10060a3c6db4355850a0ab44018db711d611046c288d0817b27a405e88b711fa373c4f480bd11fa322c32685fd05fe2cdc43982631082096e2758435085e105463e40bd99160bfc59b825b17e633dc6d680bd017e0d544e5c63d10e90d5664580bd017e098c060c63d108502fe4378263107902f6329864d0c9614fc2fe8435085e31f425c8d3b1b6202f46bb82631b2902f61e180bd017e03044e58afe817b0f0c1918c4706aa02f4371875709b536c641f826310e1311e19183c3188e2bfa69dc83b04c621b263ec6530d1e1a2c1098c7c99ef194c645864d0bfa2cdc2758da5086a10bc20a868b18fb17dc1c083870b0219d433b82bb09651056326842f086a194c645864b13d2106c266841504c218b40d0850704960e042c182bb096619d2275c6531a7a322c326864b13d2294c63e824d049e0aec0d081a70352097413082f1170e01e4316850707020e1c2c4803b0d1613ac2684c7d991619344f48c7c89d713b4275806e98fb194c047807508aa18b428385890b061a2c272867497e7096c3258c8b0c9a17f417f8b37114a241443d8db11b4a2fcc12f8b89083636aa5f9c53f057e0ba43058bf30c7a239c21a842f11e62364635880b179e092c15b882b044216845c04bcf83422c2a5c0c13f078631f24cfc507133d096e2fe81a3191619fc12d80390a55096e645825b0a57241431f884884b734f46e741a385c236945c483b90c9614ac12d8d1703460c5a295c64d1b4a0b845c483b909da132c5c08bce84b70b842958b890772096a295c04b009a08b469d425b85c2192c5c4852b034708f40d180530252096a295c2e117121934325831719c233dc66f852a99ef0b8418b8ce11712322c3268a390bee0e1c66f84d0998f125c23a4c9b99fe0c4467b831885ff2cdc3ea89e90fc2257c3f28c8b0fc6326c6e187df050a192c29f87d9198e1fa432986771b9a164c17f87d0998f2cdc3ea89e90fc2257c3f28c8b0fc6326c6e187df050a192c29f87d91b7a1f444d78cff0fb6331c18c4dc7850a01f41264c9b99161f8c326895f0fca192c29f89e90fc22cdc3ea8dc90fd2194c6e887d11b8e19e433b859305fe1f7c272868f19361a2a17fc65305fd371e3f087e51b86371c2d082b90f95371e3ea87e50fbe1f4432987e10c9614fc17fc2ff1686371a17fc3c30ece1d8c3ad877b0c1a180c17f85d7194e32d26e8c7d91b9f0abc6e6c6530c9a257c4f48cff13ba19e418c8311074a13c408f8a6b1942373449885ce9b9b0e941c3858109661a2c4f284d09b971a34345812b09a1)) (q (ReplayFast.packedGroup 6 0x18b269dc8c30d1e1a342678d258bde014a689cd131471345e2bc88a6971b10bc0838b8c99ff233c25487fc99ef0afc3474ca188ee3282668c4670d1526664cc89069943164c5284c778442341a5fac63d11992fce32d8c1696e72b145b94be7913e18f444c4b9d906a190444c4b9990822e3e32088de971b23b45c5c63d11b92e1e46f863d11ed2b1631f8ac496e7210c32088e095bf207c31e8824958b18f441e447b86861daa14ec3e508f5000e001829c9583000c6f94ab380062e62543c003171529ae0018dc294cf000c5f94a55800634ea158c003056128ce0018cfe9463000c5594a298006345a50dc0031a4927460018be6822b000c08a498f80062b7a4a6c003158124b60018bf48713000c1c4422b800608aa465c003171d231e0018a329187000c5c348bf80062a1a45dc00314d522de0018a669167000c5184231800608c2457c003129922ae001898e8bf3000c2fc40538006014a44ac0031259220632088e690d7000c236838890a7030c5b98cb49073126440dc4ab1b911ede52a84068e43153c2cf8c5e8dcf019c03681b0895f26d447b447b885a247a1ddc3eb0e410ee646c880b095a126c60b43b7895e12642558d2e870b239c23d88d88707240c2ba890080072e3446180030c6e18ec45d8e1f10710df62b289d085b3373c51486028007000c46388cb0ca60b62166c26505820c0a028c13f0d7d003e0a082250615000e02888cb001e230c001886b07720eec70086310c6a22ec41c8e091c39068e14d891482f70fa46444051801e37fa027c1831b69003e0288637009e0a14001886b001e0a3c497881a80a3322c45d404f93d222dc45f859f0c9614fc2b285791176225402788cb0bba18e462f88af07862bd4459404f800621ac7038ca0801f37344654003917e286c56288b70b3e19a43d2870f117e000c40d8221143622ac41c82f9059a0e0c04481a28007286c1be88c3115620e417c83b700a2013c1dc83bb18da0bcc00188bb0aca14d431383848007286c455883918da214c1608ac5116e22fc2cf86690f321bf4137879f0ec6072c44087b70a823544285800f02de000c373817a86fb286c1be4ac593d22b1250dca1b18c52b164618b9d10a62b1441c88ab14370a5450d4b9d85160df2562c6351185286e636881a87072b141818df911950df64558e18859b0df4166804f1156014417c82f310720ee41dd8383070b1a4c31d88ca870722fc45588390c6a230c1db83bb0c4e093c0ba8d5d1176159429a42cd859a0df64b888b6859b22fc1278b9d117e167c33487a50e1e22ac41c82f907060e141be824d18da0a8c40d8d2f04420b344658df918f20c0c09c81a304ca22cc57d88c2859b22fc110859f115620e417c82cd18ee33dc63c81a3118604e42b2864f089e22ca455ca1b116e060c1278383070a0df46da8d2f00fa023c66888aa967b060c59e4b9d9b5e22ea50dc8bf0b3e19a43cf876314362e7445d85411aba142c0ba86311186023c4558323112a15e46cb8d4111652e7650d819712c9286e45f859f0cd21e7c3b18a1b173a22ea50dca1b117d2e760cb8b9d0a7e3886589850c9c3f065c2b28b9c8b47168c3374e1d85c21a4a6e6c38507060df46e683b90776175416d86929c2f0c8c2cf8dfd87e62a8e5518666917f37f445f8e171185386e05280d09c3318d441c4df987720df41dd8df89c2f18c47008b9d1175385632c82a50ced384e0bf8b5a9c230a94126451d881a102428e83650671383e242878a9bff18bc46148bf918637fc45f4e0d82fe0922705c175049138261db83bb0c4e14f262cc09718b134f60488c58971b0edc1dc83bb0c5e18c431a8633119622ec41c88af0d2234f45c6862704b214f2703c3b907760b843484e0592ea24e4125419b8a4e066a700c6310c6a3802701c21f13c1380645d8197107137fe2b08631117537f64af88be9bf709a41814df9857e0b042ea86929bef15b40c18d189beb1c4410c821f075533de1328c76994318fc41c4c7798ee2b12501c54f0786280a16cc3bb07721a2c465429d853a328416c8cf699ab341466a83449be702fc17380528ef72c242a787630ef60f0c3014df189ca1a2a6f7c59f0a2537b63298deb8cee0e9433c4937926e191a6f4c4a90d4a19e26f3c623073a18726f2c31d0851378e2f386209bc312141fd4ddf8b6219f2660c5a9198137762d7852085af0b5c13f4ddb8cee347424e85b117b937662d8867695630fb455846cd8d861b3405044898b4e12243374dd78122361a6eac2bf05821a3c32f88608e43039c3904dc58072126433a4cd780460332399c0810e65308e0e58c2294db19745364c79852a31e22eac65f0cb619746e645cd8b9a0e042ea42fb844a335a113c2fb044d278e5ff89e2984703b4611425b8636096a65bc5451b8929b61c38a6c85630ac465b485b8762216a3cdc2970f351a5618d8694986b22f461a4c398ff230e26e9c2910e5137461788ce09b9f15145a1441581721052598c50116610cc62dd833094c301245304d1b8abe346a68fc5b91a3d30362da8c0c8e4b196c392476b8a0a1daa6e6c85307113726461838890c3182c4304dc3855e2b7a399c4910e6536f6672871c9b630ccc2054c8d813e32326d6c8cb071136a61cc83b49b2b235c1f288e49b23151428642d785020b5c0e24d8f847a34d26bfc2d504b9) (ReplayFast.packedGroup 6 0x3c3a71dce63120638ec4234f0f95fa2662696cd2d1e1b10f473e4f0b8c5e19fc71b8c8b0fcd3c264728a6311313a3e2ad8e8e9c072a344044b299cd2209209ec2190279004603f8010828305045944bc98ace2f2209ec2951c050046192801080b704f402d4e298cb238a216cc54905b1312e5fe8c4a936b10bc4da4bc988762f22753c5011d4d0dbe012836e9e0f194c33c4729852e1ca25b2c43516c9335e0ad8cd69e0b0aac70643a387460ce2781ca4d105108e611c885c9e0300340184eff826a02040614efd91fa351e0c18d4696f323f45bc88a4845308a40294efb9616207a570c22115c23b425adc17f16b514e629c8824854f17041534ef98b06141a77bcc45101d3bd62c9861a9de70c8c2a7850a9d9704c47654ef182fe351a76ec59f18c619a26f7cd8d1dba05d46f74e8d850a1dc47468eef183f19e460f86769ddf195432b8d2e9d1b12942e5867c89530a1432c84a90cf219dc6f587ef092a2f741498e8c9ddb16c4775c4950711307e2db8a7d892a34ba254c4a914f905c60988c1e802f05c400b431b8636142a774cdd70fdd3b9e1e486088a7320140c282b70a7209223b4c977132100460158179003a00443b44d358aee253469a81930359037e05780df00f534d62bb894d1a6a014a772c2a318dd3b8e31e88e49dc305fc1258c6d056e218462e88089dbb3634127807d1db937be2a78dee9dbf25d44c84edd8b3e0c8c334879f0e6a0fda457c183115d3b6e55a8dc91db3129433a4ed7906a09944514ed584ca2122769c02301a932961108ca49bdf0c8c2cf8c611bdd3b4614a8d9c93230a5c4c84c85891e1c42457c5b9115e3212767c47f0cd526ae4d580751c21364e2ee8d9293770afc4dd4e7b854a39ea766c8eb03063522765c13b07553b260768c2a9d8f04fc0408487140d3b163f48269121d2d6e0468b5a9d8702344044949850a25241fd46cd802a1b326c6c285052a0a5c6c64ec1966e3afe4af88a09d7b0fb405984229cef15b447d4e718db21b3a6fec3231bf92ef673b862093072ef41d38bb5041a260a258c4b11ce13aee52988208c170afc16389c10c15016e384870d0da21d6c02d80c6965308941e38b290611312e5298c4a940f0a4c1858a0701e1274e5298828893b274c18243bb893a0eea68ec2bb1a3a29c42588eb98b7e19f275bc60b04be01c47084e718b8a19ea53ec65914f91b5e36b83aa9c0734247014d1f982239c468f4eb58cf237ac7584eb388ee0fd2758c46d09653abe19383fa8907120c1e084e29ceb065c1224d1d9a3a19e473a86769d5b16c41c44ce38266338a6facd211299338e6fa8ce29d570a8448a43cb87160f2a754c97111d5389e2818e26956f0f9c55b4ea78ab6148a752c12109a5325e1278183191129764ae8abc9393158452e49b59d4a10e463989c9136a04a4269837f09320ce464b4ea59456193a3bfc54f0b420f0c3bf4ea38fee10e43ff4a5d8a022972750c05d09c53a7e1108e9d964a3a6e4e983068d070ecc1d88682940716841108a0314953a6609c829306093a5e09c8297060925ee09c848d12f53a56415828b10213a4e0ba8d4c9b7b153c1918dbd06a53a462d88c1280b7016c2714e0989323822747c5010f3925ee14b897a9d1b16dc4074e8b90460c8c40b4cf59a1219ac67a83aa9d13386c0138e87812a3a16127818302f51b7e36f878e9c37022470d4e29855219e433b8bb31c510dbe2bb836e9d07140c2c84e818c7a21ba73fc3c3112d0dbe1ee836e9cfb022473c4e7b854220aa73cc0ad01a303440678063116539de1de84e293b3276444f855111ed27662a5854313b13946011814f0199050e0a18e509ceb16c424e8388854f196415344bd897a34c609c82971a6139ce15289149ce30e7c7384ce586463392738c3371a3d39be32c86769cdb0a141264e6b8e6a1d5c5924e69832e2582340c13f0d01399e32a8ba29ccb18e444c4d2d9a5a2032731cbed1221349e0568d27063a009c4f74a5787ba2e82054c0a914ad2eb632d8bac9cc3197c6374e5f82b60524029406180c2040a6a2cd45121932466488912926b158449a4e5d8cba13343454e5b82560bca72cc0a701a1395e0ca80529cab0afc1824e538046014a728c14f00a5393e3e686410fb90a9e15386769c9b20842db83889c97194c3464e49929a24aa723c61b1c8b01b430e4e43893e3722720c65d1bfd38fe02988c3016922de46188b69c7b13443494b6796ce18dc31d8842944736645114e3b832e156271ccb5700a526664cc86371ac538de3f586370fc52b1e2198ac69833065c60c4e35927a230a5e2c6530d1514f62f5856117890d2629e83490a6d38062498e009c6715842f5853a978b2f146884e318be2141429e4e2f8ca6344a716c11715a538ae24e84b117b938a624e84b11b91389e2da85249c4b388c318863311c1388e472863d1205387e15f86929c3b196c38f435988120d642064e198a0218b2704c4ab0711381e65988f90aa22282659c5530a9a22721dbc3f1076e0ee240dc65b0bce1a4a3b5c65d1bfe148a084c42119661dac266881b081104160828109023a017c0b54e01893e0e2251cc65b14712b1e1a18ac69bf312946fc4dff866a0e226fcc5c514a128e62f88a389be719e46f584991b9137362f58d109b870f646a84d97894a12546e44d518bd6157c30d4d418cbe)))) (q (q (q (ReplayFast.packedGroup 6 0x7d400a86350e66044c1694015802a07d400384910dd6074c08987328dd7124404087a50db603d40eb8d84800f00544c8830b0e0e25d46ce80068d831c044de44658d821bac23286978d2e09f25a3c6eb08ca26f24c8c0150442001e0038f0113212c9e68087a50f461abc3ad80131c5a33ba4c8c6eb057e119413f80730dd609323b7cc6f1011074e76781d30b5b16b433746eb8546201c4af88088d8323a447a890d16ca244234bcb710d1916761c983f288cb197c59341e192be24420e9c21f0442342461a8191027a257c3e1419192be2232088c95f11c9001e00a82bf1e02001c0fa830b0e0e18cc4ba81110cd5001e00a8f01000e0c2c383863312ea19ac15f8111968e382a003c01504da0afc7808221043e18d476f87990f4a1e7c3d186af0dde1cd44d4875b00262af456982a30c6218cc0888113022e119406280c319e2001c03e8d8708fe064424785ad07e60e4c0f041919b0e09f40da86970b3a074c1bd86a10d821bac0c846979b0e09f40da86970dba063c3b786bb13213b7e3358b47057e18cc7054b478cbe19a440685a9168d382e2428e0a9b0f197c6c3880c9c17072c380827d16e219a42d4868d101a2d1e5a388fe88ff221423f88908d2f1a5c35c8991805e0782380c26d05463c2c4068a851001078613e81b51c16078200ac26d1e0202e46c58701002a31b4393c82d017a20a200acd8b1dbe1c1c00a81f5061500566c589790e660054248808113221e943cf86af0db61cd406380f507f6016400283930e4d1c06134870103ea25e63b4830a8e0309a4399811309223c0431a82d312f20c2a169c49101020b4c3808cc90d9e004c06380590d8511fe542888288cb11fc2324f2798ae0e444f04d8b8c16362a792c7c70f761ee432f8a848b47123c2d14f23901e2ce44124f21901a200440388051b9a1ffa78fc29310560a2463688629e3b195478dc65707113c66012806e9e2f16c46974f098cc23c2278acc6d10553a5674a8a91852a2a42788c657092a304252cc57714b13c3e32a838896df12545b74a23944619f2786cb3911a529660138a589e17215c15187fe9e0318bc1be4e659c4e20e2701c659054a19ea54fc2171571247e48f843f0ad62a7c70185af1935247e21f862b0a06326c48f4e0387d2247a633c5710306023c6334d99854226ba340c3e90da90df61be863b0d0128566838a1503b9359e19783889a8b1aec7804bed8c561b521becb3706f9293632088cc8c170a8c15087ec86fb182c1be86370c76380a4dac6cd036e09ba340ca4d108d182e5f6837d9e161a0433f8107136a3c2c4e2895f06f917e6201867886fb19fc6a286811e16182c1be8e3b10c239940838d99068a19fc5298d670aca17e26b3cd671a86153c14385a1044218dc5c088ec9e17257c78586371916234a785c2c70c6e322c4804f098b0e0a02203c6290caa195c2034f03812e0aec1284bc785722f1a305c60b0d013ba64af88d4968f060c5a3437b8b5a16741bd4edd8cc21c7a62bc47f17712ca60bf89c2949b19fc31b8b288d031a0452686811dba2c5462b4edd8d022fb2760cbc311c9262615189889d6f019c1da4e7d85f21052721c295101d1a064f486809bbb2ce44764d65811e325a6b1c2a302151a0634089e50c6e322c6b14c4f811e3a12340cd6506fa02e431b863b1bba115434088d3162a20ea340c63b0c6e1a044828b1510911a0631d86370d0223dc58a88408d0318ec17c8c4f082a20fc6c68680989f0b1c31b8d8d1c86121462783231d81390e58a88ec9acb257c6b24b4b8b522d2a6b2c6371aca10d46eec64f1926234c16383829acb19fc6b282c71a89352e2818ddc9937124c72144079bfe101a5b3cab709422ad43ae8944944716fc538437d993629346a58c9b0cfe288c1be8b669cd7009c6444a239446326c31d883a9c77023c7084c9b944619fc6a58c9b11ae3a242188e629937288c6a58c9b1c6f11247444c9b9cd2326a6a5ca230fb61f9c6a5863719261f8a6a5c42f1a95152e2a585431139288e33f86370c76288c7318e0392062c544234a238c7618e4163867f1446380c2ae8f0f1c6d380e3f28f0d11c535e604480ce94470bfc4238b671446211421e876c9adf043c36642c78c5e0b1a48bc285122e2ff2696ca9510111ad63a586b50041315e31b89028f2f08844e942c7858e1e5c526c63b108d1e5e52687970cfe18e431d8b67144615946bc8d6f18ae04d441a883f17ae121c73542c7949a19fc17c82c70c6e398c481819712ca38446234ce988660c72163ca4d0f2e19fc31b82c719d2324454a8c8b17be23b44028a530872121c412889f05263a7a674caf51923192c2b28998858f0afc1638eb6949b18bc31d867f149a2d9c6458846949b18bc31b867f149a2ca67318b151205293664586370cfe32444cc8439113e37bc4f488f68f2f3c2c317863b0cfe1e5c5b38a2319d2211a3cbca4d1e1618bc31c867f0f2e398c73e8e031e062bcc21b89ed14fe088415f88f11d3a228a3cbcf0b0cfe293431786390c6e39cc43082c70f2d2936785862f0c7618dc33f8e3b1e1618ec33f8a4d10922d9c51189db0f52210441a859f0a9e0c8c28587630f3e26447748edc949b3c2c33f8f108f2f39cc3cb8221149a2ca23cbc86115f62a346968f0d11c2237478987971e113c4e1448e9d890e04e474e4f119cd2) (ReplayFast.packedGroup 6 0x11b4756434d857e00041a681fb08fe20bc247c63510c111fe00082bf07e211fc42482a50d1e1a347838deb099a179c71584b288ff000415f83f108fe18d448782a502da38a4758447f8c6a243c1528dea869b07ec54288e711c6215c1528deb0cee3bb478341fb8ca6197c4314113800a1ac205dc65b0cba24244728809069a372201ac8ad017500be44687c3118237241c589e080030afc7808001005e219416182c50582212c01a81fb122100d6780886505160fc405c825d0e022bd459c8998805f00d415f8b19022600d4134802f0cb61974313847f05160b0c16282c115a22f7441b88330f62210439e8751101e191c0c285c90a7e148223fc72f0069044e01a8001057e11fc247885f11de0a2c16182c50582383c0898844891f11fc01a82bf0baa1aa416182c5091d1aa623f85d504a600d400087b310a2216463188828bab00d4134802f0c4e0004378828b058220fc09f84851c1e18c4680864710861e7c3d1853f0bd61cd43ad83f309c60d3c5d38bcb106911fe01a82bf08fe175459346858c66238a2eac02f057e00d44de8173898e1a442f580b302e50f462ea84c7069a1a441e887f088ff000423f885f0582211223fc03504d200bc00082bf0de20b045d384178cb619745ee84c7069a1a443f783d18bd60e3e399809902e50d3626383d3094e1a4427d85ef1129061e44a84a712dd05ce26386291506379201ac02f057e0d340008861058a0b0c145865b0cba19941f882f901722ce46d2825d04be061c04c8077071e2f0c1a38e23017a257c3998417049a093c0b9817502fe06840cf8183057a193c057838908aa014c1a583d106d6015401a839f020604b423f8485139e332436780c5160e020c1d886b088ff23b46ae88ea82e70a2c0c888ef0f8222f409f848502e619aa20bc07d185633ec3678b06871f0afc1a6802f04be097400088610516105c59c838f120611fc59f8ec3049d11fe0ba81831aba23ea1c7c38f0c95105e59c847f12be105a23fc25d1b4a218432d865d1b9224241e98b3f1d86202412784a7112a06840ce84fb0d0a379a0b9c7990f4a1c3c357830b018a030c02c807d01061a7c499824f0d3605d40b9434d8002218416088470582257c4f4864b108a21042bc8def106900be00082bf1e020d3423f8865058200ba23fc34d057e2c6423f448f851617f408987930f121c3c4ba8ecf0cd6121424788b1110a30f43dd87b918a9044e13486470226340409f848512f21e943cf87a3139e1abc39a875b0762004c1f984e3071a0d3c02e86a8964f18c44c84b19978626f6321834093232ce44804883827e09a4780897903ea220c01e8b2692f309a46814883890a04fc1348f0115a6332438387551d42341a11cc54704711dd6347868d0996349223fc2bf0eea220c14582c108fd220e397834c8eeb0d343ba8ba68f7309a4684813d186627823bac2bf15091d4613487930f121c3c4ba8ecf19b2168c4f082fb18651cf614582690442169433487a50e1e0c2c09a80148e5f0004378c635105d0d3600082bf10c20b0c16282c1069a3c04425891104ba218414583f101721bc4380c8f5027e121433589cf0f3e1e8c39a875b09c60ef43808b5307e601f418f824f167206840cf83470c9e0dac22a470191ea121446487c705f2104421c88a7078a1a8c3a884c116f601f462346f19e02244457a88e910962ce4294c63d120d0e3e038838e86eb257c422434d8002218416082bf069a14a41a6825f013221841ba86f117861b0405c828b017a05fc399824f1a7e2002378c34d04be0dd433282f917861b0415e8b2c8d83097c59c8079015e36d431681830a0e0e1c2c48e3c8b5b1624283459d84be1a3c20d864c8a530afc1608375051611fe41f813f090a1e144e74375950a0dd4232c25f0c9601c412e838f8342093a1bac83d0183322c060434d908e2f0c1a0cb391c49077e4a68f18808f085c78c4015851619a43cf87350f4a1bbc09d8ecb0d760bf40ef8015008d0bf60df81bb19da3c9a000c2bf00023c0446481fd0ff20a5c6c041fd854639820b8c9a91631001e03b8a7a8003000414a82971b15000600082bf1e02001c32f8635005f07ec4254007800218cc003813f026a0afc7808701000e04d415f8f0102e200ba0fdcb3915ed05c615f8007026a05c45ef8a850ffd05c615f8c6e822718c46ee40bb91061ee44f0403f891e16b2000c007026a00046c5402f98de203200ac48f0b39000600382fd027e04ec098813504da0afc7808001168e16940b8801515a619a40fd81fd0b4a1e643d2879f0f421cf437787350dc2077c0ee86090c0a002c1c7802f0d721aec378872f022600fc62883f7069a0d0405d8412802b005477287ac82e30afc00a86c0808f077c0ee800b005d000600382fd057e0b243208f01026a005409f813b02623c940b88ecb1e4a11942d2870108fe09f40da897900023b3c68485a30e21000600085a5008e1dd43d287a10dde1b840ef8cad06ea123c1c78a890c1214a42614465839611924bcc9791d9e3424642866e92f31e94377869b03be002c0ee46eb81022d4a0c8c1911115001e05c8f01057e001c1348d8105a50f2603b828285a700544de82a3101a02f440441d384d2098c73e8846807f00fc0fe8ee6822700fc0fe86090c0a0d3c1e440158cbe2cec6c34007800e25e4003826d1e02)) (q (ReplayFast.packedGroup 6 0x2c92088c0bb022229d4000895f056e104464589e91b462b7c0d4cb7f044206a2088c00114ea0b440888c2f12be23bc11085a503530c0c4bb89388223190c57a811111c627a46be88df1bde22620b8cc8b16e504f60d4806e827733b419440bb958e02ec09d80011016243c1518863056e20ac31988e7027a242c11083030e1226a43188647120a154c2a68b78827b36944738e3f009201544a6813d11e604fc4628253060a1c1438486fd0da218c41378271120a06dc6b7898b125504f644a84c712de0bec2d1849717e504ee000888302e21fd43d687f9157a1e1c3c987890dfa1c3c4ba8305060604c409d813d007e182c3f8893302e707cc1374171910618cc15b82a3110600040b887b905fa2b840b988e285fb0be4618881510321ebc4908ad10c62191c4118da5104a14fc0c18e7482e700043dc8ae10f8222f44458da51c7e01540b98669009e2dfa0b8c8830e7a0f440b888dd1b4a38fc02a8c2f0e7a1eec458888502e619a42d48ecc82e700043cc87a50f3e1bf43878735060a0c0c5fc82fc82e305cc0b888c3098e1a2449e85611c4905ce4de817315090f46151873d10b23c2c263817107a21a3a583c5bb0ad6186a441c8090546218415b88290f8622344608ec3049e060c47d85a9000219a43cc87a50f3e1bf43878735060a0c0c5fc813b05fb086476582fd04dd02ee05d890f082f18d442440bb8176105c42fc6350fdd105e31982a311060adc42f84171749220e39e80dc90bf000431a880f15c221123dcc81115c2217a20bc4c70002105c3dc865d0cb61a1c31a8bdd11060bec2c9812d10af25fc33447b9882e131c17c8d110c6a179c2f782f3112a049417d87b917b9105e5428635082d02ee404884705460adc41486410002218416888f1108e2b8c484880905f2239426380bb10ae197432d8dc905f62254107853d0f6718fc48140bb80020b4447880bb0f652b1e5638bf08b47168c24b896e958f2a2c0008a750fea1eb43fc8abd0f261e243878975060a0c0c098803f125e1fb20b8c2ef118622544b78477092e168c343866b0f3e05c449e4a8b94ea20220c3c89512de061c24b8dc90cb6168a541c577127925e6604845909f1248600087930f121c3c4ba830317f204f2441c2fb07a6231c310486b8c8e18c44218dcd158e2f4242bc4c71a22179c10982f3112a049417d8dc90f730fac66347b3950a2e9c4724751874a13ea39ec00105a1168e34585e707120bee2538c0e827b168c76782fa807f00fc767813c8a53243c67d88f081e30a2414980f110c9016e6a283aa80030004780805b0e7a322c294473d8002016c78086331221123e04c8efe81e331b441640e7826a0204078405781021abc02b80c68003016c78082bf00022f0c4744057810204d435786db1dfe03c407a80571add0006780805b10960b04432800112261a9415f83f10ea235ec152848f01ce37ac39e86768ea33c0402d884b0582219400089130d4a0afc15286791bd619dc24a873d976636b236bc0590d61007e65a801f0dad016e02d81d304d20afc2328b3912061cbe31e8ec08b5b1a340388079049e18b40c185ac818302f4762405b81823c04352805b050a0afc2c6472b8a82278a380c80b05263c52378c2891de11b5e39584c081cb0b0442440c18002016c14280c11e3e202a060c0ed17e1016e02d80c101c91aa632585c98c9a15e422a40c18c660302237c46f0c5916363468679177e37ac33b85810711123e1528eb4841b163410685f68183030423dc2bf068310442328340877737ac33b85811b910d3609f80811dfe39c42ea40c19e021a9415f868f0d1a0eec1a68861058203021ddc2bf108e0b04430834d9af611cc152827d1bd616341c442c3857637a2072c05b0c66016c0728001121e08e615f846481cb00046aa405b80b60b0415f80e5107a11944de88e481cb08e402d82bf05820b0c1a683bb057e2f0c2fe8f010d4a2a1441f8837027e03943f7808108f6203c247859d92423a3c48d448f810204fc4ad864715d608943c98d6f0db6175223dc5fd04421afc545892112360c7c0c18ea681cb2a1441f813f0bfa039423b8e2b143a20d423686bf1ded11b629f847b1241039615d8a85107e04fc33d848f08da2f7426683eb01ca11d2236c5fd17d616dc236448f8bfa12c42e5846d92361afc40743bb857e0b041a68bc3108a293c3188842869b3c043528a85069a0eec2ce879711e2341c38486d104be026454a8eff10110eee78086a5150a20fc09f8e4b0d1e35dc25c84cd09ba1d7c3878c77101e0ae46f686770b022f721a6cbc306ea211a11cc05b05820afc00088e7178621220fdc4cd0775016e1a6800103f60afc02d886310ae21845428859027e123c417823914a61afc408405b80020afc02d8c7f1382239a02dc34d00b60afc00081fb0b91037631a883e80b711b400081fb0f8a231442488f305920b2c09f86a91cf60a8c63b822110161c3404084871d8e1d6c02d84dd08c61b5c06e46a9800223cc15f827f01ae2d7c636880b10560884763446d800207ec15f8a8511ce0a946f586770cf209f42c38eea869b0afc1a6846d1786238a2eac48701e111b600082bf18fe11b21a6c2bf000207ec1a6890b10be1726152827d1c9637b433c858d10d511fe31a8908869b257c15f8001069a11b60fd88e710ae0a947838deb0cee) (ReplayFast.packedGroup 6 0x154c2a6832d0e261c6436486b7004200f4050413d8002005409a83bb00b204f40b9879706021c2436880ba838706dc0c586c482e7389478080150776016409e86a50bfa131c542868b05de1fec2fb413d826a00042d1813d060a1c2431886d1120a02ee2478cae80b30eec02c80bb02e6070c34241e7918e018c0d841c39e021a9400a8081098e1a2c0e185f103ce302c363852d1849079e78086a5150a230c2638df9094a0f5447c84f709f610cc46380631142381c1918b23032e2d320e1c631120105ce78080bb0d4a0eec2538173149e17ac17782e90d1613141c485b10b2a19dc33a84e70c42079c0e14173877602ec78086a51c4a129c2638c3b02e60e2205dc01500b204f448580bb0d7204f432e865b182e131c09883948177005402c813d121602ec35cc63311cd1a1e46187748177005409e8dcd01750e5609e80bb8c62241202cc3bb1e02242402c86a5017613145bb81f2817700541dd8f010d4a129c040813500022ad476d80bb0cea179c1ef84770c42085c1c7c74f060107ce0f9834707e202e424a8f11098a34cc52889790d16230c307861100c613dc22c8a7306d507ce2638c3b1db605ce24a86e280b3242446087c3002a020409a8001121e12440b988e507ea1ccc398873b013a1bf438786af0db60c0406380f500b200141c7865f168221840eb839500621ae413781f30d590e3e0008015026a243c248808112120fd439d870f0602085c1dd838f0bd61a3446183df0c4214ae2c98b40871f2424712817382e6131c61d865d1b9204c400a890f026a00041c7875106010e3e00a83bb071e1a1c48184c7187619746e483d30922085c38a8bb50a562f044514173877634ec1ef8a8505d237342638015121e218420884911182094c09a80010ea20c0438a85930cda1e643d286fd02e6015a1afc42906be0c723a8c49101021d3e54e87068e2b2a7c56746e39b9a131c5e08ace8a57164c2dd88fb064615146dc43bb87762e9c24bc479108d0eee7808015092e1a9409a800107760c143848635135221aa1ddcf01002a125c3528a85098e2f1417c8847077604ec25284951b9217c43d943bb9e021a9429582a50775125e09a8001092e168e09a80010032243a2cac5b10e4904ee09d8a508a5712541f5847504ee19e2253c5bf1db1127631a8844892f18d400c884888f3190447243a9863a06920c3c015027b04d4000801882630f4c2f585611bce1a4430d88c70ea104062c985a91cee1d1200cc7690609005600c82690172005406080bd1a59005600c80b9017a005400c81d304d2000478083f1017220244788a75027e121415b8727139e31e433584b912121e943cf87a30e1e1d6c18384e3042e0ef45dc807d049e060c47d8c3f0646040418f88a308ae15dc5d0834706d104066d28e3f00920fb40598ebd00f6117407b80f903bd005600c80b9017a00640e9826900023c041f880b910121f0c460888d14ea0a8c15b88610e4e04044848c790b4a088409886690f4a1bbc761824f002a05d40db81dc820320246d28895030e0ea476184a7092e04041278dc90176179c1ef8241027a24f20c3c4c7030e38fa1d4c979098a132c029894d07be1d3c22c8a830aee077c2f3874507523722154c2a905d216321cec2f109a104ee54284c70276047c5e2821305e504ee54284c7184e252c5e284fb0c2204ea0d2c3eb099a25aa09dc39d0769006609d81a51e0200045ef8a5d101202e400c86a507e2257c3258807060a1c2c38686e10eb612745fe88010d52104423c449d900e200433c8deb08ee12cc59284670fee158c63e44799d4627a43bf88028653257c40342fd8b6a0e22168cc0d155e16c447c42c3823e0bca0d2ca95003104ee78080190d4a0004161813b1012257c40381a50c9a112c3fb822113d2322c40182fd100906965fe87ed1bda307a09dcf0100320b0c0008abd0f261c3c168813b100e245c181892f04421fb209dcf0100320b0c55e8789144e1a941f8832900fa04ec3fb852b07b222bc2bb824f10062b240ba8a7308f2370c3128347034a0daa23cc5930b7e17846978805098a17ac5e2413b9e020b0c55e8789144e18cc2fe84d70d4a1ffc79084c7187604ec4018dcf0b26127433a43298bfa253c78082c30d4a0ca458084790fed14ae2638bc1187612762528a7c88f30f642bb8ac908f20fd41fb8477063e29442df8d2f1a660bc4461894d14ae00946c444798aee0f645538e3f178209045b74329980e3acc33a42d19e020064161885e827737e47888d2e822330ec1c440bb9b92230c32d87748107343c17940198222202c00c80bb188a20ac1688863111e1f144af890b04420ca4479813f18ee1c1c38586ed129e289c37083d10696351c47e8bef0b42093c0ba8d4d03ba24140dd813b195e065c59c86b301322ba446189590106015401043d1914a1dfc77e43298222202c05d8c451056257c48582210002322c6be8d47120a229447e82fd8b42373c4be83028033044405d82fd11e604fc424888f118a00041f8895f12160c1438387090e1a289c371875b0c82120c4738439114a0f0c59284790a56149c19488fd0a9e0c8c5a183530b2a1c5400c43298c82239c21c81830ef90bf64248af511010b4632f82e91dc9044605d811105a2322c4c242fb85d20972168c95f100e00043ff8ea315ea20045ef8485093a))) (q (q (ReplayFast.packedGroup 6 0x16c2438c7d0972027200cc00b007a3c040048015026a00041f884390c9627a400c8c6b0d4a31f425c84cd0036121c04ec9d50609006e44d88eb11de0274110801a813b208415c86771bd6393202dc8ed0e7a241202bc081131900f60048c8b0012192c326844b15ea0054005803d030e31ac4f48a531b462f9c040813500020be45c3863d160235844a9403d80160024326844b15ea192c00a81350002238c44c88e1003231ac17c89e914a6237c40f8d6b00371684180897d1b9d003615289ab1df219da005c95f0013002413481d3002a020409a800107e202e400588f1090e00340cb8b39195e02fc17488c310c2006c4848b3f01821e5c1838f130e0e228c4a780250ace0fec373831f06e202cc22b401b8bd615844a686e70c45003600a800904d2002c478848703a604d40008f0107e202e400686a514a61c9c00d890918fa088425c8e9b09b9006e481808107e202e400d85930b7216c455a88fb007a230c0b98457068e0dbc4518545169100f63478ef908dd006e07683f1017219d401782f11186253400d8047007a3892023c3dd157100f622e8ebc805f2efc12f868f02522f0c268400d801209a400a800b11e2121c0408135000202e406085290e0e1d5418384e3001a24242ff8d84801b00540048269001623c424380b9018204d404085290eaa138c1de80010e0e0c1c10b89031e02003431285931b09003605c85770ada228c47d8323196e3b842d48726801700240e98269002a020409a80011e0202e40058909001a065c59c8caf05d2230c04c886100aa2cfc06086a514a61e5c393803d1b2e29442c98b1511ca25941278175030623ec2e7837f07aa011c0f384fb0d120204345853b09720cf4209873f129e0fd4240802e808f14fc2b38b49114500be3a187410dde078c0ee80ef037e06dc08c802e807b17c42828e671c621a2c20f8348801b0024134800b03a6369400a8f010172240c00680c10d4a00f45f0868b098e3b8a01ec00903a609a405c8015001600340608f010d4a00f4461805505d22184529872712121e5c481888d11821f0c040867508ee129424a8dc90afa3acc040813500021cec39b86db01ce03d409780db005600b44f086a10bbe070a01ec5ad04bd003648488c10f86020409a80010922003417488c310c2015461e8c5d18f21e9438786db060e03d4097821d0726016a006cda51712131c712400b8012074c00585eb1672158471a400b801209a40e98f011206002c352868703e60f7c1208ab51bc63b6a005c009002a020405c80c1092214ac00a80b9001203042488269111a23043e181d3010204d4000800d0e5e0bc417488c3129a218402a83df0e8a188429f85770ada175c45188fb06460fec6dc873b0e6e1aac08085a70b321b6c4aa80e701ea04bc28780db13c2002c0be816f031607fa006c0b9018209a40e982170e5e0ba446188610e8a31742bb856d11460c8c47d4009802a04d40008009001a0c143848bdb0c6218d436888ed017620fa00dc68908ce2ed4259400d802a002409a800107e223c401e813d001a17f418287090e1a1b443ad8eff1366026425c8caf18f9003609e8f01002a002401e86a511e204d4484800d149e17ac68782ef0d1612e44a685eb090e0fc451888a31a3e23ec66f87350eae158468684da801b005400488f1090e020409a8001071e00341a388e500120fc405c84571206242409e8015007a23c42438081008e006c2c985b9156a23ec5df83f511861cdc1b789551b9e228a00dc909120600344728047027a3c0400a8009007a1a9447882f901da02e40b3867700ae30ec347868b05d2230c2eb886100363724234862d12c6141a02bc46709a20bc4094825e808f0054004803d11e2121c4608081026a3c045288c870b26170447d882907ea086410f873b0e6e1abc36d89551dfe031c07a8dcf013a044a006c909027a094c7808015001200f435288f1090e230404081350002104469d8055008e0c0438287070e121bf436c894f0da2175407a83fb1dfe035c0878393001a028436586bb006226d443082e91af5011e780801501da002401e86a5027a242413b8d3b0822094c478848711820be405c8167026a0e4434581d70b8216fc2dc8611105223ec10c80570e76337c451803b008d075e09e8f01002a002401e86a50d1e0ba4430868b0bae30ec10b80ed04ee34ec02a88f1090e223446087c305f202e40b38081026a0fc433b801b1b92117c1f5838b01323bfc1a686cf0da6036436c894f01ea0fec1c981d68717108c214835f08ba0d6c312401b842e0154243888d11821f0c040813507160e6c1d3806f0036031c36786d30db2175407a812f01b6075e15c88290432075c0e6857f13c10e4610b80150012242409e80ed07e213342598bb50d122f0a13bca51190e16c455a81738a0e309209ec015001223c42438081026a00047808497082204f44848141060a1c1c384870d0db21b443ad85d501ea3bfc0638b2509ba043400284630d6a130209ec015001200f424b8f010d4a03b41f882f900b204f42f58d0f1cba12cc4a68bb4827b1ecc42340e9929a188202cc67914a22ad472e83eb099a17bc23a868f04ee03a4179403d91e20204000890f0a521c1c74b4009802a020409a80010776094c02c813d060a1c1c3848633129e1b444d483f707223bfc06386470012) (ReplayFast.packedGroup 6 0x20a089c5eb098e397461d81311b9104060048908803700144148809121e211c0c1801b0b2616944848b310f65006e4148293026a006c077c22115b1006e4148293026a211c00d848d0cde1e943d1870f0eb63a5c26e84b91ba9006e00088d7030624242b68d4b01de006c47840ef8c4e1daa00dc00111ae247c077801b120503be5ba8dcd0689006e000884711ae149c18e805b08f1001654a801b01de20ac4af8827009e208c2cf80ef10560004002801b009e208c40e8107104204fc4af8101104d043e15f88568203094c04b810b1b1a093c49c81750f4a1c3c6ae8305057e3c8a077c01b01de013c4af8b7f1216168447e40f191b216a446840ef803600140778cdb12be013c078865f1d2a043c09f80ed012e042c1278175020231dc383870b12ea1b8433483d0820323e445081010f4a1e7c3878763060a364415f8990821f257c083800111e6001c11086690f4a1e7c387876319720afc6ee80971b06093a086cc77020b31ec3bf40f180360014077895f01e204fc0838cdb01da358c04b810b07d2325c74a842f0d820afc18287070e1625d4370810112720f42080c939121503c6002801b01de013c4af8107000223cc5478007020e257c66d809714ea0fa464b81a9085e0afc36040a1914a028448240ef8036000446c895f000a006c027800111aa0a5453a82390351006e00d800109aa235a050c3c30a92183200dc829000a243c14a800111ae26bc04b824f07d2060c47d85a90142197432d8dc9095a006a050c0df0002235c316801b08ee128c256849b01f619b4478838913f61e9409f858901661c3c18284d11c3d006e47d8175081a0c7c6308510800b2a54002801b014200f4407884906ea03062d2822115b5028600d80a10009003e683800f044d028609f80a1018220ac5af895f18c60c14413870712ea249c027882281830004050813f018223645af809712be3a5466d890b114a3a7c320847707090306050813f052a0c143838975009e19a44af8b7e81430b045af8860803700144148847121e0a5400088d7027e135c05c80a110c20b04182870712ea006c52388fa80370b0414a813f060a19040008d950e0e25d446b801b1b3a242200dc183012e15b46a5801b0c5a14043d940a1812e0a5407682f90cbe0a8c4c481830ede038c4fd88fb057e04142d4830508ee312202dc42b18d1006e31386290cba14843728dc8801315843d9400596be0014430800112be001c004810711e620fc57188208013000441d88cf15ea2932003c8d5020e23ba002c00111ae211c47884a3012e19044728d9508561022000cf010002001400d80f11019000600282851e0202e4000826903a6001c1448861165a29ea003c00710c20a2c1438c4b0181001e17482d28003000400d8007000a1dc40e5805b0512002202dc0050ee2072c4ce4001800e0064000400994a61fb2000c0090142000409a885e800302840038009000204042fe810d00b60c2438489a90c6a1674323405b8012001c0508101021a384c03e85fd043a08940778635106e1fbc2ce84870c8e2bac31987910eb6016a077c00901de0372086c001000a039c149822102190406077800701423c043528009000a0a140808a210939040678080070d4a0024002800101ce0a4c080810d942e2af2080c217050a0a4c0e781d5157a201c40087890f223c1c513875b0cee11dc60384e30bc233941de880517421fda077c0070012001431a84a881433c040038009000a0a14050813f1bd20372050cb5b01423c040038005050a1a9400480010bfa03bc1848709135218d43238ba71236154c0fd84b1106a11b45ee40ef8442039e31a880e8143001c78086a5001200141428635014102ee7568676814321146ed8f06800f0014003865f1d2a028443186f10009028600280070cbe3a540028a990141001e002801b000e028443182891015028614b828b0fe1001e002801b0142202c149882b000e006c0508417001102860028297052a1fb4050800785d2001c54940a1800a0a5c3f786350011016e08686cc807b390c424402188ce31f2004c009004200141f880b9003600f402d88610512192c74685c880b72cdc78086a5000a0fc405c8c6d050a19dc33c8ded12be27a432685cf08aa16046f8403d9e021a9400282850cee19e46f683f1191627a457a8ef9184a12ca018c1751405008600480050036202414989d2803735cc002401985d22702004c009000a006474a86f110c100660028b5f0e0100266c680059e02002400282691222257c59b890d114e00645298a95105a20346458221120e15244f488ff0b4218f45ec88e915ea23d200ccf0100120014134891112262cac0048f01000a09a4488895f166e229c6f7890c800b00247808005003218cc58b8af6803300247808ae7000900562cf8ef2800b3c04004801911ea04fc00a890d00020c1438389751222006c4898b1d027e0004182870d0eb6120c38486d10e0e253c36c87051e02002444888c90102121c2ea80f51366031c5fb8141164a0fec231800500421ac435986bb0de61c44018832d0b3606e42ed86dc80373c0400488f5090a19bc51f864a803300247808911192200247808af512210056780800903c1002e1748bc2801302e400480bd001200f400583f101721aa2005c0091916002c01e8015026a00041f8801911da)) (q (ReplayFast.packedGroup 6 0x1a080c635000d031e5fc8cf4813f00043d2870f182a0afc3188f0c8043008404dc6331199008626380b31d7a1b1c6578ce8801f18d441d4007800e003c00280210ca605fc15c864d0bf20922010c001013617f432982b9191637b433b86790b6e304c24a802081370004774400f801e2ca40024083945631ca017c48d1649003e00088d9000e0014000895f02fe31b446a893b10c2003c41d8c450ffa04d44af88d513d2026c00ec59f11a1003e0008a4d0582104400089e90c9a2bd44688083124e04fc4bf4007800e0012004c42b1799001e0008b2911ad001604f800f003a00240028c8b0ca6192c08389e90cfe023c12783e9034218b405f8ef90a0e37142c484d10d150016002800f003a041c3258cdb13d2257c6458007018e00bc41588231042205c14b80a18b3e36da017ccdb13d20404149822118ee1c2c370802f11fa1684050402f852600ba080cb8d0c99031e08c8800800f14fc00e800f000a00044858007100e209c47c8b7f091a030e0478cc2813f003c4f2801d8002003c645801d169d026e0878464805f1234098401d8002001400787fd103a0a4c000801d1dd1003e0048005001e026c40488290002235c32988e5026a0a4c44688c10f8602e44d782a510c2023c1f4824f02ea060c47d802f121208842d0809f11e231dc50a87070e1a06ec0df86ed0eb6078c491892500561a8204fc4a1128a1b5420686e5013d00be329808f049e060c1f4862d0186031c22d8101093200ba080ca5106b2006c77c40c78ca6023c1f4824f0306030c2048ab7005f20e4017839d1875030e25084a716ce103404fc43f0671026e002800111ae002417c89af057a0b9c53d80770e060fa40e2858f1a81006e0cb8e32801f20a400280090002235c00d809b1212088432983e5101204d4149809f11e231dc38586e1018610b4451877f001e23ec2a48e191205030e6d28e3f0092000446b89af054a218440480c300fa2adc07580b313f5030e149890918ee1c343ad870b0dc21c2436887070db2088400088d707ca04d444687c310a6228c63388fb0b42030c23b8839140e04bc73380db0e56240a061c3e50da9027e6d28653098e251458a8be11789026e3298d3b0482016433f8b1504ee20e433985e70c3a023c5e7824e803f01ac0b1401b8002235c17c89af00160af2007c3c3175632a2004c009001e006c0b8800113ca2074149801d800210e444b89e915ea234408688ce8037002400280010ffa1fbc4f286410ffd003e5568009801e001441488090012211c23c8847003623c404d829318ee1c2c3708707144e000446b83e5003a23ec2d0877f114610b406189030a82040400f809e818710b41f283430211027e1498c770e121b44061401f8002235c1498c770e161b843bf88a3085a0f9404c8a490f65007600088d70ca6060c00e829d0666399200ec00111ae0f94208829311e231dc386875b0e121b443858135108e223446087c30cfe02e44518b25124a11dc23e801d00fa2d8c19a862d0e3e14041d48dc8803b32d411080c717ee007c00e84c105921d2c3a4869b0e2206240de85db0d89026e23c853f052631dc386875b0e161b8438486d10e0e289c11081350002235c44687c307ca027c47d85a10efe228c2b3842d1206026c061810180fa32ec20540c3826a030a04dc3e50a7e026404d835f13c612e423e84dc813f156c3d9401b8002235c32984a10cf20a9400088d70942211c32982f9027611e2004c00111ae242442382f90012006c23c40599bb237ca00dc65300b2126441c8ab50bce30ec30e84cf129900260048846801f001400d8101013e0464007882b052631dc38586e10e121b4400088d91092336c452877f11fa15bc0c18d0511ce2c7c646400f852e1234098880f052e12340988819102a1ebc000881d027e336c40b8b250ebe1d543878975001e3a5a098c5a5189231da08cc0010ffa202c3f682950b4a088463b870b0dc2336c3fb83c30efe183430488030a7e15242eb8cd516fa201204fc0010232027c46c810711e5027e000809f103a041c410409f8b4a027a08cc7fd020e2002080c01b0202257c4854101803604044af88268203006c08c8131027a0dd42468297027e19fc000814112be2dfc46a87c1111622f447c866f0f321e943d189d70e1e1abc3ad821f0432193c09986a3075610bc22287771b66334c47188a1077e12ec646810119c601fc0c78698828300044af89c511a904f62ba85790ade1594422888b117a23e44508101070504c60028328823300043258575000d020e467842f11b9006e00288291012243c00d88fb010616a404fc293026a03ba041c90f003623ec41485a9000a202414988471212020c246866f0f4a1e8c387875b1d2e0afc16088610cbe027c48185eb0d26044e25c8cd2813f211c0028829121e006c47d8083101216a424682930cde1e943878e970582218409a89d70432087c3e188c102661ab439682bf0f461d6c357888d0202044c04f8c8d018a01fc36b41138cbe2394484868f0d1a12e426685e709be0f2c6e441018b521234149866f0f3e1d8c3d286af026a275c10c821f0a8a3644008879b0a1605dc1a8869d0189020e48488470002235c17c80b911e2040431f89030bd624f40898083068a0f6421f8aa714b6014c64d865b1a1d020e2f58abb16d214ec45f862718e2) (ReplayFast.packedGroup 6 0x2a1a04dc735037100660838e25020e240c00c8bc305c22bda00cc8750202234c00087e3013600644768da5116e22ac01181d781122e6a080c09b02020b244e14101820e240c4e288f701360014402801911da21d425081d70ca619e433a889f054a0ae42a8882503f604042c189a6820304041c441fb89420e842df8901184627cc3f141018ca6267a04dc9071e0221d200cc107120618bc083887509ae241c0fd803900322a3404d88b70092008c0448993014a386c739897104c2033453981a100d604041f6843b00f60c740758473085104061a3836b08a5026e26b8095116e349c1f48971009218b404d81010a0d0066483810712061f8c00088d3000a2014529882500322404353808f12e2247200cc90700721f8c00c800111a600145298771027e041c4818269060216fc2d885b9133e0e22180c039120e19d46e2847709560fa41c48c3b03ba09ce25c82bf013907ee43a8107120624140fd87e3000209a44698013000a20120fdc273120a041c4818875052e123445b8023132605d40c1817f059223dc41288d30b52029470d866f0f3609843cf83bd03421d8c61f850d063e27640fd836a85a709a4009c01312f50b26002818302fe26bc1f482bd14f6350403b89ad0e0509ce4028091043908e648a87e2820f259c11c88ed04e6041c4694273847223b457d864d0fc609cc0008805055a21d2139c23911da0a1422787e30002020443a82af05562414412849105a62d042d2890084730a1426b827311a608e415682af055620144828825090e257c480816d0f3e1cd41648301113e2d4c70b807d12e223da164c64f190212bc29f82c8860311445f287e285a72b7432588f70a7e15cc164ccc1113d09ce3218273055e21d41be890712e607d2139c64304e62014142890519b6227c71b87e3138a23dc050895f120109ce00282ad120e0df443a423990ea0a1400087e304722414139827791ee121453c895f113e2404191854f0b3e36e2139c001132a1f8a11cc9e910ea00043f186430c9a2a5440284870272114444f864b11ee0c8c1f987350eae08965928382843b029472888b683ff025c04888d300021f8a0feca09120907ee21d834683eb190c3f18007817a001a0f9c50115e105ce1f680a7084905b6246817280b305b402c86551071078e0ad831883c3112474341dd8cb6368434641d7887e128434041d58002001c46d88e913ca24420e7c20b0b21073624886670f46020435583fa838715ac4c741bd80ca0daa0dcc757134506a65868b00831f257c43b418b8fe60a4437541898dd61fca0c3c2a30fe505f6326843d10de322c4e541738b4a0a6433741718cbe09f4106868c82df0f74311416b8cc218b20b3c6330fb9050e14f8e6e828316a46fe413d82720a4c185413b84ba2d5c461413386fa236c00087ea82631c944a38bac82330dfc1c385ce821f196433c410986fe0e1c2e94013852e12343c5810f039609a414b81091a0e07d4246813f0c8e1ca469887a50f460ec408b86af0eb6004c271805d0c0224ca087c269052e042468381f5091a18bc09f810f043e18cc31a87291a621e643d283b1022e1bf435786db00261b0c569874d0982118c13981cd01e5043e15f86310c6a3c8a084c70701f725d439440f98892336c64440c7885a2e9a04fcc8900df10c45d340618c6a1f3202dc0770199001604b80c7193a025c12780c7000a145c1f480fa800b025c127824d018e016c1978da5000a0fa406f84090a3a014c2168367087e0d8c0308197033a026c03780f913f6027c12c838910362e22030c261036201dc030405b812e093c06383a306720e64002805a81f7103470e8e410c59031e1f484ad093604241c480c701f50426256849b1c3a0e2207dc097021603ec256849b0946037c1c489fb0cb602cc316809b0203162434540f18516257432340c78cb62e8a002c09718b209346d2824f050a0aec15b80f701fe050c44a83e902ea1024206831f13f6037c00280b302d6116c034806306ca0cbc0d88259032e026c5c4809f10360e2204fc65d08e9026e2688471070e25a2002c643088a257c05e809b000a1f543f487df0f961f843f283c31b7d026e43d886710ee204c43985a5124e153c3b2851280b7040c03b825f04c2230c0ce819f00dd013e0c1856d036500f659c81970036230c5858b57068900260038417000e00240058101101e00f441f8ba7018221141f2804f182a1c1c38489751352191c31886690e5214fc33588430b521fbc23b85eb1082025c2068e5d0306352c6ff404f857e0f9402787070e1225d44d486470c621ca429f866b10861fbc23b85eb1576025c20c8408809f0afc6838217009e191c318853f108617ac5d68e5d1bce2f72027cd070432087c09f88370f6220cc3c4879112ea1d6c02780c7105d013e15f88370f6219fc1368ad3022e261c0fe87ee80430b2c60e4009800e002c0048ba6803f0b2410c8cb880130be405c80210856131c1f2842300b6277c02780091c02196c542868b1296049c1098052801310ac26383e50846002427b811d003d013e263865f150a1a2c31682eb0b1214b42fb40218856131c1f2842300b630ec7008009178213dc08e831d07be395c29e400b800e000440e810110760084467809b000e000446c8295013e002c42a8dd30cd21ff402780f080430004080883b0042))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192c29f856f11d60c8c1fd873712aa1e542874329844a23cc20189b6844b00f447888f3055e3c1c33c86290cae192c4db824b044a26bc3268071079615e40d3845512823a941af422591e60abc01e88f10cfa19e4125864b0a3623ac32b865507121354112882102ea26dc03e864d089211444678329113515f6479857b855e29d22b3c1490461146616b8a6a89ab3ae44774173868605ca203c4311cf10cd61c7868a807b037401e829d814a18c429c403d91e63aec01e829d11d615342b388710fbe15ec2b388710fbe000446784d511e50a7601e856710e21f7c00088cf11e6060c19a84071c120a7444d85530a322084781857b90022f7c28145198572171c33e450385261afa203c56710e21f7c00088cf030600f447986551c4e16d400c85470a050cd60c1856710e200f43ef8001119e190c47983350a7e15c422d84070caa389c2da85038a0610144b844078a7e000446788f31c12101c28185c50a322b0c1c4450391e619ec70182b9057620846118800866b190c3ef8001119e140c13488f30a4628ec3ce8521066a226c22d88210b6a0e242a98221156e025c4008bdf05261d82281c8f30c56140c0478e090daa1034199845a8ad30f541ca403d81ba159c43887df0002233c04788ef049e15a401e85648ad323cc2b388710fbe000446788ef03060fa42b286530c5a0e0c29d83870bce08145e78dca8acf037447982af1c5e159631788f4897f0fa425f456387aa08fc2d883f70c390bce1c783d5040b1a34345861d1c8e04ac45f820511860bca2b0c5b514a108961598af90cf2172c78d40158b3e0c8c0e68015050a314a00ac225002907d604a81f484070c4c101811d00d2014a2afc08f0dc9007600e88d48abb10b4210410f854a043a293c57707ba2c820fec52703f9081e2938206841b149c4d641f38a4e083200cc1f3003105c62938170807b00f400c4131826200622adc52717c10d7e293835e801b149c006401b803600622abc55d003115563b680188a7b39a400c453b8a4e3be229cccaf003114de64980188a6b3a3c00c453393920062298ce67003114be2938e248a5b269400c452b96720062294c9350031145e72480188a0f149c57f45058a4e2662280cbad0031137e60c801889b728e400c44cf94be0062260cd51003112fe70c801889772f2400c434986920062258cab3003112be54d8018895b348c00c44a98a4e29b2253ca310031126e5e58018891f2aec00c44839a360062240ca4f003111b6645801888cb343c00c44639436006222fcb75003111765d8801888a71ea400c4215842a0062212cae5003106660cc8018832b065400c441f8a6600621a1c343003110662f68018882717d400c44018be200621fbc5e50031065e0cb801887d7155c00c43d58ac200621e8c55b00310f2e2b280188777159c00c43a98ac600621d3c55f003108262938208873b149c2fb43958a7600621c9c53700310e4629a8018871f17ac00c438b8a6200621c2c52f00310e0e293850686eb141400c43658a0200621a3c527068d0d8e29385fa86b3149c2bd431d8a4e0c721a6c92b00310b5e2aa80188593276c00c4277890a385a13ac5af0c3508e611f856d0c4908963b2892683ff197c34b41fd842617ea0fdc401080a0352017c139005d07d61f2803f8862102200cc0190592240a00cc03f03f621d400c81f511a600043f18e73120a29fc57d88ed12e209da01fc1fb10ea190c1be890703ea234c00087e315f623b400c8e73120a375c4028a7f0cbe22e444487bf00fa280412582a1104a07f401f8ccd04ea1e120fec1fb10ea07d4469800104721f8a01fc139090e2d146668cc90e761cd425f87070db61e7c2ea803f01ae290418340198592240c00c81f592e607ec43a82c906fa241c0fa8902803307ec43a82c912060064421885d0582234c00087e315f623b41ac81ff120a192c326834d08a2227c11288f70ad2146c2e3890103fa35847898804844b240c0fd887506fa241c00087e315f623b4482865305ae1934228889f0c9614fc19183f30e6e1cd44aa87570a2605d40fe88050272089216bc477090e2fa440241ff91a60b2448181fb10ea00043f18afb11da2174145827711a607ec43a82d7100a07fc4b842d786b221740fd88750592240c00087e315f623b414586690f461d6c16b8901090a00644218139154a2c9410b889f030634da1acc2c9120607ec43a80010fc62bec47680191086217416088b911121efc2c9834d120a0a2c242866b0f321bf413882d7120216942cf88f70a7204e406d80d90e8e2a921a6c2c9120607ec43a837d120e00043f18afb11da0064421885d0582194c325864d14a219dc2288477050a0ae415d889f104a201409c8e9f07050c261478d9c83f700644218641061224040fd82af120a0ab4402829b10ba23841648903189a08e44f284390fc6234c4e6889e8107020c682433d8922330211ccafd11c107ee0fd830912020b24481823911da24c4412824b049a05d403e89af11a635f444f83298dea292a11cc23912020c2616482d792be240a11cc931104a16841648903047226bc4698a75100a092c0ba82d7166e227a16bca3519bd01ce70880731e120b5a180c2e5150d0b2600c86351085080606c827083f727dc47b41e58a9e33020dcc48712a1041e0f282010389040618c831305be) (ReplayFast.packedGroup 6 0x172631882288b8f22b431e82288b3b0994134859c8a330f643124463898e00d2114c463119208a445e846d1182120415f8653071e1a2c2e487d70a320a94428837900820114021837306ee0aec61c82af10d2172c263813917f61d7c38785c71805172e23682cd8b2a2302114c5c90fae08a44498519054a21441bc8041008a010c1b98377057630e415788690572206414283af075a0b3446089730c9a0b24454844f116a121c6de42cd8442154c5ff87830e1e0b3441b81970ab216522e4c37900820114021837306ee08a44498519057630e415788690572206414281350b92172c45e85530d7d172e2e48643045214641578869000222a405c84631192194c1c7853305e61a2c33985bf0b620e241f384cd098a116c3db45c98a320abc43484631192001c46045198b9214644d788a88a33000428c45c988da230431a883708c623243298d1310d1167641b8e890fad118e317846d118108a62e4822908c622a42ce8ab707d2102c2988d668b93118c04788a888c7118c434822906f20ddc1b980450086010400086330fae05cc01a45c784ca14f441b45b98942265a2cec42d0b2b18cc456422988c621a446083a914c619243eb84450451118e23188c10752192a28cc9150fad118e1bc837706e60114021804108c616542dc88bd0a321ef2231c2af0b3a16b433c83b1075a11dc26c87590dc219dc2c98887117a18bc23188c88b730ec42ce83ad055e16b433c847709b21d4c3d3854d117a118c11f88c906220afc341459d855e16742d385ad8c5e00e22d3c6791bd6168e24a83888b3b0abc32a86770b2616c42da88bd116a16544438779144e1e545c14599894219e22cac2af06f20ddc1b98045008601042a689f70f791646226815f09fd0036006846c81830a54060402184c600820efc04903bd03762bb80dc8aff047c67040078172001a2b2c3cf160d13f62508cfe89af18dc599445789ae115a0b2c4d702c905a626b8168896b135c25a44b389ae12ca22dc4d708b5115626b845487c3135c1f044d389ae134a268c4d709a1000e27e800289f713ec00144f989f2000a27bc4f7000513fe27f800282bb0574001416182c2000a0a3c1470005052e0a58002829b05340014495892a000a249c493000513c6278800282bf057c00144ed89da000a215c42b000510de21b8002886710cc001444d889a000a279c4f3000513be277800289eb13d400143df87be000a1edc3db00050f661ec800289d313a400144e789ce000a264c4c90005132e2658002898b131400144c7898e000a1e9c3d30005127e24f8002894b129400143cd879a000a251c4a30005054e0a9800282af055c00144e589ca000a221c443000512862508002889f113c0014435886a000a220c441000505660ac8002887f10fc001451b8b7e0e22225c1810031112636f83528807121461442358896000a114c0011151037611f8b6a80bb35a446a401589c6137402e885a8007000c00a403d846a08a2001c449002a1f7c2bf8003002b005447840038a36200401e856510b20a4420188ef00062b44475400381ba21c461b80028807000c0bf85910096100c06e88710aca000c11982ab022a072602f81c88b23100c06e8871000622ec2bec23305560c422b7c2ab135d159606e8871000605fc56a451b800603744388ec91e0905c6174817081bb005406e44d5804622da06ec8f101ba11243ef410b815a14e206ec001119e2ca4001c03d0cca005447884d50fbe000c43882690002233c06e840302160af44d74403802a1594478410b8cca001400440dd89aa1f7c0018871021600544788269007a199406e88f505f6002206ec0150c5e23c2001c0030216259400a80dd11e1042e201801511e2065c06e40c7863e3172001ccf31002093c01e80c7119e12444108299002a000c4788175030623ac2d4856f0f3e1d8c61f85e10646226c1cf80dc818f031c62c8800818f031c01e88210b52271447540c7811e3aa4410803d0532146c3cf876316260fa4001801511e21784288831f081614342a8889b073e031a001c01511e2208401e88ef0b4a15f40ba818311d6000c28d879f0ec62e0a001c003119e042c4104003807a208426a87df000221c42c8828f0532216400188008b2315f44778591007a00544788ad1030623aa2c8c57d02ea00f400a88f111de20842d2818311d619a43cf87630c8915f600a88f109aa1f7c2be857f84ce09a441f88710c620054478852b05c215922bec8ef002a23c42be883f0afe151c2a688eb166a14e22bfcd49007a005447888ef104216944e188cf092224da2bec0150c6a23c20adc15b1da515be337803c894f08c4253451b8cd200f226ac01511e2112622480dc82e710ec0b9443188623a1a224c961032e100e00a863111e103360528089145e335c72f88cb16aa03321e5c01b0a2e009c1a2439f832e2d5c465852a86bf0e7c1cd837086530e3c3464015802a0ca2112c59f06bd005600a89e911d500561128b3700290d7e2488aa300ad0056467803d1136257c00a88ee844b11b4326842f1715042e01e82850532042c400403d807a23c4112887106fa23d41af8973000e1f7a1afc03d11e2089443888cf00020ca63ef8afd171611b2112c8f3055e245401e88f10c9a00f44788b370afa20043ef8329119e02041128477007a23c447982af1136)) (q (ReplayFast.packedGroup 6 0x235431a883b18da2154145810a83df061431788db0c620e3c29441ed83e207b402f820a81e308cc2d688d9055631b442a8311063207bc14880f10ff907be15f81850b5a23641558c6d10aa19a43cc86fd03de017c45d85fe83df07bc0da826e81e303c4007403787020c4416e80371195082e08f820a821718c40bf8197017e00f4212810b11a116b615c818509ab16b433b4185830a1352315c9150fb5135652988d8830b135431588d70cd620ec3418185125e07a40d68631032d1a0e31883d08cd718ac31a88d68c5727a426ac4d50c0324c443645ff8c5e236a26ac4d50b873c0446d44d598da215414584d511aa19a43d1875b11a2170c017c8d7188a192c3fe802f075a17de00387da805f235c0178579112d170e46a810b8c6a20ec3188ad10c6609a4466810b0fb513562ff86011076170c31588db0cba19ac43684d50bed19ae1558d1289ab31b442a82910c0220ec31588db0cd21e9438784d48c9f18cc72e88cc89ab170c0bf82370c9e09a426a464f8c9e13563ed84d50c620f52327c65d002617e42628cf68c5731b430481c9846e05fc155892d0afa232c16e81c88c133c0443640f1856e03c2300c6350bff257c46b45fb81960c622fcc297162117de62287fc8beb05340b080528be316fc748452d91aa19dc33c8deb0b6214b22f6c93f11b117961e983df00a6304c2f485b10c39170e2e185b31825082e10580528a3315dc28c44d589aa06ca2e5c4cb0d1216764a686228b2b16bc2dd8c128abb0aec3fe44fd89fa19e2296c4951825130623984d28333066412e44459636130445384451a2e1922260c5a5053236dc224448f988219ba13ac3f704e9120e25c846387ca1572201c65304850f8e5d48ba70767131c61d43af97da323a1d6c8d706f7113c3264035806a0dea1d5c0350d410ea601a8ce284b700d412d4227806a089a167c035059d0de601a89e086ef00d43884373806a1a8a1a9c03507550b3601a869e856300d434e4229806a255a0dec1970a5904460c18f1d0b8a26e431b801881e30ac44e840ab83062812022c2af15960c44189823f045a0f8c2ad8690806b0ea446086310069010e219802702be034c18b80ab150d01061ed8161000500d61d488c1045223141d988b5008200d445e84630b3e38143bc4035875223042f283b3116a00d444980f111520c8c0de8043008201141e9838f022106f61d482cc8223131c72e8110806b010c02083d9008a0c7c01a404387aa010c1d988b50752230407888a9075e0eb431780351192224c1c7855106463bd45f1404387aa010a022c229118a03c4454848508061d544a789491991010e1d980f106760ea446083a10c360e3c2f24041876622d41d488c101e205d41a98893008622f4020833b1ada0e6426085e480870ea44608229118a118c2cf8779144e2e0a020c3b3116a05d41a98893006b0e9c1d488c106f20ddc1b980450086010431786330c6a232401a8837071e0d0c2418e5d091e0e2446183cf037a379a1a9c3a9118203c445483af075a1544191835316061c721d9c3b306ca03c41e881830ee50c361e8818313ee14ac0cb830d03590ece07888a9132a1f5c0008869075223041bc837706e601140218041076600d425885ca87670ea42ce43b1886e2ac21d4c64b0a7e0ea4449837906ee0dcc022804300820ecc3268435115a18f41d882c90f790ece11488c501e222a42428c290eaa253c4ba866b1b8e2d121d4c439115a192c31e83a8876308a446280f111520ebc1d683230c7a2f8c2ab859f117903c64d880f111820de41bb8373008a010c02083b10f7a0b2407888c106f20ddc1b98045008601041d943b181e223041bc837706e60114021804107620ece31e89e500690ec61d888930766165445e43b3845223141d983ad0e411656078855711810ec60788cdb118103c6078837906ee0dcc0228043008218bc3188635119220dc0028c39045223141d88d3109be21a2238c42d17da0d0c2418b931acd118e11488c507660eb42cf854d0c0503c62ca846301e111be238846e88c70de41bb8373008a010c020862f0c66118c46445e58c5e23222edc1831a951556249838881e3176c078864d118103c631880f10bb617841bc837706e6011402180410aaa23043178633119200d461d838f1cba0e222f0c3d3093e13da2edc44108560b322cec633118103c6078859591821126220864c81e316542f0842b133618c445e85e10b3a10ac1f28343112618bc46480f116c20c7c22440f1917a03c443485e10856176c3eb826709be20da2edc15f012a13e400180d5093e3ada078c0f10bb515761a1855c81e31784215899b0b3a0f9421180f10fae02b42e5c635106d16762a385530686224a078c42b0b9617842ce83e508461794078868f0d16049c10980530bd6127c24983890c6210022f5c4f900d613da078c229118a197c07888508bcb10ac1f282bf0d1e196c32e8389093e1b522f0c9e51181172e096813509f2128c3fc42298452172c43445db9e022322224c3af075a112432345c7894a168a114c2290c6e171a2eac4350c991726252867c8b8f172415785c7119200e456584c70b4e160434545c98baa1f5c11485c707660eb42e488c112be10e44f489e5117a224c45a88a905b228442d08c4a8bab172c49f88688b9717242e388c106fa23240038afd0fad) (ReplayFast.packedGroup 6 0xc3451683630c451116453882d11fe154419e88db07ca10ac6b2439f847e0dc42bb839f07b21464311858103fa2e5c1b1425b888a20b4184879f0ec61e6437e85a506e21f1c318830d0a5623fc15f854d170618cc0bb88e91a5209bc28584b101b606fc12d88a6888b15bc61b8f0511b623fc03e84910b3e2d021fbc44507ee24c44164445921a257c1b889110c6623a426b8407832e2c2a1fbc37101be1fac0b685a50f3e36dc39a88a707ee244431884b10ce10fde06f87eb19b6015c46d43cb8b5219ba199c18306660d942914399873227d4489439999e620344af890d13d223fc32684410732037c3f58445014220b46368d2a8733345c3254165975e05921b8c84b1752244431f846c866315dc1ec837085e7065453241e5832e02fc28b415787aa0fda06fc0df122218c43198ba9032e156447440df9326245414280df132a29e445388db11fe05fc416815710fa0abc156895f12262034486849103c9055e0bf882d02ea037c4ca8a79114e236c47f864d12be113c501890c81bf265404a83e901be03e448840df812a2ea420380a511d218f429c4087814a021c72880df00a50176250867480170b74318800a803b055c029400b85ba002c02e8365003a060c1e880190a460e8417985d10b0206f400742f38306093c1b2811100ea18b216ec8d713d2017213dc51f0732186a0a1c4350c91002e4af82dd00ba002c4ca87da8237131419a400b80ba11b446b800b04d2099c436830d1075002e02e818300321654299801d0286236c22f838f00163974436811b0689050e236845c823701741b28331023616bc609865d08ca12b4253411b871e117c16b8c43099d017600e805d0286235c13d811b0cca0f2c43682f308ba236c240800b0fb5120613d814311ae18d431985ad1075117631788d68797050c46b85ff023609ec0a188d700ba007411f838f0cca0f5422e8de70ba618d426d883a85e709a413287db1e0220ec46d80a9815214e405683ca8237236408d87db05e6120401c42f382361f6c17988db09033c042f6886c85e7236413d814311ae017419a857f055e18cc46684cd0be20bca08dc8d900ba046c296805d04f6236424088db055e18221fbc37507ee065c1c9448187aa194c240833508ca13142e5894d0bc9046e05c88d904f6050c46b805d023621b478088db00720e3c179864f0be115fe3298f07066a19dc23385f08237017413d83d511b208fc157857f12820c44025804900c601ac08d85170c460e3c17b452d8bfa14b2264c14d0992000a2bfc8d9055e250453a8311023e0592296c52d0caa195c2f885c918251576147866889d713e41cd800284f7050c16e420b894a19d20a1c95f00bb050c02e828711ad050e0a1886d04f62364157805d11ae29d446d820b0c9a100c51984f106310eb62bc82350ca109ee02e88d704f6236c143c63708d909ee0a1886d00ba235c13d8855053613aa13dc05d11ae192c2bc801d103a0a3c02e88d7028621b4325853f11a223542d0889704f60f0c54b821708da18f44668afd0fb602843fe82ad14cd09ee02e88d70baa2fd4236414380ba235c1be88db0bee234402e814310aa235c1be88db11aa007440e864d089e27fc44b877f07861e0c3bc87810e1e25d43ad830911b200e413d8f070cee37ac23b85cf09b21604653427b803a207442a828711b608842ae819985f203b409c82bd060e32d401c878c8287235c00e881d11aa16840a182a5054623643fe81990fb619341d689ff1cfe1e6a0ccc37d11b6001c46b41718efe31ec183414386fa236c46b80070c55017602e800e8237007446c865900e6050a083c31106262a1c530811b0cc209ec0838ad480bb066442a805d02e2112e16a8d59062615fc543417190da01740cc885502e2170a0f9c0710a7105c617481710a5501760cc885511a2007414282a505362364436805d03e60ba42e141f391aa14ac6c988db155229ec0f98d5e843b2a1c18b4199833218d458c883a8333066446a88d1043a21b478088db08961f6c31a883b0c6218cc2d6c1970ab22332225c01d103a09a4225855d0015087610e85fe89fb091c0d9421d85c2003a0ccc199043a13542ff82e511762a1c0b083188203232c0b081008757036c1d544d586220c4c0a68a86843b066446a886d09aa08743ed801d04d23c0446d800b007213f210ec21d0b851356468801d103a18ac225c26d0a9a308a0ccc915033108763fe80910c6a087441d420b91b6007410588d883332354468854d003a20743ed844b0ffa0144436862f0c6218d446d81991075014614380508333308417081991451112e3ed88d511a2153400e881d01da1a9c436862f0c6a236c41d8c2105c23744188806902c9082e01c8403159637ac0f7c5cf005f0e1c259401d805e164c0f788d7003a236415c84d4803b112c0178593003a112c294820a85eb10641c782f48a5305fc0cb83d5046e06b2225c1ef05bb18c446b420b83de003c46b401d889600720f7c95f005e164c0f788db021623644f4801c83df190c1be8600830b05340b0822b11760c42078c1ed063100be078802f11b60df4436823301e200bc46d837d10da0aac0c28311063205fc0f6402f8c0203c446b8ee918da21540c280f111ae042c46c828b005e27a449388d082170ae44ee402f8f461d6c01740f18b5a2364078886d03de))) (q (q (ReplayFast.packedGroup 6 0x16843bd433f88da0cfc2ea8506867f164c23682f91802200c2fe833f1e0e203432585dd049615e40ba877b0fed0cfe17c8c01135e0e9425989310231096e2c985a10cee0acc073413b867e1504191813b04b50e661cc885e86030c4c180831885ab0b544e044618856266a1bbc59b0b560dda102c4e308c213820a3c465071e18741188204803b051c00e45139c8a0f8226bc4d70c6a20c226bc6330c6214e4059886e8447088c55544cf8caa356a260c01b108d11d6345868d05ca13421d7c62706ea19dc6f585ce86d706545b5429b8112112a083c29b020d0d261f2842b08110cbe04a839e83df1ba4166412386ca148c29282d70ba1026604c8cd681cf048c0f780e6815702ac00c420384060c4217dca870169091e31684a100ba023c29d8515081907be09186310c66065c77d416b888e3a22098c37502d5048e091882712be20a2091c123102e20a42bc864b1051048e091881303de20ac123813110520bec411859f04ee20744f28d43105a0cbc519831114ce0b6c3f68811052236da197c2fb104604c412381ef1056048c4098285014230b217dc9e91051048e091813083df04c40f78829048e04c44fc8823055e15ec3f6846d135e207416f8b37102d0b7e1578cdf0e6e25543ca852c84b312541214247905219344148435103e091631e846c83df048c40941df8bb2271a0d3cf071bda07bc4ee413182621f2a0cec499158504c6098819d1026033431f880e833b20a41be882d08da27a44118a79102e15144b9881d1d16257c57e864d104e207c2278277067e0f0c4158dbd027732845f14123824620a2098c46d1051048e1be8007105900f63398130803700f426b801a807b006c771803d05c22f0a05ac5f5062d02be1ee81de80db14ec316403d884e1f9c43c800111ae270c036803d10f20df448884270fce0bec00088d7135e001400d817f0306091c15e8b0b07d23224329845b0c5a14ec02e406d884e1f9c43c800111ae0df4488808f049e366c0bf84270fce21e400088d7135e0df448880050036060c12383e900ca0af453d8d4100ee0834381406587d200143298e110c5a0e0c1c380eb142609640ee403d884e1f9c43c837d1222369400088d7135e001401e801b05f602fc0298025035606c40bf8183048e0af458583e90ca618b41c18381070e162428e84a109a21a2a01ec01b084e1f9c10b80b5114602bc43c837d0002244446b819d000a26bc09d8da5017e09744048285121200f402982bf026a20a4032806d024623ec2d08541011e093c0ba81a716160d1c1b5831f199e144a091c5710306091206fc12308e902be54380af05be097a057c0af150d02d600d80df150e0b7c05a8ee281bf109c3f388790002235c0ce80bf01be2534484419d833a270a06fc217017e00f459e887906fa244421387e705f6000446b8005135e0af4329882904ba0afc130801b0a9217f41428da5069623ec1ac85a1048a2e0412384a100f2017437280de8037109c3f38197003617f4260887906fa000448888d7000a14e429589af017e0bec15f82850692085c01e8829057a194c25f88fb0b420cbc451854f1702128402e84cf0b9e0e846cf432f90f20df403c85311072367c1978d670b9e37121a4c87906fa244429588c3032e0d2445183bb16d90d263f388790002235c4d7837d1222065c17d800506922ca415e43498fce21e400088d7135e0a1429582bf06fa24442fe8a530f2e194c41484bf11f616842a78b81094201741a4842b075d0d260cb851f0b02160c1a4451f8b9a20e42e783a11b3e0982260c19704ba065c1708b0b1cc5006e48481971616130443c837d1222006c09d83448983239429582e10c7200ba239c5d7138d109e043841112c214bc0cb42fd8b8a0bf21f6cbfd101508a642d89b2810b1a6c042822881a7036c06c8378815b0fb429980ad086e15640c9819701a622cc029851f02560c7421340d38046057406943ed95e614ca043c53300f702b429c826104be02240c98e7908760c7473c8437015a0fb4043807b0d8e049423984c114f603aa299c96113260684299417b92c206844c9408b811605ea299c53d0c62192c472452d8a8a2c3a290c9ed0e72228a28fc027089a034a282c46709a113fe2488cc889b718c431981970ab2238a267c3750b02323c1a444b182ba052c02942c38d161a3c46188bf04260b0a1edc15d07b6000a256c3db09fd129e10f82190599116627d84f907b21162240c43f07b213fa22fc4430b71112e2268bb6888b0a6c4fb4187888a0a6c0c3444598ca21321fbc3650a410e7e013844701a90e66317863109be20321b8ccf30fdd096e19f8dbc83fb065c6bf41c987ce037e04786d5081a10fc19c402f8392135c06f87eb005e000446d83e90392336c6b2842f0a0907261b8846d032e24441b88b0b0ce100be43e8cf310fa0dc4017891303920a6c225402f90fa0dc44fa89f9055e236c12686a500ea01c429c81fd0c5a14ec1c1867b070200ba0fec2af0203040426a41c9901a21f406f87eb1a560724488864b07320b7451f8d84839320344328d2b07ee0dc412d890d047e0724416839f114e18cc474844508ba05844b183df062e23fc31286210aa20f540fe833d0b12162c64788da88bb232c5cb8a54888b0e7c1b880df088a0f7c30a8a2d14a911161cf823f06e2037c222856d0bb6) (ReplayFast.packedGroup 6 0x8ac07342df941a039a019c03301cd00ee0e5803a857b072c2e841e983d2039a15bc5b701cd0ace0e585d28557072c2e742338466039a0e2c1cb0389071e0e581c683e307c407342a983960af2150c5b301cd09862e080e684b70a840734237846e039a0bfc17f01cd03c615b80e680270aac073400581e22424009826105be03c4484825b12160acc3f2826100260014403800104d204d414b88d5055221142958c6d135e0afc13c80e7097e2dfc42b425b81e22424009826104b60b7e43b81fd0939096e159825b0fc90b66174852a85ab025422183e908163a1c20481310926359a15cc93101cd09860788631121100266cc800884b7004c0008e3b11a9004e0788909002618d4422862f0c62137c48640b393e219b2032c2e11b4a0bec5c4401390ee0ae4078890904b60b6424e80f11212001440382d50fca09a4009890b00ca3c044864065811e03c4484806501661a12032cd9b0a72019413042d581e20a74484425b90ee271446a800104b50ae643b82b9122a1f9400082d485730ae416cc8d510ee000415987e485732ca400282bd0572128448686530abe294215cc0f10c5e2422002c0f112120ae415987e5000a235400082d8800b0b7c002887685bf0fc415682d485b333cc43b42d5935e2352002c2b30fca03c4484800111aa001424e42b98c5e2432159c0f112120aa426d8844855303c423f42879d56039a12dc9950fc903c607888770c86156400387e508da2bf41aa40f181e21f940668a6881e303c44f488f881e311b407885d506a903c6143890b0a12096c679880708da0be459b88a119be1cdc4aa852d1b9e05d42c98b7f01ce283c2be82ab01e10a1e12d8cf3100e11b414382df166e2282143c2af08da04044c0425b9dd227941aa846c83d713e41cd83b483bb31b407341c18a0e039a0d3c1c101cd05960f580e68287021c41841058572042c33c8495170902760af807998b6039a022c045013a00dc20182fe808b01141578deb071219dc2c18581007a01e43f585cb08e9027624c809d0fce02f601b8060813b00dc02282af1bd6090c01e864d0c9602f4082809d07d60c042548388813b193401b864b017a02743f240bd808a0abc33b803d1442347430b85730c1e02f4188831908aa047c0398e5d02c90276157803d0bfa2a5404e8105850e1faa05ec2431bd612ca04ec931034d01e601b8d4e808b00dc32982fe806f170c3f3895f006e1fac329846d02860bbc022868b0ab6041433b4045806e1fac0a182f1057e00f42e187e712be11b403c89e90ca6011428284d10cea14ec2374045897200f43f580bd08da01143e8865313ca1f6c5298a950b9a1dc43e48139013901e632982e914f60b9c1548bbb025201e2082c03d0b861f9c4af87e5006e1fac05e846d13d21f8402287d10c9615e43ea828514a62a5407381050add050e01b81430fd501161708044806f170c3f3895f0fca00f478087d10c9a192c4f482d508da15e43f085dd0faa0f0c31c87dd085e1f6c16c85930b42096c0738a71056608cc01b41438a56097c6d28653007a1a342c6868f057604a403c85e7178601c42688971070611ba03cc6530d1e1a341ce855b07020e1c0ee867509660f94268403d828617b43f580390aea1a3401e87cd04be3694295839d00f2077201ec1470fce17c415787d1054a1f3c13282c10079169e26283888aeb17c415787d1028e1f9c15f803d04ca176a2afc3e90c5a160c4e2855f0b9d00f60a187e50b4e039c2f882af0fa208840a387e7050a0c0c38586e10bda00e43f586330fba131c34585750cea171c318803c8aeb175c2f687eb098e050c3f285a701ce17c415787d10442051c3f380390b2619cc30285750aa610cc3ea45f18bda00e43f581470cee19e42e385810fce1a2c26381668b4f17b401c87eb02160ae42db85a68bdb051c31787e68bcb3c043e845758fa23c043f583b389f217ac16141478baa09143ee414382861fac78087d1028e090c1578a22828f050c3f58f010fa212942e38a710b62250a0a1c6530aea050c2e385b1076637040a341438ca629442df85b10712131419a85750b221f9c0a18dc08b2318d42ed45758aea194c52885bf0b62183c1c484c50d1515d62c885750fcd176e2e187cc8b23171c1d9816686170a143c987910e1e1d6c18582170b2109ee2dd827a8b9b11dc2438be90f91126e1d3849a8b97194c3ec45c38c6218cc0cb8b0b0fb916f659480e68b732f1c07345ad997e14322caca5301cd164623b8bbc8b170ae4073457f8786167c3cd457b8b7a039a2b7c22118ee04f43e441f78c1a07dc301446587b211922b0c4ab14a11566486837d031d152647f837d10e514ce1ec85908a4b19546ec451f892a12946e4451d80021f8228ac7dd00022332283c111141506060c080e689c7188c6f383e10dce012c0cd417d82fa1f42267c2991b091196258800287331214333430187020e1c2678561056a12ca17dc4cb05f508ee11d80e683cf123409c89d681fb0abc12682af0602100c07e86531a262b2c1d2858d011e22ec171807502c2079c0cd862d09660e1466842dd8732202416e833f8baa141c23642dd87320b744058809067e11b44f28506867f200c3fe8277166e1fda16ec80910060be4600846d135e0b7419f8acb0cfa19dc406864b1dde1774529824b0af2129407381750fee)) (q (ReplayFast.packedGroup 6 0x2ac55e878912ea02a44018009148e0b9a08ac57702dd02ae0048007101202ac3e480cd10bd02ae00388090012099c3f780ab100e0b74318830c8157001c40482670fde002417c80650ffa26bc600880b042602ac05488030b5218c42ae819707aa1e7c68c876302ea191207ec2950795002600388090c620022056c50d0a1605e40bb8694815701942de87fc815301944e287fc801301943fe87f3000e20243fa87ad135e0a1405480ab015a0a9440580fd0fde099455e87930f123c043878975101a342400487c9011e0b544b88ce7100612241d440fd800e202403287fd135e02b4152880b015202ac40383d5050a14ac0cb8279158212fc5ab81af10061fdc0ba8551169502b603287fd135e02a4055880707aa0aa433282350fde14ac0cb853902ae079409382f5076e0e4c1ca8bed083a0d82055c807000e20241f5885e815301943fe89af0fe6001c40480ad100602ac2cf80a902fe096c3f88b510f3e093c4d48095157a09a43e440a98156199403287fd135e001c40482a90152217a055c0ad100602ac3f98007101201943fe89af050a0fb42d082210c6a1fbc2958197057e03f43848dfb12c2170a07ec0650ffa1d8c2d640ad80ca1ff4056880b022212fa056c18300ca1ff41e883f7135e001c4048665015a07a42128635032e1fba056c18307a20d9403287fd0a460fdc1d085fd135e0aa415e897107fe3b72055c0650ffa001c404853f0a9a154c40183330fed02a6003880900ca1ff44d782a5101607742d287f30a5609e476884bf0f3e200c3b1854d0b5901960038809027602a405580650fe202b43f982c704ca203416c87ee815b01943f880ad03461f22056c0650fe202ac09d80071012000413381fd0fe5019607e880b015204ec03282350fde02b43e48261030902b611a81f30fdd0196003880910be0adc40680a90bfa02b43e4800100ca1fca056c007101218cc05640ab856e20340c381150fe600043e48287022a1fcc0c3800710122af43c4897501fa202c054813b05162d444938593015504560c381ff185a04520ffc0fd1016001c40480a9157a1e244ba818702760e642c9859f015702ac4014187800e202455e878912ea03f440580a906121fc412580010fe6061c15b81ff101907f60fe87ee83ff0b6c0ff424b800e202455e878912ea02a407e880b0f923b443f980fd101602a44ba830903461fc2054c24b0fe600043e4813b100e001c4048f01101a02a442f4287850e1fc2125c13b100e0f540038809047e0adc406838f1bce092c170885e856f001c317880884970ca4280865d1a5d03f6003880910be03f460080010f9207ce09d853c81fb092c3f980fd101a07cc31d87ee83e704ec0f9824c84c30c3416e40fd8276194c130880702760b741e880fc84c30cd478386771bd6119c78b424b800224543e44235800e18d44044225841e066a09dc0070c622022003c46d044a1fcc321837d101a001c3e4897313d2200c11287f3067e190c1be880d000e1f243fe813b14f21fda09dc95f100e0f0c13b880b15fa04ec3ff422593d2257c16e88068427061c4d741cb84c2162c33b86550cae16e41c48237080500d61b98034838300a40d841ab85320cf20d4c28f00ad062e043883c826719fc6e285610711042e3f4800111b104163ea8001112d039e0cd81b0808f011c6b6852681371014658406d8a8615341f5800480af0ae42de800b020a015c321808d021605f4036887b030a072a036c057021605f42de800b020a02343f98137090e063c073807d038221cc03680391946026c433843910dd01b62de800b0216015c0c7817d01ce07044398b95020a02343f98137090e01f46f58677096611a40998ca310ce026c437806d08a504ce0858057031e05f42de800b01ce2e54082808d1bd612cc2338677056e17f40d4887c821716f400580010216051c6a9410b820a02240c585fd0c8616f4005800102661fa4085858b1bda194c78382b70712119c0d4cbbf0d16084c67e418b820a02340c585bd0016000408280890f91062e02b85bd0016041403e829716a5026e04d83f4831320c441d80010f990616000818a830311bc468414782fe264a073c2850b1603c40c4887a80af11240d580e702fa002c02b80f10b1621ec0c78285030a167c4f4887281cf0dec02b80f10b1606ac00580010fd21f24248864d086a08d43ee87d50c7a002c00087e90aae0b240028e1708dd015e0d584490c9a192c0058235089e14fc1258175030211bc0738057049a01f40d440578002063c433887b0b3e2c2453a87670fe61aac02b40e7844a19342278449001606ac33f86a5028e000407341a983521f52237c51d10e506160008d850fe504560c28114844b0ae423f8475031e05f4237887b0c9a31d422087f3044a002a23fc643035627a42a441ab802609341d6801302fe135411983190bea032c10781aa83530c8c0d444758c861124326844f026511be2c58b950b8e195415b867683970774430410582fe093a073c10501cd04660e58118875f072c1d741238396048a201c98301cd06660e58198830b0614073410b8216039a153c2a701cd0fae29480e683db07b4073439b8afa039a039c1cb00e507fe0e581fe8703072c4a34109839604221aace0d01cd0c0652c80e685ff14d407342fb9e0a039a173ca3701cd045608a80e68457) (ReplayFast.packedGroup 6 0x6141ea81ad032a0d940de8623024613cc1ef83d9062e014c0938125005227f43b941bd8176046c1c441858b5e15ec06e83a5047e08bc4a6812306e6037a091c26712be072c091815797ba0994537412380ba119c2498f010fa2048c179833681bb0e9402e818501ba055c0ce82370c2606f415942df8fc209a443940298c4606cc1ef802883873b1443d419d87aa065c0d6418592be006c1d2805d02fe060c159863102ad037e05d83b281bb257c318801a81b70b841cc40cb8aee37dc15982fb01960b7a05dc30b06120e22004c00900720ca41c983b305ca0b8c11880530176090c4a184671d5902ee2df83d70c410026157800881630d5c1ad819c808f04a406f40098642195c4a18047001208fc18c8311023e0e9c05d862306ba0b6405840bb8832107c71c40b187ba186451e8052808f02c405d80090386065406d804700a5036e11f80db023e250206dc23f062102c619086570cf2119c234867706fe02ec00481c3074e01744af83950832184406d80dd08ae12bc058833b03090c86004852507120f3c2df83768177325419084ab01760c842558c951e1d0c8664a8ddf0a3619f217bc5ab091600b4190839680b30abc02c4073855e2462004c3fb0cae08fc1578009128625044db83110196047c039834d05b20bda1ffc15106310fee2b18389055e16fc597837787aa2bba1a9c35306ee142a0b7c3a702dd0fd62a68ca487db01f426b887887cf0ca42b443db87ca10ac13c84228127110c04980a908110f4e2498a1e831f0ba41c9407d831e01f40058c81189d063e236807d001610bc740417d89a20eca03ec46d00fa10e4740407d93d218dc4338057031e21cc2d083231b9e18f43b3886f0d5601f42ea83fb160a09dc23b887b180200e433c407d82fa020403e818f0baa09dc6ba887a879b0dcc02942a9929a342a090c3d9090215dc27b8121058e25345ae8d6681db03b4154416981da05a21e5c0ed0965058e07684b4820703b40b1403b81da00ea075c0ed01d5001e081800681e303c40034145828a001a019c033000d03fe07f800682ab0554003414f829e001a0a8c151000d0aee15d8006856b0ad400342ad855a001a046c08d000d0246048800681c3038400340e381c6001a17bc67f05ed0ede33f84d286c719fc1b1402f8d2600ba1d9c68b005d0e66347802e87271a34017438f8d2200ba1b9c4cb005d0da6200802e86c317cc01742eb85d600ba176c2ed005d0b96172802e85c70b8c01742ef85de00ba178c2f1005d0cfe266802e867b104c01742db85b600ba170c2e1005d0cd62f7802e8667179c0174329871e00ba186c689005d0ba6174802e8617197401743098cb600ba14fc65f005d0666110819881a70a340694035851e00d2120c30b00b9011e120804680e70a7c03941e7852e079a0efc59703bd003632c800c85eb09a46024289826a140a060c269018108061448200856f121c15b42f3889a11920eac37d03a90b9e331896c82cb05fc0b241158482045216ec23f0a310b5e22683da84eb0b5c13a42d987aa0bca0f6c8c703d901664af805883f3195416c401783f2005a133c1d310621054133887885b316d474142d587762daa162cebf1145007600e800684030b1410042c98f86257c3e042c7898a00ba161cd530fcd080e12e820304bd0ade040813701e90a8e1518006854f25d46b8428b952a001a143ca75000d09e6263802e84c308fc099425b819a23ec12ccafd1731092e31a884082cb004c1198164848f15740a3423582e62392109c5130c3507fe2288641084e211a0fec28b1a0107ce20c820f072907a616f823315da05920eec493093e0e220e7c4f7079a0e22074c10b10f5017602e80e90393195c12c411d823a01c41a480b680bb0174017895f034903a64af80e900ba00bc0d2c62f039503a607485b10caa250a0aec5e9039d04ce0af831881ef166c28640d384de34a40db80d281d3146c15785c907110176329805d048603dc2df80e90b4503de565805d80ba03dc2528a5081ef03dc074838881ef017424a8a5080bb03dc318805d0ca6257c55a84c5092a0eca07bc5bf01d2194c2d3833480bb03a402e84c50a3601742728a5080bb194c4af833503d2194c19a805d07b20c7427783d301d20e240d2805d07a603a41c4865309de304427a895f0392116202ec6530d1e01744af88790ca618c419a405d80ba03a407b8001007a05742e384fa81ef03a407b8133001503de329833501d216fc1c4865300160f9c123405d81d2194c0ee800b0b32128402e844309f616fc08f816301ee178c1c441dd8ca60cd44af81dd000200f40f4c4370a5d077632980e903ba0b0c27d41dd892a129453740e98bce194c34585b10bce29442d884cb09ce03a20e5c37d10f1025e04b8006833300bc14287830f021c3c3ad8198835f0f942168db081b729cc1b440358dfe1e7c13782710cda06dc06d80d90069046e08d802e830f12ec41e41858a4e014a0a0c4850281054e0a9800682b3008c655413b9a7a001a055c95f0009024e04980068153128c003406582b2001a004c2a70395001e003880701520b74004400780120be4003880b1802202c03287fd015619dc33c85b1076d02ae40580650ffa195477783b71d71001e003880901562af43c489750152200c0c28a4702fe04ea0c2c06513621ff209dc0071012)))) (q (q (q (ReplayFast.packedGroup 6 0x210419d809d11f6257c47c822106fa0324149837b01a225cc01c800b0c9a114444e8e9d057e0b044df886081a304e44af88f911fa12340b687a30eb62c9453c889c814b027405288df010e23ec17c89e50301029604e88fb12be23e406480a50e0e1c344ba875b01a20dec09c8973001619342438b2508a22272068c09d11f6257c47c837d01920cec17c87e1030204d459b83e9113a023c644844102da2c9447e8477007219d4316853b08d9029604e88fb0676257c47c822101920a4c05287e1026a11ec18340a5813a23ec19d895f11f20884064829306f604e44dd8306813b092c19b818502461f8478080d101920cec04e8279067e0b4c47e82f7014a32cc14440a580720b4433a409d9e02032409187e1026a0294068833b0526023c5ac834905a623f401c819f0c8e1e4c387809c833f00e42a582f31c0d048e06881f50309029678080d101920be413282df108202541f4816b081a0ce41bf80a513fa0494091825e81a30344249849f071218bc05d818507ca18b4318837481a30cec064829305f204e406887e105be0b4c47e8f01093212ac1c4803908ee0fa4316858904e50346064833b05f2025406886650c6a2104126808701da029425e812585d2097a068c0c911fa3c04092884104ca0342092c49909560e2404a8e1100720fa43168589014a27ec1c98123824a03aa068c8fd093212ac1c48f0100720254064813908ee0cec14980d111f2088450e8761113a151c013837517aa27ba068c4ab007216c419986770482191c29f82130c3a009c2238df481930be4064818106620cec1268123050a034447d895f0156336c5bf8221113a3a1422083c31b4e11b2068c0d10c6218cc0cb8b0b11bd0346064884105f2060431a88fb13ca2e3a064c2f90662034447d80c904b1034617c83310c6a2104064c24f014a2584068819f0192075a091c12311f90bbe177825c867716f419d434d8c620faa19dc05711f6092c02b88fb066f0be414e818081c30a7c17680e0834b0a7c17581a48663024404b818086430ca401740e18c16038413f430382be000a17dc129017606ca0a7c6330c6a021c42440c98192053c45942498122092217bc42d0d010bce19483b285430efc17b427d875634a2139c39304e60eca072c0e510c5098632081d4845f381c00288fb0a9e228a112c36507ee0af41b48309041f0e440ab834483670ca41c941a785c20c5a0d2c1a704f9054e1b58e5e82470aec126411b85263a64181805d0442001203cc52b109100a603c862f00510226000800a80f302241d280790176055a03cc02900f211ac318811a80f3032c1ec8079074a164c23b805d02a6239c1c482a1024621bc14a866f0f4a1c3c154804d06e60e3c17982bf0fba145418281350151048e06780cb874a032c2d781230711032e04483a5019602ec0148157030b18cc46f40cb80520e94065854b065202ec0c240cb8052032c1d280bb0112055c31988988197032c2c98477034a002a0d6c8a511fa23642a881a5864632620abc2790765032e24983a501960a841c441538c6600a2065c05d074a032c159412784f21182065c5810b0a00a431881848053257c0938029074a37242c085850036032c0c2402992be00a2093c95f024600a601481ca824711ac23380890765037600d80cb8c7e211a014c63707aa037404483a500ba08fc06780a3096e0e1c065899300510376044808f07aa08fc0678e8509de188a04ece5507310226044862f0c620ca204dc0010b85022e4af85fd0586000443c407980f2183c309805d074a160406581ad0422257c06e861101360acc09381a50115026e0d981ad00ba257c4c980a70aaa17d405184b708ce000c675852306ce1dca044c60f0c2601741d28581019606b410880dd12be372423580890117066c194408992be16046e4860f0c26017406581ad04220d8c1c2896c80f301741d2808b00f20224091809c81130e94045808901ba257c04d8637071e119c0ab8dc8813701741d2808b00f2026c11b8123932a0aca04dc09b011201741d2808b0196037411281ac8197060c159817e813701e404583a500ba15b4159814680f3022c06e83a500ba257c053823f00f217d427986230ada032c159820f073501e6067823f00ba01e4159856d030600a2045c0dd074a01744af83870b0a160c04580a7047e028c25b809b07fa18b2051c065055a0c6204dc0dd0b5e026c627408b8b5e0e9406e809b070e0174051815309e2022a051c3a5070e16bc06e809b0112028c30a812312be08bc00183e3039609e4771422f886e2b120a5ced510f5048e02e8261055a048c22184b682530b941718052814703742d7809b070e0e9402e80a3047e098431184ef02470ab4045c08b096d028e06e80890146139c2778ab11589028e051858512be188c4a6812309ca06941d94123800604a46bc409b92be15dc06780a70146026a067c57707b227aa04dc44d004e112c04d8330814f099c3e887cd04ca1f9a051c14b09e61672044c1230b0a0e1c1ea80dd074a01740c2822f0c3213cc1ef84ef07b2022418c82ad189e12da044c2670bca022406780a3014e014c1a28195072908be1ea895f0c4608fc0d2418587aa0ecc1c984e702561672091c3a5037a048c02e83a5056608dc1ea895f02fe06b40ca81a5024f17d403c412383060e942d7857b01ba) (ReplayFast.packedGroup 6 0xe643148acc81470ed427d84931b9218f403b403d80aa010405c803500ea001c05b805700360e64314829f06160c244308dc905220e6c2d4803d11ae1244051866d11461e7c219876308461084021807106860014749824e807b10ac24f803c814702042488323016501961898311029a1c8a02ac035000e011e03282ad0625010e11f822a808300d403a8007016e015c26087e702be087423c815f062e08fc56b84370992010c0f5403580ea001c05b805709820afc16d82e502522a1c06d803508f1005e1378271036e005c06c81ee806b02e402a886100ae006c3e1888d01920a140518013006a235c215812700820c7402340358b52020424880350cda1cd43cc86fd04de06fc75780d281b7001c094816105ca2a1c03a80b700ae1f9c09982d7050a228c0ac844311ae0c8c0548491091e16a400940a981de001a02bc95f00ae0b8411880db08da0e3c18b8309040d015e2ea80ab0b3e11244af8057071e0e6414f830908da2184103839d03520c5c02680650152361400540a98c7a02a202bc5d5075a112407580ef00ae0484466889908da15140d540ef85ca2a1c05140eb85b621840d482e5150e0eb422480ab0146002c02b837b08da12443ea8541198102de0038373150e02dc11881a6816f01d400380ef024a04d413c837302ae073c0ea8d5711ae0b1c13680eb017202dc50941d5800e0dcc5438065055a0c520e7c10710c1055e00381250735033e19a80ce826b0dcc10e84ed0c99049607780b906e609e405b8007150e0b1c03a82db025204740648125014603ac6ab8a1311ad0496224800b1aae0ab2090c4490016355c3208370823b001c0948013019103be1b9800701de08740af84ed0c9a1f9a077c00706e604a416d8861003a0a3c543807501de1f9c1618449075a1f6c3ea854f0356028a077c16100ea16a4543813305360564221844f11ae228c191848f09220ab2054c7dd02be0872049c49f039d01de184836907250176009815f03c5011e215803d093e124c6e4830906d2055a01ec27907b6047427c401d80ae051c3f3400780ea0fb412081d5000e0174002854d003a096c22f82890079007601c82bb0b31001e0ea824103f6011c42483e9135e064c00385bd01da0a7c17481250c5a14ac10683c8800f0fa4054809705a20074206843f074618c400380770a71011e1f681d5012609a405c80750482048414b81350b7a16a407780470c6205765d38857057e14aa077c5a901de0012090c09303aa09041f680a903ba025c1a482ed000a04841a2863104e62e9a090c097015210fc2408259081e1d7453b801d066604840ae839285db09a403a8221054e1c1c65c8631057e14ac5d341dd83ba0902168c0a9012e1022049c09303f61f342e181d483f718d40eac24103f60fb40ea82d1007a0986131826085a3090422f81d5848207540fdc44909810756049824107da094c22487e7014e07ec20881d483f707ec1204121887e00a409041fb889211e20eec0f1012e0d52049c2410886051c04a891507d2102420580931cd607740fd80ed05a212c216fc6330315092e01c839907260dcc125424187da002c000807505be0bb412082ef061a041419b827908663af40008060866f0fb4176800b05de18cc28a42ef80021f9c236864d086a18f428a42ed85de0bb2198c63510690c3614a85a90aa23312176c2ed053a2e9a17bc3450c6209ca176c2ed06f6006a179c32907aa188a176c37b092d0b7e1f6800b00020bb416f85c30016000403082df85be002a176c3ed05da0bbe13c83b084570f64115851885db051c28a82ed0c66091400d42ed8016000472742df8002015c3f3424982fe03c412442d189d20bac1b0838e8327064c1774273832e0f9a0a1c07d0c6618d40a1425b8072162c2cc4259887e0f4c1c48d67093e103a0c7c5d7031d092e226833d06d212c4029851f0959040e1788052808f09e41ed83e50856178412583890616124c02384f90bd6040a125c3090666055a120c03d0fd106962e1818880fb01f443c418f853e063a070c0f1034a0384029422785da014a09ec7090f3e04f474b821f044d05be1d3816f1bce0bea118c2e1172e17d2115c02909ed084e19e84b08407019417081f5862e08fc543837307320e3c18482070a55040611f83d50201078e18c831305ca08aa0ebc1290731067e11881e2830b0ab40a8831306320b941184181861a13ea091c2e10a55040619486231bce0f7c17d409d88e60e3a03ac09d10e601d447d8635108204041708075163223ea08fc2e10405040603a862f11f503260b08c9e811b08f4094407580ae01d447e809d10e6023414282ad019225cc3f0844912be2dfc47c8db719b62272064c07511fa027443982ad050a257c02b8b7f0c8623446c2825b0fc102364af89150fc2015c03a88fd16fe26bc12688d1099e023203ac09d10e60abc06481010246061410b83110632047c4d789b7030201d403880390cae192c3268b37076e28ac2148454830b027443982af135e0274439846d02461f8408080c912be23e400581810072192c59b85dd0a7e2f4c44e4181855e015c4af82430cee37ac08cc1190795048e04e893f10e5040604e887301a302344db40c9813a21cc157846d020218fc42040a587660e4c17287d90a09027604e80a501921f840e981d5014a190442040c9814a)) (q (ReplayFast.packedGroup 6 0x13043f388a304c6043204bc3f1020a024e2a78bd880af009459b80570fcd024605582c300af09842604025800e00741498003027201d401282210122015c005809512e6384426088a310c20b040b8405781220074012822100ea16840038003012611b4325800d0a8221845ec87b510fe015c0bd8834812717f41178bd91145024600e80250442000c03a85a1000e0a4c09c80270122002c4ff809512e60fa4197816b132e348470884c1190620e40b48861063e093c4a582c102ea01dc18385411489024603a8a79098222343e18915054a218402b80798c8208d202bc22102720a4c16083070e161b843838a270e0a1bf42d08d4d0a82142c0bb8179194a0c9c2ec827c804b001400180390156006c48a82a501ba0092028caa101cd00961ea832903660ecc4a5812b129a014c1798de7032a0b541f0401583660bc428b4007851600740018075002a190c02880050126015c01287e90216070c00388a50c6a21240c986310145001e09f85510c62191c3c987890e1e289c0038305057e01e412980e50546038c5404007812e0a14548825102ea0fa400340258b5218d4048809b0c62025c321832900fa02a405381e50a56064c01240a9852a176c09f815c8137002c04d8188814707942958025804a040a048c6430122025c05188351d0a116c31884068147190c2a882a70f12191c032c26900c90246005830d020901f61f2842d093611c4205405780ae053c00a405780ea007400a8051000a024c04880a300160fa403e80a900ea007400a8051000a024c0518057001502a631a801481470c3431a863100f605cc16f407b906a01ec17b405582e607945d3405180ea0054321801d000616842a680550126028c3f4810b038604fc02880970d7e191c43182850f120944513817507d2353400340a38c6a03042ed409d852a0bd431a81a48127135c00a40558006005400e80750286015404883e90c6a015c03ec32f088e102407f89e680af10c416f4055829e002c2a685a1052a015418684850c6609946dc8087107a18c4018c31f097620d200ac01d000601d403e8031000a02ac48784c1003616a414a801501160b0c053800b027e01b443082a307d2015a036c2c110ad015e14f80e30c5a09fc14082eb0b1e071200ac075000600740188091002a24541f48057065e111c07f840880af02ac260843108f1005603e80ab03220b2448784c101220a54005848501fa1e643cf87a30dfa1cd43ad891505462184160826f036e06fc0a082c5004e015c552801511ca148472c401587e60c9c00a4057825a03540ff8520806301f400e800300ea16841108057098200c4036809719b626c412682a310c2024c3f48849114a153c7428b81085e0afc1a088e6812708842d08b510f4a1e8438786e10efe1f5441a813f049e0c1c0ba82bf1aba14aa036c00b00da03a2018c057098201f4001801d00ea024453c80931cda002c04e88a50062093a04ec277106a093c6d7853c80af01f400e822100ea1684001825300ae0274051890f0fce029c14a8ada8147025c4f28cdb049a0a8c430888104a616845a88ae30f42074c370877f0fa9027602b8097003a01d42d0807d0006245415188610582024c48782470f4231e4370812d0efe0e7c4514093812e0fa407c405780fa01d4001800b0002015c3f487e700db09dc59b810480af01d4005807d003a08840018091122a0a8c4308057121e121413b8aa5114604b401380d50c82148202bce6d00ea29e45898253140622946ae8537087a2e7200ec59507da007400085bd0015007600e81470fd100761f6800300ea015c2de801c8067123450c401d803a0014055800b0126164c05180330aa201b404e40a382fe028c05480a70faa34d41788d3881530c041a68ed6814709940bf8485046e18c4494819d0e6a1f343cf8729049100ce0bf8005046e191c3c4897503fa028c12480f10f9e07c401980e08147191c07d878881270074049855100da001404ec06106020cc2049c01d02fe002c2428005046e02ac04982650c6218cc64c819d107a0c7c19180a709763b5a049c0550039015e1f6800300ea015c00e40658b86029a02bc59100ae18c43198635010e062c0b9883480af15fc12440558016121449b40479cb60eca021cdeb0cee046433c4041822600ba003c3f102620ee466e850e8007001c00182af019204a401c831300ca0e3c2748678807b19dc6f58581055500d603a854d0009000e003800305c208c40fa40038006105c48785d5048a239a001c0070006080c11881a7046608fc0218004800700d40038041000600d400380470736010c2fa803d071e18c419e4043853201d42cf80350a9a000c0038317042e2a1c1b9809c800700d40038003008300143188100800702a408e829900ea16a402080070252058417080350a9a2e9c0018437086610ac00584cf03561f52001c5eb09d6000c23b83bd0cde1e8437086030bae037a020c00705c200d401ec279174d00d60038075016e015c01a838f0082015401e839b0b52355c46b80a3087e010c00280b30bea0d8406980931b91034e185849307de0f4a059c38f00ca0a142eb831709d613e4001821708ee124c1de866d1b921e8403b86e10a82181a051c00711ca02e41c780a3029a17d40b08723067a084419a83590381028e18b823f047a028c24f84fb1b52) (ReplayFast.packedGroup 6 0x2846d9879f0f6a0f0439a8763001900be4248c6b11b20b8412e81a1138500b62a085a10fce1f4c3d587e902da123459b87a10f461f54370875b078609dc15082230c0607dc26c800b0bb2216c4f287dc803b0ab400e823d150e04a40a283128047218416d81068043257c06e401d855a0c4400e8318802318c4008401d82aa04a2008c039000e0abc00180d10042001c0688015008a0abc08f800300ea257c02c823f00162504188812905c6018c0cd805116ae14fc00888a2802b18c403a8003000e005400e8023000a033431f802c804717f44af8185058a243c14c848d0b5219b43cf87631b22373c0ba8cbd0015007600382af004a008c00e4025804a0c442b38312805b130441a884912e609dc41d402585ca067c09440158c620052011c007000600e41578021935e010a00ac075002a00142d08003000e04ec53c80b900e6243c0b6879f0ec62afc6a64015800e009c066823f0aee005402880e702920cd430e853b000e0cd41c7823f0aee379c30e831100060abc08482b309a20c243ec401d82a20ad4189808d07fd005611f857700a20c5a008ccdf06461cec39b86db12aa14b428581db03b20ada003c00707d900365eb80ac800f001c00e800300ea003400880150a9a1a9c01087d5017a15fc3f44021844215342d081390042099414e88350efe2f643c0800b0eb6025459283e9174e11dc01f402184421534149895a802b0044001800d0c86001c00e8293027201d400280150042008c2a8863107aa0ca401285930b5616a42cd87c5111e070c323895b0f261e4410b8219043e1c3c3ad861f1d320ef42708205022e0de2012c64300ca18c42a882930272256c3238219043e1e4c3c487910f1e1c3c3578a2712ea1d6c1508e99063600cc15f87c50fd214ac0728849053e0b2c01784b909ba138423e83a906a603dc192802c8047229416987d480430034318800d000a005401280390006001c09c801d065206cc1d982bf097204ac08d894d0e1a0bcc3ad83bd09c100560088003001a01d400e80150c62008c01b802080470794295819305e2394a010c075000600740038293001a004400a86430046002c04a83e900423b5c0a5855100de36ea010c095004215443238789144e3882011c0070006121c1f88075003a00340088015035a0c34010c63500f5005601c863107aa0ca40d983b31ce604ac4a682f31bce0f84011801512950046001800d00ea001c00e80110b42153411086a7004202f43f480330c6a02743d087cd0dc226bc1fa818f01d90086008800d000e00740018075004e010431883bb0042002c04a832f088e05cc690899706be14140b4816300d20c2c4b681b1070a0eca010c631004101060138011001a001c00e800300ea18c41dd80210016025422383e9156e265c1af8531071100862a685a1090e18d43198c99063e021c0c3401180060034003800500220084020800b0c620ca4047807d0d720b4c0b3404187e218d404d40218042003201bc5a9029d008601380050c620152008c005002200840058631007215dc19481b307660454047812b00a601f415481f301621342012c64304d200dc053402187e2000401b801f8c6a0622008c039002225343188329036604ac1d94011804e00e42bb81b10c620ca40cb808503660b64023400d800e00741498003027201d4006802100221684110801b003e025c0058025006612340f387a50f421c3c37083070efe0afc3ea81d30a56150406140258442168404b800b052604e43f488a50a9e1dfc1e18b810f061e0415f870f0eb6341c27081d3097214ac0418daa803f007c0f0800a803f08842d0801f0a6e14f421e80931739007e24382210b420a4c2a08bd9114a1ed443f803303be2a243d087a3078e0f04370875b194a177c31f88350452021a00dc5fd045e228c48783c3109d00461498139000a02ac0c882c50982006c48785a9006612343d2879f0f461c3c35787630eb6009416180a70bf21e6c66983c500da007c15f84b910c20a7c19085451b22142c008802d82ee0d4415880c4804b02ac48785a900661e7c3b182c5004a002c04a824f02ea1e6c286834f0a2100962d480330f3e12346654021801a001c001801d00ea009401085a1044200b40058cdb09821f9c487826303cd00b60008b370fcd00861a5829302720014055819105920b0c04584c10036243c13385a9006612340f3806d027a1e943d087a30432087c43087630e1e1b6c3ad829f0bf2008415f82cd005a0ca4020402d8e2e00b407980f501ae01fc141869b036a05dc0c686bc805b00ac01681d106561442012c01d004a088400180750b4200340038293027229e4260890f0066079c3d2870f04aa0c1a012c027001a001c00e8003000a15dc012800b13fe025448a832f132e3484076816906be253414f8b5706de058c025838b05cd012e055801b000a15dc01381b101ce0144104804b009a0a0c0b4805a804b007400380030272064416480ab098200344878075091a16a401987990dfa1e9436d802510c2009c0028057010b0a7c19481b305b20454113405781560372012c293154a0b0413782010432087c0dd8085094d0036003801d0526000c03a8039004a02442d0822100ae025c00580a308da2794325800d011e09341f480a9173a093c31681a1070602fc1c3858902f902a60cc877e8147))) (q (q (ReplayFast.packedGroup 5 0x1f9c33680810f3e1cd46f0403380660054008801e806700d400880470092007400c80150062164c18f8033055a18d441d8849039a1f3200cc01d00310086010800480070894001405b83f2000a02cc2390005015e222800280ab06bc001405385fe000a028c2fd0005013e0888002809b09ec001404b84ea000a024c3d10005006600c8002808f0d94001404592e2000a021c04f000501062b28002807f37dc001403d9342000a01ccd15000500de4f48002806b27e4001403393ee000a018c523000500b62b58002801f003c19640278b76000a012c5c50005008e2bd8002804315b4001401d8306000a00dc5710005005e5218002802b265400140138b4a36da008c9c50005003e28480028013363c22e4003800618bc004846d0c6e000a006c2ad050d0026260863b0005001e0bf823300260e6c18c82db025207b402f806302ca161c0f4400380060ae4003400380ea002400880050b42005c00d8007001a048c001800f002a0a640b687a30eb6007401086350f9a36dc41a40218c6618d43e6883d1076120c669401d899e018200ac123082d00460118006801f006c003800d024601d400b80090006004400280350b42053c14c848d0c66008400a800f012a0fa404f4015804a0074466843b004e0eec00a80d4804b02540b988cc804309dc6dc863500622e9a00ec3bb073e397c11681528023001c006832907aa08fc0128de70c460bec035806709fa004200dc007001a048c00b863506e1005e004800d000601d40168005003a005c2d0846d0982243c3f3829902da36dc3d188a30eb6361446b8cd30972118c23c40178172001c17c8003001a00240168005002e09ac37d871b0df2007403a85a108da068c3e184c1121e2894430816d00661e643d088d70dfa1b8404a8021114608bc00d83c30446317c10d82cf173e130a00bc01d00ea00b400285a1000e0024006800308da068c3e184c1121e2894430816d0f321e8437b86fd0dc200cc46b80950042228c117801b0786317c11182170bae005c03b8317038e085472f4017857e04a400b809904ad00ce0018075001a09dc03c88a2803b0074003402f855a2a2a016c0070012008e006800306520f5411f861d1bce042405d82b305f60ecc1ba80490fb21342004c00d000e000c01c8243055e00241d7803d0149008601383bb13fe0e7c00acd21150e054a008c00d000e000c1ea8329047e0bcc6f3816f0c3a0c5c1f080bb02120b9466b815b0766106c268400d8c62004400a8007000601d401080050046003408f801d005a0a3406e864b166e18fc01780a11069003600e802d0a82168414280dd0c962cdc31f802f02da) (ReplayFast.packedGroup 4 0x2420b400f801e002600d801d0011003e00f8411001a0d2c02b80230fce211c46b88610522020409b848d187a31744e78c5709fe1e943aa86db057206e415b812f071a00ac31d8c1b001d008e3188000803f023c02a40198c6e0002001c02d004500062368001032e25940224001802200cc00f88d7005e000c018804b10f200043f38049004a00f400c4025804a013c0208495058e0e641d9894b067a0ed425884fa809300cc001802f004a013c00f844d0496013401e8dc90cee0da402d838100a5000e00f800310f2004403088d6800700cc0178002808f0c2c16382d703ad00be00f8033039600bc018c04f039200f44a1402f803e007401789930fcd00be00f81cb00ae21840248047003a00c4017801111ae031c487404d809e125416384f904260eca025c04b1c29007e00f80470032013c4b680508097043c24a8050804b013c012820a803f005400880330c5e007c001c0190092011c00e80310742010400380031b1e017c15e404186520f5402683d90082012c0de405f825201da011c3d90476008c312404d80be011c194804d0175017e0238329041d00ce02f804f0066011c00c896d0079017e019801111ae017c43c8061800200543f3405f802200cc46b890f090a011c0248057003a0064017803110c200542c9831f0522)) (q (ReplayFast.packedGroup 3 0x8401f823f09c60cd40cd40098006008411f8043001233e405a4009847e010c005830f0011002e00185fb0499002611f800302520f7c02c862301960602001c03500120eb400080030c62243a001c00100120034001815f002e006402e801d0532002c1a38491001e00142d2866d0f3e1cd4226844b07f2006a00ec00902be1134006827909f213ac02384b68037006c1b6400f80121134006853307b200b45c8830308ce12da001c00d0022006400580230fce02040018491000e0a642d28b4080070064002800905ba00a400483d90006003406782dd0bea009c01d84fb015e0f32004cb37002a0004297800f121e) (ReplayFast.packedGroup 2 0x150002008c0088089006e1f9a000c3ed00320004170825f00e20112000c015000600dc011800112121f9c0068019000e00e42d28d850022235a000c019000217f400440018002000e0118037006a243a000c00100460064001805710c200341488037000e1f9c4518013000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h44 h58 h59 h64 h73 h84 h90 h92 h122 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3973,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1158 71),Z2154,Z2878⟩,⟨⟨Z453,Z4082,Z453,Z453⟩,(R Z1498 u89 89),Z2336,(R u59 Z3230 59)⟩,⟨⟨Z698,Z4158,Z698,Z698⟩,Z1627,(R u121 Z2516 121),Z3610⟩,⟨(R u84 Z903 84),(R u101 Z1892 101),(R u101 Z2729 101),Z3831⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4010,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1197,(R Z2217 u123 123),(R Z2909 u128 128)⟩,⟨⟨(R Z519 u9 9),Z4110,(R Z519 u9 9),(R Z519 u9 9)⟩,(R u90 Z1531 90),Z2367,Z3327⟩,⟨(R u71 Z740 71),Z1724,(R Z2589 u122 122),Z3656⟩,⟨(R u84 Z1000 84),(R u101 Z1937 101),Z2766,Z3877⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4044,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1227 84),Z2261,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z563,Z4126,Z563,Z563⟩,Z1554,Z2406,Z3385⟩,⟨Z778,Z1791,Z2648,Z3719⟩,⟨Z1051,Z2025,Z2794,Z3931⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4062,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u37 Z2278 37),(R u121 Z3149 121)⟩,⟨⟨Z628,Z4142,Z628,Z628⟩,Z1586,(R (R Z2460 u44 44) u64 64),Z3481⟩,⟨Z804,Z1853,(R u84 Z2680 84),Z3776⟩,⟨Z1101,Z2059,Z2831,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3977,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),(R Z2166 u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4093,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1503,Z2343,Z3257⟩,⟨⟨Z703,Z4162,Z703,Z703⟩,(R Z1631 u64 64),Z2541,Z3616⟩,⟨Z928,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2738 101),Z3859⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4014,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u84 Z1209 84),(R Z2222 u123 123),(R u121 Z2940 121)⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,Z1536,Z2371,Z3335⟩,⟨(R u71 Z749 71),Z1732,(R u59 Z2599 59),Z3670⟩,⟨(R u84 Z1012 84),(R u101 Z1941 101),Z2771,Z3881⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4048,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2265,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z579,Z4130,Z579,Z579⟩,Z1558,Z2415,Z3422⟩,⟨Z790,(R (R Z1817 u67 67) u97 97),Z2653,Z3752⟩,⟨(R (R Z1075 u69 69) u81 81),Z2033,Z2798,Z3939⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4068,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1413,(R u101 Z2307 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u73 Z638 73),Z4146,(R u73 Z638 73),(R u73 Z638 73)⟩,Z1592,Z2465,Z3501⟩,⟨Z808,Z1865,Z2684,Z3783⟩,⟨Z1117,(R u121 (R u73 Z2100 73) 121),Z2836,Z3958⟩⟩⟩,⟨⟨⟨⟨Z61,Z4001,Z61,Z61⟩,(R u71 Z1174 71),Z2170,Z2888⟩,⟨⟨(R u90 Z478 90),Z4101,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1510,Z2348,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z719 7),Z4166,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1654 u92 92) u128 128),(R (R Z2566 u49 49) u58 58),Z3620⟩,⟨(R Z942 u20 20),(R u37 Z1910 37),Z2748,Z3863⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4035,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1217,Z2253,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u73 Z532 73),Z4118,(R u73 Z532 73),(R u73 Z532 73)⟩,Z1540,Z2375,Z3351⟩,⟨Z764,Z1750,Z2636,Z3707⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1973 7) 37),Z2781,Z3905⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4054,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2269,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z596 u92 92),Z4134,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1565,Z2430,Z3434⟩,⟨Z796,Z1831,Z2661,Z3757⟩,⟨Z1088,Z2050,Z2803,Z3945⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4072,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R (R Z1470 u25 25) u61 61),(R u101 Z2316 101),Z3193⟩,⟨⟨Z675,Z4150,Z675,Z675⟩,Z1598,Z2474,Z3540⟩,⟨(R u1 Z823 1),Z1870,(R u84 Z2689 84),Z3822⟩,⟨Z1128,Z2117,Z2843,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1184,Z2201,Z2901⟩,⟨⟨Z493,Z4106,Z493,Z493⟩,Z1520,Z2361,Z3319⟩,⟨Z728,(R (R Z1658 u92 92) u128 128),Z2579,Z3641⟩,⟨Z961,(R u101 Z1932 101),Z2758,Z3873⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4040,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1222,Z2257,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R u90 Z1544 90),Z2382,Z3372⟩,⟨Z774,(R (R Z1761 u66 66) u97 97),(R Z2644 u123 123),Z3713⟩,⟨Z1027,(R u101 (R u71 Z1999 71) 101),Z2790,Z3923⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4058,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1384,Z2273,(R u121 Z3138 121)⟩,⟨⟨Z602,Z4138,Z602,Z602⟩,Z1582,(R (R Z2456 u44 44) u64 64),Z3452⟩,⟨Z800,Z1846,Z2676,Z3761⟩,⟨Z1094,Z2054,Z2807,Z3950⟩⟩,⟨⟨⟨(R u73 (R u65 Z428 65) 73),Z4076,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1477,Z2330,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z686,Z4154,Z686,Z686⟩,Z1606,(R Z2484 u128 128),Z3583⟩,⟨Z883,(R u37 Z1880 37),(R u84 Z2693 84),Z3827⟩,⟨(R u7 Z1141 7),(R (R Z2142 u41 41) u58 58),Z2856,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3974,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u71 Z1161 71),Z2156,(R Z2880 u64 64)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,(R Z1499 u89 89),Z2340,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z700,Z4159,Z700,Z700⟩,(R Z1628 u64 64),(R u121 Z2519 121),Z3613⟩,⟨(R u90 (R u84 Z905 84) 90),(R u101 Z1895 101),(R u101 Z2732 101),Z3832⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4011,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1198,(R Z2219 u123 123),(R Z2910 u128 128)⟩,⟨⟨(R u73 Z520 73),Z4111,(R u73 Z520 73),(R u73 Z520 73)⟩,(R u90 Z1532 90),Z2368,Z3328⟩,⟨(R u71 Z742 71),Z1726,(R Z2591 u122 122),Z3661⟩,⟨(R u84 Z1003 84),(R u101 Z1938 101),Z2767,Z3878⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4045,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1228,Z2262,Z3052⟩,⟨⟨(R Z569 u44 44),Z4127,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1555,Z2408,Z3386⟩,⟨Z785,Z1799,Z2649,Z3724⟩,⟨(R (R Z1070 u69 69) u81 81),Z2028,Z2795,Z3933⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4063,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1400,(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨⟨(R u73 Z631 73),Z4143,(R u73 Z631 73),(R u73 Z631 73)⟩,Z1588,(R (R Z2461 u44 44) u64 64),Z3483⟩,⟨Z805,Z1855,Z2681,Z3778⟩,⟨Z1102,Z2060,Z2832,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3978,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1169 71),(R Z2167 u122 122),(R Z2884 u64 64)⟩,⟨⟨(R u73 Z470 73),Z4095,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1504,Z2344,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z704,Z4163,Z704,Z704⟩,(R Z1632 u64 64),(R (R Z2562 u49 49) u58 58),Z3617⟩,⟨Z930,Z1905,(R u101 Z2740 101),Z3860⟩⟩,⟨⟨⟨Z264,Z4015,Z264,Z264⟩,Z1210,Z2250,(R u121 Z2942 121)⟩,⟨⟨Z526,Z4115,Z526,Z526⟩,(R u90 Z1537 90),Z2372,Z3337⟩,⟨(R u71 Z751 71),Z1734,Z2627,Z3675⟩,⟨(R (R u84 Z1017 84) u92 92),Z1957,Z2772,Z3895⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4049,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2266,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z583,Z4131,Z583,Z583⟩,Z1559,Z2418,Z3424⟩,⟨Z791,Z1818,Z2655,Z3753⟩,⟨Z1076,Z2034,Z2799,Z3941⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4069,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1420 u20 20) u26 26),(R u101 Z2310 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z649 u69 69),Z4147,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1594,Z2466,Z3506⟩,⟨Z809,Z1867,Z2685,Z3801⟩,⟨Z1123,(R u121 Z2102 121),Z2837,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1175 71),(R (R Z2192 u41 41) u44 44),Z2889⟩,⟨⟨Z479,Z4103,Z479,Z479⟩,Z1514,Z2356,(R Z3263 u123 123)⟩,⟨⟨(R u7 Z722 7),Z4167,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1655 u92 92) u128 128),(R Z2567 u58 58),Z3632⟩,⟨(R u84 Z948 84),(R u37 Z1912 37),Z2753,Z3864⟩⟩,⟨⟨⟨Z287,Z4036,Z287,Z287⟩,(R u84 Z1219 84),Z2254,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u73 Z535 73),Z4119,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1541,Z2377,Z3352⟩,⟨Z768,Z1752,Z2639,Z3708⟩,⟨(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1974 7) 37),Z2783,Z3907⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4055,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1341,Z2270,(R u121 Z3132 121)⟩,⟨⟨(R Z597 u92 92),Z4135,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1579,Z2432,Z3437⟩,⟨Z797,(R Z1839 u44 44),Z2664,Z3758⟩,⟨Z1089,Z2051,Z2804,Z3946⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z4073,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,(R (R Z1472 u25 25) u61 61),(R u101 Z2317 101),Z3204⟩,⟨⟨Z676,Z4151,Z676,Z676⟩,Z1600,Z2476,Z3542⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 Z1873 37),Z2690,Z3823⟩,⟨(R u7 Z1132 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2847,Z3965⟩⟩⟩,⟨⟨⟨⟨Z141,Z4007,Z141,Z141⟩,Z1186,Z2203,(R Z2906 u128 128)⟩,⟨⟨Z499,Z4107,Z499,Z499⟩,(R u90 Z1527 90),Z2362,Z3321⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1666 1) 37),Z2580,Z3645⟩,⟨(R (R Z969 u67 67) u81 81),(R u101 Z1933 101),Z2760,Z3874⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4041,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1223,Z2258,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,(R u90 Z1545 90),Z2383,Z3373⟩,⟨Z775,(R (R Z1763 u66 66) u97 97),(R Z2645 u123 123),Z3715⟩,⟨Z1028,(R u101 (R u71 Z2000 71) 101),Z2791,Z3925⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4059,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1388 u89 89) u92 92),Z2274,(R u121 Z3142 121)⟩,⟨⟨Z609,Z4139,Z609,Z609⟩,Z1583,(R Z2457 u44 44),Z3458⟩,⟨Z801,Z1849,(R u84 Z2677 84),Z3762⟩,⟨Z1095,Z2055,Z2810,Z3951⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),Z4077,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,(R Z1494 u89 89),Z2332,(R Z3209 u122 122)⟩,⟨⟨Z688,Z4155,Z688,Z688⟩,Z1608,(R Z2485 u128 128),Z3585⟩,⟨(R (R Z885 u20 20) u26 26),(R u37 (R Z1888 u5 5) 37),Z2694,Z3828⟩,⟨(R u7 Z1143 7),(R (R Z2143 u44 44) u58 58),Z2858,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3975,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1163 71),Z2161,(R Z2881 u64 64)⟩,⟨⟨Z458,Z4089,Z458,Z458⟩,Z1500,Z2341,Z3251⟩,⟨⟨Z701,Z4160,Z701,Z701⟩,(R Z1629 u64 64),(R u121 Z2525 121),Z3614⟩,⟨(R u90 Z908 90),(R u101 Z1896 101),(R u101 Z2734 101),Z3854⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4012,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1202,(R Z2220 u123 123),(R Z2911 u128 128)⟩,⟨⟨(R u73 Z522 73),Z4112,(R u73 Z522 73),(R u73 Z522 73)⟩,(R u90 Z1533 90),Z2369,Z3331⟩,⟨(R u71 Z745 71),Z1728,(R Z2592 u122 122),Z3663⟩,⟨(R u84 Z1008 84),(R u101 Z1939 101),Z2768,Z3879⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4046,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1232,Z2263,(R u59 Z3061 59)⟩,⟨⟨(R Z571 u44 44),Z4128,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1556,Z2411,Z3388⟩,⟨Z787,(R (R Z1813 u67 67) u97 97),Z2650,Z3739⟩,⟨(R (R Z1072 u69 69) u81 81),Z2029,Z2796,Z3935⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4064,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1401,(R (R Z2299 u41 41) u61 61),Z3158⟩,⟨⟨(R u73 Z632 73),Z4144,(R u73 Z632 73),(R u73 Z632 73)⟩,Z1589,Z2462,Z3488⟩,⟨Z806,Z1858,(R u84 Z2682 84),Z3780⟩,⟨Z1103,(R u121 Z2093 121),Z2833,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3979,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1171 71),(R Z2168 u122 122),(R Z2885 u64 64)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4097,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1508,Z2345,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u7 Z710 7),Z4164,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1634,(R (R Z2563 u49 49) u58 58),Z3618⟩,⟨Z932,(R u37 Z1906 37),(R u101 Z2742 101),Z3861⟩⟩,⟨⟨⟨Z267,Z4016,Z267,Z267⟩,(R u84 Z1213 84),Z2251,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z529,Z4116,Z529,Z529⟩,(R u90 Z1538 90),Z2373,Z3338⟩,⟨Z758,Z1735,Z2632,Z3689⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 (R u7 Z1962 7) 37),Z2773,Z3897⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4050,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2267,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z593 u92 92),Z4132,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1560,Z2420,Z3427⟩,⟨Z794,Z1824,Z2658,Z3754⟩,⟨Z1079,Z2048,Z2801,Z3943⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4070,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1447,(R u101 Z2311 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,Z1595,Z2468,Z3528⟩,⟨Z810,Z1868,(R u84 Z2686 84),Z3808⟩,⟨Z1124,(R u121 (R u73 Z2106 73) 121),Z2839,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4003,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1177,Z2197,Z2897⟩,⟨⟨(R u90 Z482 90),Z4104,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1515,Z2358,Z3317⟩,⟨(R u7 Z723 7),(R Z1656 u128 128),Z2573,Z3633⟩,⟨(R u84 Z950 84),(R u37 Z1915 37),Z2754,Z3866⟩⟩,⟨⟨⟨Z288,Z4038,Z288,Z288⟩,(R u84 Z1220 84),Z2255,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z538,Z4120,Z538,Z538⟩,Z1542,Z2379,Z3353⟩,⟨Z770,Z1755,(R Z2641 u123 123),Z3710⟩,⟨Z1023,(R u101 (R u71 Z1988 71) 101),Z2784,Z3915⟩⟩,⟨⟨⟨Z334,Z4056,Z334,Z334⟩,(R u59 Z1348 59),Z2271,(R u121 Z3136 121)⟩,⟨⟨(R Z598 u92 92),Z4136,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1580,Z2434,Z3439⟩,⟨Z798,(R Z1844 u44 44),Z2674,Z3759⟩,⟨Z1091,Z2052,Z2805,Z3948⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z4074,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1475,Z2325,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z678,Z4152,Z678,Z678⟩,Z1603,Z2479,Z3545⟩,⟨Z864,(R u37 Z1876 37),(R u84 Z2691 84),Z3824⟩,⟨(R u7 Z1137 7),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2850,Z3966⟩⟩⟩,⟨⟨⟨⟨Z156,Z4008,Z156,Z156⟩,Z1191,Z2205,(R Z2907 u128 128)⟩,⟨⟨Z500,Z4108,Z500,Z500⟩,Z1529,Z2365,Z3322⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1672 1) 37),Z2583,Z3653⟩,⟨(R u84 Z997 84),(R u101 Z1934 101),Z2762,Z3875⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4042,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1225 84),Z2259,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z558,Z4124,Z558,Z558⟩,Z1550,Z2388,Z3382⟩,⟨Z776,Z1765,(R Z2646 u123 123),Z3716⟩,⟨Z1030,Z2011,Z2792,Z3927⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4060,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2275,(R u121 Z3143 121)⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4140,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,Z1584,(R (R Z2458 u44 44) u64 64),Z3463⟩,⟨Z802,Z1851,Z2678,Z3763⟩,⟨Z1098,Z2056,Z2811,Z3952⟩⟩,⟨⟨⟨Z440,Z4078,Z440,Z440⟩,(R Z1495 u89 89),Z2333,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z691,Z4156,Z691,Z691⟩,Z1614,(R Z2486 u128 128),Z3589⟩,⟨(R Z887 u20 20),(R u101 Z1889 101),Z2700,Z3829⟩,⟨(R u7 Z1149 7),Z2144,Z2859,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1165 71),(R Z2164 u122 122),Z2882⟩,⟨⟨(R u73 Z467 73),Z4091,(R u73 Z467 73),(R u73 Z467 73)⟩,Z1502,Z2342,Z3252⟩,⟨⟨Z702,Z4161,Z702,Z702⟩,(R Z1630 u64 64),(R (R Z2537 u81 81) u97 97),Z3615⟩,⟨Z917,(R u101 Z1901 101),(R u101 Z2736 101),Z3858⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4013,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1205 u20 20),(R Z2221 u123 123),(R u121 Z2939 121)⟩,⟨⟨(R u73 Z523 73),Z4113,(R u73 Z523 73),(R u73 Z523 73)⟩,Z1535,Z2370,Z3333⟩,⟨(R u71 Z748 71),Z1729,Z2594,Z3665⟩,⟨(R u84 Z1009 84),(R u101 Z1940 101),Z2770,Z3880⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4047,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u90 Z1331 90),Z2264,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z572 u44 44),Z4129,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1557,Z2414,Z3390⟩,⟨Z788,(R (R Z1814 u67 67) u97 97),Z2652,Z3750⟩,⟨(R (R Z1074 u69 69) u81 81),Z2031,Z2797,Z3937⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4067,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1404,(R u101 Z2304 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z635,Z4145,Z635,Z635⟩,Z1590,Z2463,Z3495⟩,⟨Z807,Z1859,(R u84 Z2683 84),Z3782⟩,⟨Z1104,(R u121 Z2096 121),Z2834,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4000,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z2886⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4099,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1509,Z2346,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4165,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1635,(R (R Z2565 u49 49) u58 58),Z3619⟩,⟨(R Z940 u20 20),(R u37 Z1909 37),(R u101 Z2745 101),Z3862⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4034,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1215 84),Z2252,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u73 Z531 73),Z4117,(R u73 Z531 73),(R u73 Z531 73)⟩,(R u90 Z1539 90),Z2374,Z3339⟩,⟨Z759,Z1749,Z2633,Z3690⟩,⟨(R (R u84 Z1020 84) u92 92),(R u37 (R u7 Z1971 7) 37),Z2780,Z3901⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4053,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2268,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z595 u92 92),Z4133,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1564,Z2427,Z3433⟩,⟨Z795,Z1830,Z2659,Z3756⟩,⟨Z1087,Z2049,Z2802,Z3944⟩⟩,⟨⟨⟨Z386,Z4071,Z386,Z386⟩,(R (R Z1469 u25 25) u61 61),(R u101 Z2313 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z661,Z4149,Z661,Z661⟩,Z1597,Z2472,Z3534⟩,⟨(R u1 Z817 1),Z1869,(R u84 Z2688 84),Z3820⟩,⟨Z1126,(R u121 (R u73 Z2109 73) 121),Z2841,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,Z2200,Z2898⟩,⟨⟨(R u90 Z485 90),Z4105,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1516,Z2359,Z3318⟩,⟨(R u7 Z725 7),(R (R Z1657 u92 92) u128 128),Z2577,Z3635⟩,⟨(R u84 Z952 84),Z1931,Z2755,Z3868⟩⟩,⟨⟨⟨Z289,Z4039,Z289,Z289⟩,(R u84 Z1221 84),Z2256,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R Z544 u67 67),Z4121,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u90 Z1543 90),Z2380,Z3359⟩,⟨Z771,(R (R Z1760 u66 66) u97 97),(R Z2642 u123 123),Z3712⟩,⟨Z1025,(R u101 (R u71 Z1997 71) 101),Z2788,Z3918⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4057,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1362 u25 25),Z2272,(R u121 Z3137 121)⟩,⟨⟨Z599,Z4137,Z599,Z599⟩,Z1581,Z2435,Z3443⟩,⟨Z799,Z1845,Z2675,Z3760⟩,⟨Z1092,Z2053,Z2806,Z3949⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z4075,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1476,Z2329,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z681,Z4153,Z681,Z681⟩,Z1605,(R Z2482 u128 128),Z3572⟩,⟨Z871,(R u37 Z1879 37),(R u84 Z2692 84),Z3825⟩,⟨(R u7 Z1139 7),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2855,Z3968⟩⟩⟩,⟨⟨⟨⟨Z159,Z4009,Z159,Z159⟩,Z1196,Z2207,Z2908⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,Z1530,Z2366,Z3325⟩,⟨(R u71 Z739 71),Z1712,(R Z2588 u122 122),Z3654⟩,⟨(R u84 Z999 84),(R u101 Z1936 101),Z2764,Z3876⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4043,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1226 84),Z2260,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z560,Z4125,Z560,Z560⟩,Z1553,Z2389,Z3384⟩,⟨Z777,Z1773,Z2647,Z3718⟩,⟨Z1032,Z2022,Z2793,Z3929⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4061,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2276,(R u121 Z3144 121)⟩,⟨⟨(R u73 Z626 73),Z4141,(R u73 Z626 73),(R u73 Z626 73)⟩,Z1585,(R Z2459 u64 64),Z3477⟩,⟨Z803,Z1852,Z2679,Z3764⟩,⟨Z1100,Z2057,Z2813,Z3953⟩⟩,⟨⟨⟨Z451,Z4079,Z451,Z451⟩,(R Z1496 u89 89),Z2335,Z3211⟩,⟨⟨Z694,Z4157,Z694,Z694⟩,Z1623,(R Z2487 u128 128),Z3593⟩,⟨(R u90 (R u84 Z901 84) 90),(R u101 Z1891 101),(R (R Z2722 u49 49) u61 61),Z3830⟩,⟨Z1151,Z2152,Z2875,Z3972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
