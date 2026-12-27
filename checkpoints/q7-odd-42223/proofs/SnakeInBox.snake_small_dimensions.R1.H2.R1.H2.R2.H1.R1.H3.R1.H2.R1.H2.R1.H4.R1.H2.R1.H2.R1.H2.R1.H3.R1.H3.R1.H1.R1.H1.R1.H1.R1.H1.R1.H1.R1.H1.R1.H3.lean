import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2472014 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (lf 55528357437477) (lf 69823216672815) (lf 57731273269289)) (node (node (lf 112711552835717) (lf 109961363914776) (lf 112711552835717) (lf 112711552835717)) (lf 15637749927) (lf 99135754527527676485877828) (lf 139654017663150)) (node (node (lf 12215107735) (lf 136351656640566) (lf 12215107735) (lf 12215107735)) (lf 16040452267) (lf 188022797303878) (lf 3219847)) (node (lf 14966595743) (lf 12953493657) (lf 53332690051105) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 140200551866551) (lf 1117020816129425576)) (node (node (lf 5435957257) (lf 126454307012636) (lf 5435957257) (lf 5435957257)) (lf 129205167038635) (lf 876635) (lf 8389615675)) (node (node (lf 14563877001) (lf 1572928) (lf 14563877001) (lf 14563877001)) (lf 106114751783085) (lf 15101272265) (lf 3178765)) (node (lf 35736342732817) (lf 67623924883483) (lf 9445746397716005126304) (lf 3359031))) (node (node (node (lf 40133852274697) (lf 3359091) (lf 40133852274697) (lf 40133852274697)) (lf 56628540153895) (lf 12953575585) (lf 68726792478821)) (node (node (lf 3422740499) (lf 138549740404776) (lf 3422740499) (lf 3422740499)) (lf 11068532859376786243596) (lf 14832771277) (lf 140754468831420)) (node (node (lf 51129237069837) (lf 139653010145376) (lf 51129237069837) (lf 51129237069837)) (lf 1482805) (lf 53332555816989) (lf 3326229)) (node (lf 106113677893785) (lf 139100906021045) (lf 13134568224772871192612) (lf 3522881))) (node (node (node (lf 900812294115631236) (lf 3473789) (lf 900812294115631236) (lf 900812294115631236)) (lf 1384489) (lf 15369576645) (lf 139104127393965)) (node (node (lf 12147957909) (lf 105565196386356) (lf 12147957909) (lf 12147957909)) (lf 3288719403) (lf 123709085556937) (lf 141304359002361)) (node (lf 8117414157133615939724) (lf 1396146124410372118) (lf 16980353181) (lf 3440925)) (node (lf 6644080675) (lf 9298023808193998979228) (lf 13208337187768711561254) (lf 3244363)))) (node (node (node (node (lf 1327236) (lf 3408225) (lf 1327236) (lf 1327236)) (lf 29140078338053) (lf 96114251522628260181950494) (lf 66527500509225)) (node (node (lf 253969) (lf 136349643374616) (lf 253969) (lf 253969)) (lf 1400875) (lf 99135754527527676485861384) (lf 203417839222834)) (node (node (lf 48930482233367) (lf 109963645616186) (lf 48930482233367) (lf 48930482233367)) (lf 8781505959783715651750) (lf 188022797156374) (lf 3293443)) (node (lf 12819095703) (lf 16711590041) (lf 12986944728738600517664) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3539303) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 140200551833759) (lf 1925227)) (node (node (lf 82209907429036952849055752) (lf 139648446742556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1053937981860438178) (lf 1679437) (lf 8255266875)) (node (node (lf 32437539397651) (lf 123158724870216) (lf 32437539397651) (lf 32437539397651)) (lf 106114751766673) (lf 14564270233) (lf 3162383)) (node (lf 53328528744465) (lf 105015911211163) (lf 7181475939) (lf 3506487))) (node (node (node (lf 9740205143287027277828) (lf 3408249) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144912193109418018) (lf 17248559293) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 102266124582956) (lf 29138736029715) (lf 29138736029715)) (lf 103915460059301) (lf 13758931085) (lf 2089087)) (node (node (lf 85837127537679366701088780) (lf 138553766936676) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 169328347856916) (lf 68725987057693) (lf 3375385)) (node (lf 123708011454621) (lf 106115557138605) (lf 129757943210180) (lf 3342661))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663433) (lf 15369543813) (lf 1135037413930401964)) (node (node (lf 12147925125) (lf 126455917625396) (lf 12147925125) (lf 12147925125)) (lf 3154468903) (lf 114912656949392) (lf 141304358969537)) (node (lf 2214846487) (lf 104465886920854) (lf 69825498701915) (lf 3244321)) (node (lf 11476967587) (lf 35738356244511) (lf 131407143297191) (lf 3457357)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (lf 88255274378863047984037892) (lf 140200686117051) (lf 128108608659625)) (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (lf 58827831861283) (lf 114912455598217) (lf 25233924184)) (node (node (lf 10330573015638421454868) (lf 1523770) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 35737416622121) (lf 6510288921) (lf 3416479)) (node (lf 35736342749213) (lf 16711491737) (lf 123710025212065) (lf 3244337))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 1441187619047604256) (lf 7449960547)) (node (node (lf 14026940553) (lf 102265856147496) (lf 14026940553) (lf 14026940553)) (lf 59926672416811) (lf 5436448781) (lf 1711436586065690716)) (node (node (lf 10404224882845128286226) (lf 136352864600136) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959857203) (lf 136904298930329) (lf 3293455)) (node (lf 87046200935750735069642768) (lf 103366643761306) (lf 13060772241828668530722) (lf 3522875))) (node (node (node (lf 92919001325701) (lf 3506553) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 9445602264933595480224) (lf 13429720636300764741676)) (node (node (lf 29138736029701) (lf 125355869110316) (lf 29138736029701) (lf 29138736029701)) (lf 130304812916909) (lf 1712209) (lf 1720444884831944766)) (node (node (lf 88521223397525) (lf 138553901154406) (lf 88521223397525) (lf 88521223397525)) (lf 12148056213) (lf 15101305037) (lf 3490073)) (node (lf 7084274890716363292816) (lf 139101174472877) (lf 1062977070777794724) (lf 3375433))) (node (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920688686960707141640) (lf 179227241021511) (lf 69826438324271)) (node (node (lf 1677910035) (lf 139650057355316) (lf 1677910035) (lf 1677910035)) (lf 7449468967) (lf 1810629) (lf 141304224555201)) (node (lf 4228112411) (lf 16711606453) (lf 8523604059) (lf 3227943)) (node (lf 24741763391523) (lf 69823350956087) (lf 127558852591782) (lf 3359063)))) (node (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (lf 99517413499043) (lf 140200686117039) (lf 136904835899593)) (node (node (lf 1140957193) (lf 105563585773596) (lf 1140957193) (lf 1140957193)) (lf 96218878664867) (lf 8560226109437932765320) (lf 140754200363224)) (node (node (lf 10268893333) (lf 109964048269376) (lf 10268893333) (lf 10268893333)) (lf 35737416572945) (lf 66526963769417) (lf 3547567)) (node (lf 53330676293663) (lf 1116998272919339160) (lf 123709890896033) (lf 3424565))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 22541666164741) (lf 22541666164741)) (lf 30239321546787) (lf 1441187619047604256) (lf 15906726059)) (node (node (lf 7674638256168252833928) (lf 125355600674856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068262641749675245580) (lf 7315628109) (lf 208915598770268)) (node (node (lf 10604478619) (lf 126458870415456) (lf 10604478619) (lf 10604478619)) (lf 3691405347) (lf 6241869851) (lf 3358995)) (node (lf 123705863954589) (lf 106115557187741) (lf 59930162274341) (lf 3408193))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (lf 127005875364007) (lf 55530505150469) (lf 139104127639725)) (node (node (lf 86321931657349) (lf 138550008840236) (lf 86321931657349) (lf 86321931657349)) (lf 8707655931444491223180) (lf 53331750363153) (lf 140754603065534)) (node (node (lf 103914386186381) (lf 2080894) (lf 103914386186381) (lf 103914386186381)) (lf 30239992635415) (lf 123709890863261) (lf 3277083)) (node (lf 1335331) (lf 139100905971869) (lf 61029808365639) (lf 3490121))) (node (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331913224) (lf 1646665) (lf 140203773485287)) (node (node (lf 3691175955) (lf 123157516910646) (lf 3691175955) (lf 3691175955)) (lf 12819243183) (lf 120960776175764) (lf 1157563659344150720)) (node (lf 6375858207) (lf 12282306713) (lf 15034212510) (lf 3408169)) (node (lf 55528357404707) (lf 34638576148511) (lf 57731273498697) (lf 3490135))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 29139809902597) (lf 69823216672799) (lf 66527500738633)) (node (node (lf 112711552966797) (lf 123155503644696) (lf 112711552966797) (lf 112711552966797)) (lf 15637749925) (lf 99135164195684672269221896) (lf 1007715)) (node (node (lf 1253401) (lf 138550679928886) (lf 1253401) (lf 1253401)) (lf 12819226791) (lf 188022797303830) (lf 3227907)) (node (lf 10671579287) (lf 16711688373) (lf 53332689952801) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (lf 125905692598437) (lf 140200551866543) (lf 1049465172316979368)) (node (node (lf 3288604689) (lf 1277980) (lf 3288604689) (lf 3288604689)) (lf 102816082649251) (lf 181426532859980) (lf 8523833451)) (node (node (lf 7969714099905612644488) (lf 136352327729216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751783081) (lf 16711950553) (lf 3195149)) (node (lf 53328528777233) (lf 11585104751532957909034) (lf 9445746397715736690848) (lf 3408183))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137507) (lf 17248559295) (lf 59930565189677)) (node (node (lf 10109040946669330530323) (lf 139649252048936) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 103915728511147) (lf 15906513101) (lf 140754468700348)) (node (node (lf 18143888187405) (lf 126459138850916) (lf 18143888187405) (lf 18143888187405)) (lf 29140480991253) (lf 68725718605853) (lf 3211543)) (node (lf 123705863938201) (lf 103916399599773) (lf 13134568226422339960868) (lf 3547567))) (node (node (node (lf 900812294652502148) (lf 3506557) (lf 900812294652502148) (lf 900812294652502148)) (lf 26940786663461) (lf 13490495621) (lf 1135037413930598604)) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (lf 3288719399) (lf 123709085556881) (lf 141304359002337)) (node (lf 8117414155484147122316) (lf 1396149973036613654) (lf 139103053652125) (lf 3490077)) (node (lf 2886000675) (lf 1564735) (lf 13208364209916567142438) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (lf 55528894341157) (lf 106115691405495) (lf 13282196222757368004680)) (node (node (lf 385041) (lf 138548666662936) (lf 385041) (lf 385041)) (lf 32438747504683) (lf 128106595147973) (lf 2039929)) (node (node (lf 48930482233365) (lf 123157785346106) (lf 48930482233365) (lf 48930482233365)) (lf 1450033) (lf 1777753) (lf 3318163)) (node (lf 14966579351) (lf 12953395353) (lf 12986944728738600452128) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (lf 99517413499013) (lf 9371810785588483047582) (lf 7449976939)) (node (node (lf 10805715085) (lf 94569274638376) (lf 10805715085) (lf 10805715085)) (lf 1053944579064430763) (lf 5436448837) (lf 8255135803)) (node (node (lf 50029725442067) (lf 125357748158536) (lf 50029725442067) (lf 50029725442067)) (lf 106114751733905) (lf 16711884953) (lf 3211535)) (node (lf 53330676293657) (lf 104466222637226) (lf 6778806307) (lf 3522871))) (node (node (node (lf 9740205152083120300036) (lf 3424633) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 96218610196643) (lf 12953460897) (lf 59930162339885)) (node (node (lf 29139004465171) (lf 105564659515436) (lf 29139004465171) (lf 29139004465171)) (lf 130303739125925) (lf 15906611405) (lf 69827243663423)) (node (node (lf 10478164982626875818004) (lf 139653278580836) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1387137825643986964) (lf 68725718491165) (lf 3408153)) (node (lf 123705863905425) (lf 106115557138589) (lf 129757943210148) (lf 3211591))) (node (node (node (lf 24740957888517) (lf 3408255) (lf 24740957888517) (lf 24740957888517)) (lf 57727649128487) (lf 1026932878649892996) (lf 1135037413527748780)) (node (node (lf 810733705035423876) (lf 1474612) (lf 810733705035423876) (lf 810733705035423876)) (lf 4228243499) (lf 123159329734800) (lf 141304358772929)) (node (lf 4228128799) (lf 12953510069) (lf 8523620447) (lf 3359011)) (node (lf 11476983971) (lf 69823350956091) (lf 130857454854342) (lf 3178833)))) (node (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 106115691372719) (lf 136904835915977)) (node (node (lf 1433759) (lf 98966515908636) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 128107668906121) (lf 206716307046488)) (node (node (lf 10330573011789929414664) (lf 136351925076026) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35737416605737) (lf 8120901705) (lf 3449251)) (node (lf 53328528793629) (lf 864791196094234776) (lf 141302345490649) (lf 3309873))) (node (node (node (lf 13745036271621) (lf 3342701) (lf 13745036271621) (lf 13745036271621)) (lf 8412490009117514285188) (lf 175926223028272) (lf 8255299691)) (node (node (lf 11879587985) (lf 105564391079976) (lf 11879587985) (lf 11879587985)) (lf 59926403964965) (lf 6241755205) (lf 208915598884972)) (node (node (lf 10404368998033204142098) (lf 138551887888456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3557187619) (lf 136903761928345) (lf 3326223)) (node (lf 87046201075363972919820304) (lf 104466155389082) (lf 1876069) (lf 3277119))) (node (node (node (lf 110511187370117) (lf 3539321) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 1613893) (lf 13429788191944845393964)) (node (node (lf 29139004465157) (lf 126455380754476) (lf 29139004465157) (lf 29139004465157)) (lf 130303739076749) (lf 53331750395977) (lf 1720444884026638398)) (node (node (lf 88521223397517) (lf 139653412798566) (lf 88521223397517) (lf 88521223397517)) (lf 103366241058964) (lf 16980386013) (lf 3522841)) (node (lf 8265006124671624773784) (lf 139101174472861) (lf 1892455) (lf 3408201))) (node (node (node (lf 9887797121271134789636) (lf 85772107743256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940892388331929636) (lf 1638599) (lf 69826438291503)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 7449600047) (lf 1810581) (lf 141303956119745)) (node (lf 6375596059) (lf 12953510057) (lf 8523603999) (lf 3260711)) (node (lf 29139809902627) (lf 69823350956079) (lf 130857387475110) (lf 3408215)))) (node (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (lf 125905692565667) (lf 140200686117023) (lf 136904835899561)) (node (node (lf 2214731789) (lf 109961632350236) (lf 2214731789) (lf 2214731789)) (lf 102816082665643) (lf 8560262138234951729288) (lf 8523849851)) (node (node (lf 10805780629) (lf 123158187999296) (lf 10805780629) (lf 10805780629)) (lf 11215841098488869093392) (lf 53332287234073) (lf 3383707)) (node (lf 18143888220177) (lf 1116998272785121432) (lf 9445746397716005191888) (lf 3473717))) (node (node (node (lf 40133852209157) (lf 3309935) (lf 40133852209157) (lf 40133852209157)) (lf 56627600613411) (lf 175926222913568) (lf 16040943787)) (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786292772) (lf 7315496973) (lf 141304224653533)) (node (node (lf 12483543195) (lf 1835104) (lf 12483543195) (lf 12483543195)) (lf 3691405331) (lf 6376087579) (lf 3490067)) (node (lf 123705863954585) (lf 139101174472891) (lf 13134568226422340206660) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (lf 819750800968704162) (lf 1459208065542299652) (lf 139104127590605)) (node (node (lf 99516339658901) (lf 139649520484396) (lf 99516339658901) (lf 99516339658901)) (lf 8707709976289488486540) (lf 1513262256791060552) (lf 140754602934462)) (node (node (lf 6936696433977169445004) (lf 138555109113976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 34638307581975) (lf 139103322218653) (lf 3326235)) (node (lf 2617548835) (lf 139100905906333) (lf 61029808136231) (lf 3539273))) (node (node (node (lf 112710479126669) (lf 100065759117336) (lf 112710479126669) (lf 112710479126669)) (lf 11342766245) (lf 44535120453641) (lf 140203773485231)) (node (node (lf 3691241495) (lf 125356540198966) (lf 3691241495) (lf 3691241495)) (lf 16040468655) (lf 6376071191) (lf 3162371)) (node (lf 10805829787) (lf 16711606441) (lf 17047478430) (lf 3424553)) (node (lf 55528894275619) (lf 69823216705591) (lf 57731273498665) (lf 3539287))))) (node (node (node (node (node (lf 141839281831940) (lf 3342687) (lf 141839281831940) (lf 141839281831940)) (lf 55528894308389) (lf 96111964126363120197550110) (lf 66527500738601)) (node (node (lf 918820095555379332) (lf 125354526933016) (lf 918820095555379332) (lf 918820095555379332)) (lf 15637815465) (lf 99135754527523827993837576) (lf 1007667)) (node (node (lf 18143619768341) (lf 139650191573046) (lf 18143619768341) (lf 18143619768341)) (lf 16040452263) (lf 188022394503190) (lf 3252619)) (node (lf 12819095707) (lf 12148088985) (lf 53332555800609) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 140200551866527) (lf 1117020816129196200)) (node (node (lf 5436088337) (lf 136349911810076) (lf 5436088337) (lf 5436088337)) (lf 129205167055019) (lf 1925325) (lf 8523833435)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 106114751766697) (lf 15101272217) (lf 3244301)) (node (lf 53330676293661) (lf 11585104751532957909018) (lf 9445746396616225063072) (lf 3424567))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 10846928735012546469922) (lf 141300197744801) (lf 68726792478765)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (lf 97318390292621) (lf 14832738501) (lf 1153060608667254972)) (node (node (lf 51129505521685) (lf 1867876) (lf 51129505521685) (lf 51129505521685)) (lf 1387137825643986964) (lf 68725987057741) (lf 3227927)) (node (lf 106113677893777) (lf 139100906021037) (lf 130307766132933) (lf 3178821))) (node (node (node (lf 900812294652559497) (lf 3539325) (lf 900812294652559497) (lf 900812294652559497)) (lf 22542605918217) (lf 15369609413) (lf 1135037413930598572)) (node (node (lf 10537312389) (lf 123157382692916) (lf 10537312389) (lf 10537312389)) (lf 4228259887) (lf 123709085524113) (lf 141304359002305)) (node (lf 8117414157133615890572) (lf 12819292327) (lf 1826911) (lf 3522845)) (node (lf 87650737709102135901454371) (lf 35738356244535) (lf 131407277777063) (lf 3293515)))) (node (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (lf 55528357404677) (lf 106115691405487) (lf 136904835916005)) (node (node (lf 148437157003280) (lf 139648178307096) (lf 148437157003280) (lf 148437157003280)) (lf 32438613270563) (lf 128107132035271) (lf 206716307046488)) (node (node (lf 48930482233353) (lf 125356808634426) (lf 48930482233353) (lf 48930482233353)) (lf 26941189365801) (lf 6510288969) (lf 3326211)) (node (lf 1318945) (lf 16711688361) (lf 12986944728738332016672) (lf 3522861))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (lf 125906229502117) (lf 1581121) (lf 7315742819)) (node (node (lf 10805715081) (lf 98967321215016) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 6241787981) (lf 2072701)) (node (node (lf 50031738724379) (lf 126457259802696) (lf 50031738724379) (lf 50031738724379)) (lf 864788446912512144) (lf 136904298930377) (lf 3244303)) (node (lf 53330676293649) (lf 104466222637210) (lf 7181492323) (lf 3359035))) (node (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (lf 100616656707747) (lf 17248559281) (lf 68726792233005)) (node (node (lf 15944596496389) (lf 109962706092076) (lf 15944596496389) (lf 15944596496389)) (lf 130303739125901) (lf 15906480269) (lf 1720444884832075870)) (node (node (lf 10478164982626875817996) (lf 1884262) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 169328347742228) (lf 12839366271999406604316) (lf 3424537)) (node (lf 123708011454617) (lf 139101174472885) (lf 127558718357668) (lf 3227975))) (node (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (lf 57727112241161) (lf 1630279) (lf 1957999)) (node (node (lf 1237015) (lf 136351522422836) (lf 1237015) (lf 1237015)) (lf 7449468971) (lf 1810649) (lf 141304224751841)) (node (lf 6375612447) (lf 12282405033) (lf 6510338079) (lf 3178789)) (node (lf 93469629776035) (lf 35738356211759) (lf 130857454854310) (lf 3211601)))) (node (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (lf 99517145063587) (lf 106115691372703) (lf 136904835915945)) (node (node (lf 11678236816) (lf 100066027552796) (lf 11678236816) (lf 11678236816)) (lf 10994736881380318609451) (lf 8560262142083443769540) (lf 206716307046488)) (node (node (lf 10330573015638421454856) (lf 138550948364346) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 26941055115281) (lf 5973286937) (lf 3482023)) (node (lf 35736342749209) (lf 1116998272919437480) (lf 123710025179297) (lf 3375413))) (node (node (node (lf 22541129293829) (lf 3211631) (lf 22541129293829) (lf 22541129293829)) (lf 8412526037914533249156) (lf 175926223028256) (lf 7449960491)) (node (node (lf 14027071633) (lf 109962437656616) (lf 14027071633) (lf 14027071633)) (lf 26941055082509) (lf 7315497029) (lf 208915598884956)) (node (node (lf 10404369013426501148690) (lf 139651399532616) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3557187603) (lf 1117015867454455960) (lf 3457297)) (node (lf 88521357631641) (lf 106115557187765) (lf 59930162520101) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 100617059360931) (lf 55530505183301) (lf 139104127639781)) (node (node (lf 10182728842672787832836) (lf 1409068) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 6936768500368374268044) (lf 44535388905489) (lf 141304358887615)) (node (node (lf 121506840682651) (lf 2031736) (lf 121506840682651) (lf 121506840682651)) (lf 1499191) (lf 15101304989) (lf 3195163)) (node (lf 8265006124671624741008) (lf 103915996946589) (lf 61029942616135) (lf 3424585))) (node (node (node (lf 86321394720901) (lf 92369177608216) (lf 86321394720901) (lf 86321394720901)) (lf 10920940888539839889416) (lf 15436677319) (lf 1648378493627318318)) (node (node (lf 2080579607) (lf 105565330604086) (lf 2080579607) (lf 2080579607)) (lf 11879702699) (lf 1613973) (lf 1157564759124213952)) (node (lf 4228112407) (lf 12953510041) (lf 12913288357932669026334) (lf 3309863)) (node (lf 55528088969251) (lf 69823350956063) (lf 1908841) (lf 3424599)))) (node (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (lf 125906229436579) (lf 105015911309487) (lf 128108474212521)) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (lf 102815948431523) (lf 8560262142083443753096) (lf 8389615723)) (node (node (lf 10268876937) (lf 125357211287616) (lf 10268876937) (lf 10268876937)) (lf 11215908654132681342992) (lf 66526963769369) (lf 3178761)) (node (lf 35736342732825) (lf 1531963) (lf 8302034753247350751392) (lf 3506485))) (node (node (node (lf 40134925950981) (lf 3342703) (lf 40134925950981) (lf 40134925950981)) (lf 30239724216359) (lf 12953575613) (lf 130857723322538)) (node (node (lf 1812111379) (lf 1376296) (lf 1812111379) (lf 1812111379)) (lf 11068532859376786292748) (lf 100344827939109294114897932) (lf 141304224653501)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (lf 3959840803) (lf 1810525) (lf 3178773)) (node (lf 123708011454623) (lf 103916399665325) (lf 13134568226422340206628) (lf 3473729))) (node (node (node (lf 756688309946753156) (lf 3416479) (lf 756688309946753156) (lf 756688309946753156)) (lf 1035923583082487970) (lf 1459221259950268420) (lf 139104127590573)) (node (node (lf 10537345173) (lf 100067638165556) (lf 10537345173) (lf 10537345173)) (lf 8707709974640019669132) (lf 1513254010118275088) (lf 1153061708313116862)) (node (node (lf 8117288054694580748428) (lf 139654889193596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1396149973036711974) (lf 16980353229) (lf 3375389)) (node (lf 2885984291) (lf 9298023808194401697948) (lf 13208364209916567371846) (lf 3162443))) (node (node (node (lf 95118293049477) (lf 102264782405656) (lf 95118293049477) (lf 95118293049477)) (lf 11879653543) (lf 48933166964745) (lf 140203773452463)) (node (node (lf 10256632915856673923090) (lf 126456051843126) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11745452199) (lf 5973270551) (lf 3187075)) (node (lf 10805829783) (lf 16711606425) (lf 1843297) (lf 3457321)) (node (lf 29140078370853) (lf 69823216705583) (lf 66527500755017) (lf 3195229))))) (node (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 96114251527134608856825886) (lf 57731139051561)) (node (node (lf 918828891648401540) (lf 1245208) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 99135754527527676485877768) (lf 811059)) (node (node (lf 48929945346069) (lf 105565599039546) (lf 48929945346069) (lf 48929945346069)) (lf 16040583343) (lf 1540282755513368598) (lf 3285391)) (node (lf 14966579355) (lf 16711590057) (lf 12986944728738600517712) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3506535) (lf 11074117765) (lf 11074117765)) (lf 125906229469349) (lf 140200551833775) (lf 1117020815994978472)) (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 129205167022243) (lf 1917132) (lf 8523833403)) (node (node (lf 32437673631771) (lf 139650862661696) (lf 32437673631771) (lf 32437673631771)) (lf 97318390276241) (lf 16711885001) (lf 3326221)) (node (lf 35736342700049) (lf 11585104749883086422042) (lf 6913040483) (lf 3473719))) (node (node (node (lf 9740061028098951421956) (lf 3375481) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10847144907794660253730) (lf 12953559201) (lf 68726792429645)) (node (node (lf 15944596496403) (lf 100067101294636) (lf 15944596496403) (lf 15944596496403)) (lf 130304007577771) (lf 15906480325) (lf 139104060407996)) (node (node (lf 10477894764999764770828) (lf 136354743648356) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 169328347856932) (lf 53332555702301) (lf 3277079)) (node (lf 123705863938193) (lf 139100906021021) (lf 130307766132901) (lf 3227973))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (lf 57727112241189) (lf 13758931077) (lf 1067481769849749676)) (node (node (lf 12147990677) (lf 125356405981236) (lf 12147990677) (lf 12147990677)) (lf 7449485359) (lf 123159329734856) (lf 141304358969569)) (node (lf 2214846491) (lf 12819292311) (lf 6510338139) (lf 3178785)) (node (lf 11208532131) (lf 35738356244527) (lf 128108608413863) (lf 3342667)))) (node (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (lf 55528894275589) (lf 106115691405471) (lf 128108608659657)) (node (node (lf 1302673) (lf 92369446043676) (lf 1302673) (lf 1302673)) (lf 58827831877675) (lf 128107132035269) (lf 25233924200)) (node (node (lf 10330320810210796666888) (lf 126456320278586) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737416622125) (lf 8120967257) (lf 3350935)) (node (lf 18144022470681) (lf 16711688345) (lf 12986944727638820388896) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 35738356162593) (lf 7315742763)) (node (node (lf 11879456905) (lf 100066832859176) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 7315529805) (lf 68727732019293)) (node (node (lf 50031738740763) (lf 1638472) (lf 50031738740763) (lf 50031738740763)) (lf 3691421747) (lf 123709622395033) (lf 3260687)) (node (lf 87045020344130017658339344) (lf 855787295844155546) (lf 6913024035) (lf 3391803))) (node (node (node (lf 92918464454789) (lf 3473785) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 17248559265) (lf 13429788191944845590604)) (node (node (lf 29139004497941) (lf 123156845821996) (lf 29139004497941) (lf 29139004497941)) (lf 130304007577765) (lf 8707854109071898083468) (lf 1720444884832075838)) (node (node (lf 10478164982626875768844) (lf 136354877866086) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12685058213) (lf 12839492372788972978204) (lf 3473689)) (node (lf 123708011454609) (lf 106115557073053) (lf 129757741613220) (lf 3342663))) (node (node (node (lf 9887797112474236461060) (lf 3506559) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26940786647049) (lf 6912811079) (lf 69826438324327)) (node (node (lf 30238247673875) (lf 138550545711156) (lf 30238247673875) (lf 30238247673875)) (lf 4228243495) (lf 1777861) (lf 141304224751809)) (node (lf 2080595991) (lf 12282405017) (lf 69825498701855) (lf 3211559)) (node (lf 1351717) (lf 35738356211743) (lf 1071984270166769830) (lf 3342673)))) (node (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (lf 125905424130211) (lf 140200686117047) (lf 128108608430249)) (node (node (lf 1187857) (lf 102265050841116) (lf 1187857) (lf 1187857)) (lf 10994736881380318601250) (lf 7969930299079227113608) (lf 16712016089)) (node (node (lf 10330573015638421438472) (lf 139650460008506) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 35737416605713) (lf 8120901657) (lf 3514795)) (node (lf 53328528793625) (lf 1116992775226982552) (lf 141302345474257) (lf 3391797))) (node (node (node (lf 40133315338245) (lf 3244399) (lf 40133315338245) (lf 40133315338245)) (lf 1368103) (lf 1441187619047604256) (lf 16040960235)) (node (node (lf 14027202705) (lf 123156577386536) (lf 14027202705) (lf 14027202705)) (lf 59926672416805) (lf 5167947789) (lf 1711436586065690716)) (node (node (lf 102815008792731) (lf 125359358771296) (lf 102815008792731) (lf 102815008792731)) (lf 3959873587) (lf 6376104027) (lf 3490065)) (node (lf 106113677910173) (lf 106115557187757) (lf 59930430971941) (lf 3375425))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 127005875298467) (lf 55530236715013) (lf 130307900350637)) (node (node (lf 10182836931262867980292) (lf 136350985551916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8707709976289488486564) (lf 53331750395921) (lf 140754603065566)) (node (node (lf 103914386186389) (lf 2064508) (lf 103914386186389) (lf 103914386186389)) (lf 34638307680279) (lf 139103322218701) (lf 3244315)) (node (lf 8265006124671490523280) (lf 139100905971885) (lf 61029942616103) (lf 3457353))) (node (node (node (lf 95117487743109) (lf 94568200896536) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331929608) (lf 1884359) (lf 1648386740300103726)) (node (node (lf 3691192343) (lf 109963377180726) (lf 3691192343) (lf 3691192343)) (lf 11879702695) (lf 14832672917) (lf 1157564758855778496)) (node (lf 6375596055) (lf 16711688375) (lf 140202833862815) (lf 3375401)) (node (lf 29140078338083) (lf 34638576148527) (lf 66527500755045) (lf 3473751)))) (node (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 105015911309471) (lf 136904835670185)) (node (node (lf 3288473609) (lf 125354795368476) (lf 3288473609) (lf 3288473609)) (lf 129204227498147) (lf 745549) (lf 8389615707)) (node (node (lf 14563942553) (lf 126456722931776) (lf 14563942553) (lf 14563942553)) (lf 97318524526761) (lf 66526426767385) (lf 3227913)) (node (lf 53328528777241) (lf 34638576050203) (lf 9445746397716005191840) (lf 3522869))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 56628003282983) (lf 12953575601) (lf 1941613)) (node (node (lf 1812127763) (lf 136350717116456) (lf 1812127763) (lf 1812127763)) (lf 11068532857727317475340) (lf 14027432133) (lf 140754468831452)) (node (node (lf 51129505521691) (lf 138553498501216) (lf 51129505521691) (lf 51129505521691)) (lf 3959840787) (lf 68725987057755) (lf 3227925)) (node (lf 88521223381137) (lf 103916399665309) (lf 13134550210374361710628) (lf 3506497))) (node (node (node (lf 900803498022609028) (lf 3441021) (lf 900803498022609028) (lf 900803498022609028)) (lf 1035927981531660455) (lf 13758963909) (lf 130307497500845)) (node (node (lf 10268876933) (lf 102266661453876) (lf 10268876933) (lf 10268876933)) (lf 8707709976289488437388) (lf 1513262256791060496) (lf 140203706269886)) (node (lf 8117414157133615939732) (lf 1396149973036711958) (lf 14832738461) (lf 3391773)) (node (lf 3422855203) (lf 9298023808194401632412) (lf 13208364209916567371814) (lf 3195211))) (node (node (node (lf 112710479093893) (lf 105563317338136) (lf 112710479093893) (lf 112710479093893)) (lf 11342766217) (lf 44535120437257) (lf 131407344877742)) (node (node (lf 10604445847) (lf 1490998) (lf 10604445847) (lf 10604445847)) (lf 12819226795) (lf 6375923735) (lf 3195139)) (node (lf 12819112095) (lf 12953493673) (lf 53332690051153) (lf 3522857)) (node (lf 24741763391493) (lf 69823216705567) (lf 66527500754985) (lf 3277149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x257e4a285f71299 0x16224b0c50f11f1 0x140a4b1c5410ace 0x224b2c0fb0ada) (w 0x1a1c1ae4225844a 0x25a612085df12cf 0x23aa4b5c1e90011 0x25be45e896d870e)) (q (w 0x2524b8c2150449 0xb6a4b9c1c70372 0x1e3a1d4c3c30752 0x23418d872910aa) (w 0x25de42e879692eb 0x1e841af49799092 0x25f642e884892f7 0x2606347897f90b6))) (q (q (w 0x1c3c38649838d66 0x1a84359470d800a 0x261e3898798930b 0x1afa4c4c3cd0d81) (w 0x21143f0498b8aa6 0x263600284a30e06 0x129a4c7c0c506a5 0x1c643e049918aba)) (q (w 0x265619783489327 0x20724cbc331068d 0x266e3cd8999907e 0x14381c7050e05) (w 0x1bfc42b872a933b 0x1eea4cfc005011a 0x268e42589a1909a 0x21a43d049a5886a)))) (q (q (q (w 0xd744d4c7b7134f 0x26ae18982410862 0x211a410c8691041 0x86400449ad934e) (w 0x217442d49af8456 0x1ad44d9c7b91363 0x26de42e87b8936b 0xab24dcc9b30869)) (q (w 0xab616f82db03d2 0x217a4ddc3310691 0x6ac21a49bd930e 0x27061028346937f) (w 0x210e38888430d11 0x1a4c4e1c71910a5 0x211c34749c58f3e 0x27263d0871b138f))) (q (q (w 0x272e0de81cf0129 0xd1a4e6c20b068d 0x15242c449cf83fa 0x274e424868e93a3) (w 0x1cca4eac7970e22 0x1ae2387c08d0e1e 0x7b400447338a7a 0x177c343836093af)) (q (w 0x276e1df835293b3 0x1c724eec0e706a5 0x234025872910aa 0x1c6c42086888097) (w 0x278610b800893bf 0x1d2a4f1c63f0d65 0x44c4f2c79710ba 0x1e7e38c879e93cf))))) (q (q (q (q (w 0x27a610e82310011 0x177a4f5c8690f6d 0x196c25349ed8482 0x27c642687f493df) (w 0x21343d249f390da 0x1b1a4fac86d0f4b 0x27e632e89f78ac2 0x16224fdc65513dd)) (q (w 0x1fc428149fd8ad6 0x28062b589ff8e36 0x212a501c821108d 0xac0044a05909a) (w 0x208c426886c940f 0x282643488669047 0x1eaa505c4690b9d 0x27ac43347ab8e32))) (q (q (w 0x173a506c6cf13d7 0x1ee421d4a0f89ea 0x216c42e88089423 0x20444074a138b12) (w 0x10ea50ac7bf101f 0x15843614a179366 0x286e27785cc9433 0x1e8438d87b70865)) (q (w 0x1cac42b87de943b 0x1d2250fc08d0946 0x444510c7a110d2 0x28961fd86d09447) (w 0x1dda513c1870271 0x27a41a94a29934e 0x201e50488069457 0x10da4d5c3e51355)))) (q (q (q (w 0x183434c4a2d93d6 0x1d1c41c8772945f 0xc00080fd048a 0x14e431784a28ee7) (w 0x1e240a782c10972 0xd143cc87130ec2 0x4d414784a29463 0x1f7c3aa80890002)) (q (w 0x128409682969467 0xe241c288be946b 0xe041c288b2946f 0x23ac51dc8871473) (w 0x28fe07084f8947b 0x29060a784b90581 0x2902521c75f0f0e 0x1e6438987610f12))) (q (q (w 0x1ee42188a3d068a 0x3c0068a430e22 0x27401a80330022 0x1b8c48d4a41813e) (w 0x206e426881a9487 0x291601980351479 0x2482523c1cd1275 0x292e45e8a498716)) (q (w 0x248a526c4610b91 0x193a527c3910716 0x126c29088830a92 0x21d4230861d08ee) (w 0x174c5258881110a 0x193c2d386888c9f 0x28d431781350742 0x1e0c0a782c1048e)))))) (q (q (q (q (q (w 0x1e24416876f0eb2 0x1c1c38588410ec2 0x1c6c38986fd0e02 0x1f743ef87e30fca) (w 0xd1451887950f32 0x340188003148a 0x27401b8011001e 0xd640008a41013e)) (q (w 0xcc01a877306b6 0x23b21d0c0890116 0x22b2327c391070a 0xe144754689946e) (w 0x1742416c8bd0e17 0x21e4230861d044e 0x20b4440888510ea 0x17dc347482d8c7e))) (q (q (w 0x221c32786889083 0x1dbc123882d1082 0xd1429c8a330e02 0x1e5c425814f0582) (w 0x1c44389875f0f0e 0xe8421887b90f76 0x44007800d0006 0x290404f809d006e)) (q (w 0xd43b9835b06b2 0xe86044808b0066 0xc3c08a351465 0xe2c470482d8116) (w 0x88c4624a31870a 0x1d7a519c38511ce 0x11842e6475f936e 0x239c51ac61d136f)))) (q (q (q (w 0x238a519ca33070a 0x1732519ca33070a 0x2214230861d0446 0x28ce519888110ee) (w 0x22e4456822d13ad 0xdc0058a331156 0xa240198035046e 0xe2c48e49d78742)) (q (w 0x290642b87809467 0x28ca522c38b1231 0x84c0044a33946a 0x291451989e111a2) (w 0x29464bb87b89467 0x28ca529c431068a 0x294c1d080370016 0x1dcc1ad835913ae))) (q (q (w 0x2240458033006a 0x3c008809d013e 0x88c30e828694ab 0x21dc442887f064a) (w 0xdc0188a551102 0x275c52983a1046e 0xd43b9835b06b2 0x27c044808b0066)) (q (w 0x275e0078011013a 0x7b252ac65d0d81 0x22ac45c80090436 0xd411b800b13ae) (w 0x1dba4ebc3a10512 0x16a412382931482 0x248252bc0030b4e 0x293a52cc8d5064a))))) (q (q (q (q (w 0x1c043b782470bee 0x170431782930f02 0x1e6c38a881d0b7e 0x4c0018a310696) (w 0xd452b8011001e 0x294c38547818116 0x44007878114a7 0xd641ad809f013a)) (q (w 0x275c04480330ee6 0x221c04580350742 0xd445e43a18066 0x1e221d0c3a10f03) (w 0xd1415c8799109a 0x1e1e42e878693af 0x28f421882b90f72 0xdfc43c49d793ae))) (q (q (w 0x1d5251eca3110fe 0x275c519475590ae 0x27c1ad83590742 0x22404587730016) (w 0xcc01b8035013a 0x28ce006800f0022 0x84c52bca59050d 0x296e1c588cb0012)) (q (w 0x185c2df85a7123d 0x29141c58a5b0bea 0xd2c3cd8715103a 0xe844eb8a3d1466) (w 0x2c04f835b06b2 0x8dc044808b0ee6 0xcc01b8035013a 0x34009800f0022)))) (q (q (q (w 0x143c34843a18062 0xcc1d0888693af 0x1f044e1868e8743 0x1c4442488408f83) (w 0xd6452948419032 0xcc01a877306b6 0x27404f80890116 0xe84443800f0022)) (q (w 0x86c00443a18066 0x202a4e1c4610b9a 0x212c4eb4a338e26 0x10e451ec7bb0e26) (w 0x1e023b9c77306b6 0xe7c1ae43a18742 0x10441d6439f866e 0x3f41cf81348f03))) (q (q (w 0x1c0438387430eb2 0x18bc251882d0fc6 0xb0415c85390972 0x1e843b08789029e) (w 0x1e543cc871b0e26 0x3c0068001069a 0x27401980890022 0x20621cfc3a1013e)) (q (w 0xe7c47543a190ba 0xc8c04a439f870a 0x1c064be88188647 0x1e2a1cfc39f11a9) (w 0x2066430878b907e 0x1e6a3b2c7190ec9 0x5fc04a482d8e2a 0x103c04a497d85f2))))))) (q (q (q (q (q (q (w 0x294e0f58008881f 0x296e2d385f70b7d 0xd2a52ec32f0695 0xa1a52fc32f13aa) (w 0x2986109831f0496 0x247c52d89b71239 0x241098a57049e 0x1e6c38a881d055e)) (q (w 0xde447a8a3114ba 0xe2c01b8919149e 0x4c0078011073e 0x24721cfc00b0062) (w 0x185c30e891f14b6 0x1e6c38a881d073e 0xde451888f514ba 0x4c1c58919149e))) (q (q (w 0xe7e01b8011001e 0x1aca52bc83f10c1 0x163240cc2c11032 0xe7c4434a639012) (w 0x79c004439f8066 0x17a62f486de94cb 0x10ea533c6a10d69 0x210452d4a698f82)) (q (w 0x296e51e843a9083 0x19243594a6b91ca 0x1c445084a6d8d36 0x29be4d1843a9423) (w 0xb261d982c90759 0x213a538c8490d19 0x20743478a738e2a 0x1d7e3af843a94eb)))) (q (q (q (w 0xd34508ca110f2d 0x1c2c1cf809f14ef 0xe7e0078011013a 0x29e64ab865d0d7d) (w 0x274008800f14ed 0x131435f4a7b813e 0xe7c4434a7d898e 0x19742e5439f8066)) (q (w 0x2a0610c835294ff 0xe7c45e4a8387ae 0xbfc04a439f806a 0x3c53b864e950b) (w 0x193e04f809d0022 0xb5a543c3c70759 0x1b8434c4a89853a 0x193c53d88789517))) (q (q (w 0xe34444464f8066 0xcc3278a4f10fe 0x2a3628586908c9f 0x2392547c84913ad) (w 0x1c4c42581c313ae 0x374091843b0f76 0x224c07680310a52 0x29ec01b88e3073e)) (q (w 0x2a4604e809f0c9e 0x1d1409887050ead 0x29741a580fd0662 0x224008800f0002) (w 0x246a098c39f0066 0x1a4409181c30a1e 0x14a41c5889901ba 0x1c444248a450e0b))))) (q (q (q (q (w 0xdc01881310f2e 0x2a44518839f01da 0xcc44341318c9e 0xf4c36141318262) (w 0xe14098464f8ac2 0x8dc14481ec9523 0x1eb4549c35d0746 0xf9419b871b0f42)) (q (w 0x222c43e87b70d42 0xd4c1ec83bf0876 0x27c07389710012 0xdb443d837f10fe) (w 0x274098839f10e6 0x4c60198a910016 0x13e2548c3d90d85 0x156c3614a9588c2))) (q (q (w 0xb043178296952f 0x3740914a998572 0x3b40188a9b8a52 0x22cc0e08037116a) (w 0x21d41cf888f14f6 0x29ee01a80330262 0x22cc54ec1c11535 0x13e422f8086953f)) (q (w 0x192435c4aa182c6 0x2a8429e85611182 0x22e4547871110b6 0xd4c10c821d1156) (w 0x21d406d80090a52 0x2a860058125111e 0x1c6c3d0877306b9 0x22c43db83e5066e)))) (q (q (q (w 0x22dc55083bf0876 0x2a6c1b781c3115e 0x27404b808b0112 0xe7c4478a37013e) (w 0xcc43a8a7b115a 0x3b40988037116a 0x22b451c8031006a 0xcc098887514f6)) (q (w 0x1d7c0a34089806a 0xe7e4c387608263 0xeaa1a2c147068a 0x29dc476475f8846) (w 0x274008800f0722 0xf1c3614773813e 0x293a53dc5610f43 0xd323b9c3850ee6))) (q (q (w 0x293e0a3839f873e 0xeb41d8817f1509 0x4c453b8892950b 0x2a160bd8a849543) (w 0x103a551c56b0da1 0xcbc1a2440f881a 0xde41c58a3111ea 0x27404f80891542)) (q (w 0xd16006800f0022 0x1e5c38888490e09 0x1c461c588988e0b 0x1c42382c70514b9) (w 0x3c0068aa1068a 0x22404f809d0022 0x1c464bc8690868b 0x3b41a281c31535)))))) (q (q (q (q (q (w 0x27c53b8a6b0062 0x1dcc0078011013a 0x28c61fd89268f2f 0xde41c5870511e9) (w 0x3b4008800f0062 0x252382c773027a 0x23823b9c423084a 0xd143cb8705153a)) (q (w 0x29121a2c0ed0062 0x3c1a288e314ee 0x27c04e80370022 0x1c165378690868b) (w 0x129a1a2c3850689 0x291632c87978cc2 0x2a762b08a6b8d8e 0xeaa38bc7170ec5))) (q (q (w 0x25c41a94763883a 0x128a552c0e71543 0xd144434aa78fbe 0x92c0f643458066) (w 0x2aae37286c09553 0x1184556c63f0b91 0x29fe1118a7e955f 0x21d445f838f1165)) (q (w 0x29dc01a83450066 0x3c008809d013e 0xcc1a288750d12 0xa6c3b14689806a) (w 0x223c53b8a9e8ec7 0x107c1d64a4f949e 0x2ac604a8a9f826e 0xc45274ab38ec6)))) (q (q (q (w 0x274008800f001a 0x22d404480ed013e 0x22b40198875006e 0x1ad201bc345006a) (w 0x19bc3664a4f8d0a 0x70c28788b6956b 0x1a4255bc50b0246 0x1c4e3dd87131096)) (q (w 0x223c06d8ab70e09 0x1a2401b8a390262 0x3b4044834510ea 0xcc007800d0062) (w 0xce04f809d006a 0x251a01ac3fb06bd 0x1a5201bc8ed040a 0x266c1a340898c12))) (q (q (w 0x1a14098c5bf01b7 0x1a1436843458d06 0x212e35383a28d13 0x266e24280a10901) (w 0x74e0e9808f03ad 0x1a0418383010755 0x213442f41d78c6e 0x2ade34d86b29473)) (q (w 0x185e23b861708e5 0x128a55cc5a70b79 0x1b6237ec6fd0fba 0x269c42c47dd8832) (w 0x219c43487949577 0x2af610b85ca90cf 0x1a4255fc9bd156d 0x11a42e64ac18a26))))) (q (q (q (q (w 0x183c4db4ac38452 0x1bec42a873c958b 0x25239ec00501aa 0x25fc3594ac78166) (w 0x1cbc41c87b29593 0x102604684090f67 0x1fc2565c40b0759 0x148c27c47f190d2)) (q (w 0x25e41a34acd8aa6 0x6ac50b86b2959f 0x17ec120827295a3 0x2b5634186b295a7) (w 0x26cc2194ad78b7a 0x2b6635083e50d66 0x22aa56dc9790691 0x82c10288d30c2a))) (q (q (w 0x17d42dd85c30b4e 0x2b7e28c869295bb 0x1a52570c24106b9 0x184455e4ae38a3e) (w 0x2b9619889ce957b 0x2b9e1e282a105b9 0x2ba635b86830b79 0x1d42575c9a10e99)) (q (w 0x2bb642887519022 0x44a577c6950222 0x11428f8ae315da 0x2bc60c1813a95db) (w 0x1f8a579c08305bd 0x1ffc383c4a30e0e 0x2bd60ff82788fc7 0x1a5257bc4650b9d)))) (q (q (q (w 0x13340b24af995b6 0x2b6e56d869095f7 0x172a57ec5fd0d25 0x1bbc3624aff8c22) (w 0x11408b4b0187a2 0x2c1630c86989607 0x1de2583c19f1605 0x2c2e2e18b098742)) (q (w 0x1d3e3be883f0e9d 0x128a586c19d0869 0x26843ea47e18fc2 0x26864d0877a961f) (w 0x173a588ca6f0111 0x21343bd4b138992 0x2c564d082788ef7 0x2c5e34687011571))) (q (q (w 0x694537ca6f0d29 0x2c6e4d686929633 0x2343f588550e51 0xcdc4d54b1d89ba) (w 0x1c5638a877c9357 0xb72539ca730ef9 0x184c34c4b1f8106 0x1c6c07b897a9643)) (q (w 0x25ee0c3813a8e37 0x2c42591cacf0d25 0x279408b4b258626 0x1f4e4bb87d2964f) (w 0x1d4a395c72b0119 0x21343a647198e32 0x1d4e28d8b068e9b 0x163a40eca571039)))))))) (q (q (q (q (q (q (q (w 0xc8404a4a57833e 0x11bc2f04b078652 0x2cae07b835e9653 0x29723bec82d0ef9) (w 0x3bc4cf482d840a 0xcbc1a34b2d81e6 0x10c44d48b2a965f 0x2632598c3e5066e)) (q (w 0x16f2599c5ad0b5e 0x1a1c35b8b35903a 0x31408b4b378d0a 0x2cee1898a6e9673) (w 0x1a4259ec9a50d21 0x216e42d885d1092 0x2d063248b3f8d66 0x13e25a1c4d9090d))) (q (q (w 0x1a4a5a2c5550a42 0xf945954b4790a2 0xcbc1b04b49866e 0x45c4f283489697) (w 0x2b4c58485bc969b 0xeca5a7c5a70bf6 0x8dc1b44b518552 0x2d561de835296a7)) (q (w 0x2cac5abc9a90869 0x1f9e3f384a296b3 0x1a845adc5490d69 0x2d7e29a84f896bb) (w 0x4525b0c9930869 0x28cc3fa4b639442 0x1fc43e847f58b12 0x28ce23784810a02)))) (q (q (q (w 0x44a38fc8450e3d 0x21143e34b6581ee 0x215437d80048f8f 0x1e40df816496cf) (w 0x2dae34d86d096d3 0x2b6a2b3c5670a01 0xa740f64b6d949e 0x84c14e82d496df)) (q (w 0x2dce31d82a896e3 0x1ad25bac85b149d 0x1ad23ccc7991472 0x2dde34d8a3990b6) (w 0x2db6348897f16d9 0x1c465ba8711139d 0x211a5bac6491289 0x10a404a4b798fe2))) (q (q (w 0xcac1914b7b884e 0x22d42ff892c8647 0x18242fe88ba96fb 0xcbc4e74b7d96fa) (w 0x82c0fe88b896ff 0x105420980949703 0x105607685028827 0x1e62500ca0110b1)) (q (w 0x1df413947998d36 0x2e164d686909707 0x2c8a5c3c6a11221 0x2e261978605040a) (w 0x2e2e1db841108a1 0x2e36485856b122d 0x23425c7c32f15c1 0x13fc2f04b91840a))))) (q (q (q (q (w 0x2e561ad85049727 0x232397c8390e5d 0x101e20387b38f66 0x1ad2018c0310245) (w 0x25fc35a48398d36 0x2e6633c86d8972f 0x1d9e39488550ecd 0x2325cdc08d035e)) (q (w 0x15c450f47678ece 0x4e41d64b9d8ae6 0x2e863018692973f 0x25125d1c6370db1) (w 0x8144424ba5840a 0xa841d54ba790ea 0xd325d5c3c31753 0x28244234bad937a))) (q (q (w 0x1f7c42b8834975f 0x1d5a3efc4a30cea 0x1c0e09980050e06 0xeaa3abc29f03d9) (w 0x4cc1d34bb1853a 0x17a62f483689767 0x84437d88550ed9 0x216c3584211800a)) (q (w 0x1a1c2de46fb8d36 0x25f6059897c8edb 0x1ec23d6c8690f59 0x214c1d287b18f86) (w 0x2ede14f82d6976b 0x9d25dcc6051289 0x1bfc0024bbb8482 0x94612883088dff)))) (q (q (q (w 0x2672184c7b30809 0x101619a83330406 0x140a397c72f0119 0x169c2ef47b381ee) (w 0x2e2e3758b8a977b 0x1b7a5b9c30116e5 0xcdc01a4bbf8842 0x2ae62fb8ab8806b)) (q (w 0x1a32573c65915cd 0x18dc3404bc18a1e 0x1c2400246d58daa 0x1c26396808c800b) (w 0x232394c7290119 0x1cdc054408d8e62 0x2a639a80a88e5b 0x30a398c73b0185))) (q (q (w 0x1dac0f240c38e72 0x128e3f284a283cb 0x16c225ec7e90979 0x21a406145b1902a) (w 0x79643481e48187 0x209239ac83f0fad 0x20fc0544737907e 0x12f641f84bc8153)) (q (w 0x1fe239cc8110fb1 0x2044396473b9022 0x1cc640887308e5b 0x1f523b5c85d0f5d) (w 0x1f0c3c647af909a 0x1dfe3e1877e8f1b 0x1c8a394c8550e51 0x215c3fe472390ae)))))) (q (q (q (q (q (w 0x1bfe42b86fe8f87 0x16c23eac857154d 0x21143e645b190ae 0x1cfe422873e8f9b) (w 0x1dc23a2c8450e89 0x21144154771908a 0x1640180048faf 0x128a046c8030119)) (q (w 0x1ed439344a39006 0x1d063da87408e4f 0x1e123adc7b50eb5 0xc1c36a47858f6a) (w 0x1ed63048aec8dab 0xd723ecc3c31565 0xcbc1af47e5865e 0x152c34e87e08fd3))) (q (q (w 0x1fe635c86b30a86 0x1ff604a8137075d 0x16ac4ef4803881e 0x20462b487e70e1a) (w 0xedc19083291005 0x200e21083aa8643 0x205619983351339 0xb3616682cb005d)) (q (w 0x2202412c4210765 0x1e8a415c5130a2e 0x1fa41a4883f92ee 0x145c4414845865e) (w 0x147443d484d8a1e 0x139405c485591f2 0x84c12681ec90af 0xc7c04a485d853a)))) (q (q (q (w 0x19e431e4869864e 0x3b413f81229107 0xa1a13fc23706c2 0x1e416a411d823a) (w 0x60c0804aa78786 0x15240d2814a9567 0x2f0e33c85ea95db 0xcdc5e2c23d06b9)) (q (w 0x2f261008278978f 0x2f2e11c81f104e9 0x2f36490838311d5 0x2f3e3d4873b0a09) (w 0x267a5e8c2391659 0x1bb448d4bd38516 0xfdc5e34bd58dde 0x2f5e2b286da978f))) (q (q (w 0x10ca5e8c23d17a1 0x1e0c1494bd98626 0x2f7631a8bdb800a 0x2f7e046883b0ce9) (w 0x2f863dc8977139d 0x1b3a5f1c0e30011 0x1a41604be593ea 0xe413a4069862a)) (q (w 0xa342d781e497cf 0xfc0d4811697d3 0x15a42b78a1e97d7 0x2fbe30985ec97db) (w 0x2fc638487cd08e1 0x14025f9c2fb0cfd 0x5925fac6cd13e6 0xc143404bf787a6))))) (q (q (q (q (w 0x172a5fcc5eb0be2 0x1a9c5514bfb8c1a 0x2ffe3f8874897fb 0x67444e4c018a06) (w 0x18dc33f4c038356 0x301e10085bc980b 0x302635383eb1545 0x1faa605c655094d)) (q (w 0x16f2606c4dd0dfa 0x10ea607c5a70bf6 0xfd43844c1184c6 0x7f453b4c1387e6) (w 0x305e39b879a982b 0x3066236866d0bd5 0x26ea60dca510869 0x3c44ce4a119422))) (q (q (w 0x1df63be8278983b 0x306a5c8c1fd1721 0xda260dc9bb07d6 0x1c8260fc23701da) (w 0x1bc1478c218dfa 0x2c32611c2c10576 0x29441a34c2587d6 0x30a632a86c6984f)) (q (w 0x24c2615c0270465 0xffc3684c2d808a 0x30be2968b0487ff 0x17b2618c65d0d8d) (w 0x15bc1ff4c338cda 0x1d9c0d943ff8d4e 0x5ac0b686d08367 0x30d6372895882db)))) (q (q (q (w 0xf9c2194c379242 0xfa421a4c398622 0x1bc449d4c3b832a 0x30fe32e8944987b) (w 0x2564620c6e31275 0x290e52189269887 0x1bc637286f11281 0x2f62622c04504e9)) (q (w 0x4413b4c4787d6 0x69421a4c4984e6 0xfc0d381169897 0x2d4e1f18b52989b) (w 0x1caa627c1f50b79 0x1b62628c4030802 0x19642534c5387c6 0xfc0cd811698ab))) (q (q (w 0x167c2b286d098af 0xcfc4ce4c599412 0x31761fc835e98b7 0x317e13c81db04ed) (w 0xba630c1950869 0x81c13c4c6380fa 0x69c3844c658072 0xd745e8835e98cf)) (q (w 0x7c411c827298d3 0x2bd601c8af498d7 0x10ca636c7f10a09 0x16ac6274c6f9346) (w 0x31c610e8008989f 0x1532639c16f0749 0xf54467454d8fc6 0xf5446a4c75913a))))))) (q (q (q (q (q (q (w 0x10ea63cc8a318ef 0x20c263dc319034e 0xc72251c6510946 0xcdc57047938f26) (w 0x316e62d83a29063 0x1bfa63ec6790dbd 0xbcc50f4c7f83e6 0x320e12b85ec9903)) (q (w 0x10ca642ca410e55 0x2672643c31107e6 0x3172644c7e10b56 0x16ea62ec33701e6) (w 0x92413a4c8b8b52 0x323e17387de991b 0x9ca0b3c1670749 0x210a648c2f105ce))) (q (q (w 0x10d2649c33d0b56 0x16220b3c3e902ce 0x1b4264ac16902ee 0x16a46034baf975e) (w 0x32661898ad0992f 0xfde1fc83f70e11 0xcdc5fe89f51655 0x18c44ef4bfd87f6)) (q (w 0x327639d87a89937 0x18bc099875b0fcd 0x2fc3adc3a3074a 0xc1412d4c9f874a) (w 0x328e3248c069943 0x28242808c190d99 0x26f41a34c198fe2 0x329e2b586cc994b)))) (q (q (q (w 0x32a64cc88610d65 0x9da655cca30c92 0x19ec36c4cad8482 0x32c61e58896995f) (w 0x2d5250bca170d71 0x1cec2804cb381c2 0x9042f08827904e 0x2b8464e8500996b)) (q (w 0x32763008cb50d0e 0x1ea63d4873b0a05 0x32d607b851706c6 0x1bfa65bc201169d) (w 0x267a19cc3390676 0x7b265cc0f501e2 0x190c64b4cbb854e 0x32f634286ce992f))) (q (q (w 0x45a65fc0cf0691 0x1e9a660c039019a 0x90457085e30e6e 0x33164ea83489987) (w 0x167a663c1db0bbd 0xd7a664c565031a 0xaa2665c32f07e2 0x1b62666c2fd03d6)) (q (w 0x1aca667c303060a 0x66421a4cd19366 0x240a66ac3ef19a7 0x2c6266bc8f30d42) (w 0x154c3614cd98a1e 0x337628c8b1899b7 0x2258acb150875 0x203266fc21b045e))))) (q (q (q (q (w 0x1d3c08a480d8e6a 0x1d3e303804504f2 0x33862a986ed0d85 0x44264ec46f1939) (w 0x2ffc2824ce3833e 0x339610e89b697ff 0x2642673c5270d31 0x33a636086c30cb2)) (q (w 0x1e52675c0df0011 0x20fc1a34ced93be 0x814120832f06ba 0x14542378c6c99df) (w 0xc4c65b4cf181ee 0x33ce2918698996f 0x1782413c8270bb9 0x1cdc2df848504ca))) (q (q (w 0x1fcc3fb83a10e6a 0x1cd60d5843a84cb 0x15e267ac5271641 0xcbc4e04cf78302) (w 0x33ee528834899f3 0x162a67ec9a90fd1 0x1fc42804cff834a 0x17e42d382649a03)) (q (w 0x340e236850684cb 0x14444df89ff0f6d 0x303e1028c0e9a0b 0x1772683c0cf0ea5) (w 0x14442814d099042 0x1a943664d0b81ee 0x343e3528a1e9a1b 0x2052688c1ad0875)))) (q (q (q (w 0xf6c3634d1388ae 0x343e3518d0e9a2b 0x345e394872100dd 0x26fa50aca150b19) (w 0x288c3f44cfb99f6 0x34660f783529447 0x26e268dc25706d1 0x141a68ecab707e2)) (q (w 0x15b42044d1f93e6 0x347c5b54d218ad6 0x348e05d80fc9a3f 0xd1a411c8230bc5) (w 0x34963dc868512ee 0x2742693c8151825 0x2bac08a4d29833e 0x28245b54aeb886a))) (q (q (w 0x284e50986b49a57 0x10161a684050691 0x34b61f983f5143d 0x13e40f780c50699) (w 0x32a2697c461158a 0xd1610285c3068a 0x1ac2698c6410fc1 0x32aa699c5bb0d06)) (q (w 0x1db41a34d358b4e 0x205406483488edb 0x34de39587090dfe 0x205269cc0ff06d1) (w 0xd341a38d3b81a2 0xd3269fc9771a7b 0x33c0ce8b27964e 0x1fce4d887f29a83)))))) (q (q (q (q (q (w 0x287a6a1c3191a21 0x33541f68d45835a 0x2daa6a3c4330876 0x352e35a8d498b02) (w 0x1e8c3d289b110da 0x217c6a54d4d8d36 0xd1c3ca89871412 0xcbc6a6835d04c6)) (q (w 0x98c1a34d4b8d36 0x14fc3f04d4d86ba 0x353e35a86b30972 0x14fc6a8c69f0d69) (w 0x355629e84f89aa7 0x1a7c2b387f30d69 0x355e29f86b88fe7 0x13e26acc205169d))) (q (q (w 0x2f943f24d5b81ba 0x17c42f582370cda 0x1eac6a6843297cb 0x353619789930f3e) (w 0x12e433785370945 0x1b3c5b58cf9139e 0x21c44bb86b30d6a 0x1f946a687a310ca)) (q (w 0x9041f8869b065e 0x357e34286b29abb 0x27726b0c33906c1 0x1b9c34c4d6387aa) (w 0x359e07b81149acb 0x2a8c08a871910e1 0x1a1c2f04d698356 0x1fdc3d5873706c2)))) (q (q (q (w 0x145423785050ff6 0x8e44cf47f781ee 0x279c4164d6b847a 0x35b6237850693cf) (w 0x4526b7c57316d5 0x65e0cb856d1802 0x1532600c66f143d 0x1b3c29b84b90c56)) (q (w 0x21b455b86b516d6 0x1e8c3d280cf1362 0x1a6c07b8b2b108a 0x35ce1f88d71865e) (w 0x1e8c06889771a6d 0x3dc1978b2b108a 0x35de40e8ab69aeb 0x35e646486491219))) (q (q (w 0x1d3407b85110229 0x35ee0d5843b0f76 0x1a7c50f864d0635 0x1e3c35a86b90d3a) (w 0x19143594d7d8e52 0x1f9c18d8d7f8d3a 0x1e3c6be853f0a8a 0xfb41f7870f0e52)) (q (w 0x35f60fb8d368637 0x26c43db831b0869 0x178a6c0c7a3134e 0x1c043494a039406) (w 0x36163428b2a9b07 0x14026c3c5b513bd 0x17fc3474d8988de 0x28404e858c9b17))))) (q (q (q (q (w 0x7140db80948143 0x363e10285c29b1b 0x16fa6c8c1fb1339 0xd226c9c3470d0e) (w 0x2b3c3474d958196 0x365e3438605040a 0x366617382e30bbd 0x26726cdc8151b29)) (q (w 0x1dc43844d9d8196 0x29c0bc87089b3f 0x3686172858f0b12 0x1f726d1c5170d21) (w 0x1c042de47dd8cfa 0x369e52783469b4b 0x1a3c6d4c97f156d 0x2d9c3e2845a9b57))) (q (q (w 0x1a4a6d6c4b516cf 0x36c61398daf94e6 0x36ce2a085690b0d 0x214c6dac79f0699) (w 0x36e61e88ce89b6f 0x82c3248d5f068d 0x150c2a58d309b77 0xccc527899d0d66)) (q (w 0xd1c06580d30d0a 0x150c6a84d31869a 0x36f628e86909aa3 0x1524067851d16d9) (w 0x32262d48c889b7f 0x37062a085690b11 0x370e3438da50d25 0x19043594dc59646)))) (q (q (q (w 0x3241a54dc78d3a 0x2c8a6e4c205066a 0x13345894dcb865e 0x197632e8aaa9627) (w 0xc0e17f830303d9 0x2aae022851b022d 0x2eba563c17b158d 0x2fd25d7c69107e2)) (q (w 0x14342b588270d06 0xb4004482788de 0x18dc5fd85c917eb 0x17c45fc85eb04ae) (w 0x8a44f04dcd8c1a 0x2d6e34d8b5a9b9f 0x11d26e8c5491425 0x2aec35a45e78bce))) (q (q (w 0x45a55dc33715c2 0x13e26e9c0d10076 0x3fa6eac0dd0a52 0x6ac55541838306) (w 0x244c1f589229baf 0x267a489c3c1079a 0x10bc1d181dd05c2 0x1ba44ac4dd9835a)) (q (w 0x37762b786d09bb7 0x1f9a6efc53b0269 0x1bcc4904de18c8e 0x37966ed89209bc7) (w 0x379e49086ef12ad 0x26da6f4c6e112b1 0x130c2754deb844e 0xfcc33986ce9bdb))))))))) (q (q (q (q (q (q (q (q (w 0x37c631d83b29bdf 0x226f9c63f0b95 0x62c07f4df581d2 0x108436c4df78db6) (w 0x37ee34d86cc9bf3 0x26326fec56b0a01 0x353a6ffc45508ae 0x169c5944e019b8e)) (q (w 0x13642c64b298bf2 0x13640d6858e9c07 0x381e12785ec9c0b 0x1b02704c3c70d8d) (w 0x18442f84e0b8caa 0x383e07280089c1b 0x13a2708c2531c19 0x2ffc0884e13897e))) (q (q (w 0x1fda5ffc46f0a2a 0x83c2df47f78c02 0x26f435c4e1588ae 0x386631f86b89c2f) (w 0x2aea3fbc2410fed 0x1f9255dc6a107ca 0xc644cf4b5796ae 0x386e06980cb03e6)) (q (w 0xd241a380d318fd 0x3dc2888ce298ff 0x387e32c86c09c3b 0x1cf2710c3e51089) (w 0x3446d64e23801e 0x20b46e485bf0b7a 0xd843d189770742 0x23c411a832f03b2)))) (q (q (q (w 0x8d6461894b03de 0x169c19782050261 0x7ac12e41318bf6 0x215e03c88569c4b) (w 0x10ec1f381ad0e11 0x1f40044e278866 0x86c5db4e2982ca 0x30fe61f88d4976f)) (q (w 0x2a12378c6f11485 0x291446a4a43811e 0x2ede32b8bb6950b 0x32fa5f4c33d17d1) (w 0x18746f54cbf8662 0x34162b58d049bd7 0x199633284a50cd5 0x30ca335c6390765))) (q (q (w 0x1eac40f4c33846e 0x38b61e183ac9c57 0x288608a8a2106c5 0x2dba5e4c6071791) (w 0x1a245704e2f8426 0x38ce1f186da9c63 0x301a0d8c7670361 0x26723b3c5a71b06)) (q (w 0x10d26c1c20303e6 0x34ec7004a0d941a 0x25dc4d8834d068e 0x38d602281149a77) (w 0x1ad4323853f143d 0x38de34d8dc7156e 0x191c71cc5450d71 0x26fc69587b69c77))))) (q (q (q (q (w 0x252c1f888fa9a57 0x38fe11580089c7b 0x39060e2807502c9 0xb52721c6390755) (w 0xa941d54e458536 0xcc43cf89cc854b 0x392611883529c8f 0x20ea152c40d0549)) (q (w 0xfc08a4e4b811a 0x1b32727c1a91c9b 0xb7a728c6d105e6 0x8741a94e5380fa) (w 0x395e1988ada9cab 0x39664c3885f14d9 0xe9c1a382b30d65 0x21243d6879f1362))) (q (q (w 0x396e198884710a6 0x2ae272ec8151a9d 0x8b46b14e5f9332 0x398e29c854c9cc3) (w 0x2cfa732c9af118d 0x10341d74b3f8d42 0x399e20883aa881b 0x39a637f876f0491)) (q (w 0x27be61489ef0d8d 0x2052735c9e50699 0xc646098e6d81a6 0x10ec21a834d068e) (w 0x26c452783489cdf 0xfec1ae4e7192ee 0x2d0e0218b429ce7 0x39d636084cb0d85)))) (q (q (q (w 0x294467c4e778dc2 0x67453b4e798866 0x321c71b4e7b819e 0x2514303892e9cfb) (w 0x3a06190842a9cff 0x170c1978e2b15c1 0x23bc4a4890312a2 0x25142fd894c9c57)) (q (w 0xbe47404e83917a 0x250c6ae891c9d03 0x170a742c8e711f6 0x22f47158e851aee) (w 0x2a8c47c4d779d06 0x3a1632f84a69c57 0x347a743c2191ac5 0x21d42b5846f01ee))) (q (q (w 0x22d446088af1176 0x130c2734d1f916e 0x103c03c80b905b6 0x2a761e18a9c89cf) (w 0xf0c1c9844109cd 0x1c0318e87053a 0x3a262b58d2a89cf 0x24ec745c959110e)) (q (w 0x102c746c9571242 0xa741e184e71006 0x252273c3e3153a 0x29841d88e8f830a) (w 0x139c1098aa700be 0x17e14e80070786 0x2a9c1d883031d1d 0x139e14e83c30426)))))) (q (q (q (q (q (w 0xc0c18382d30c79 0xec40c287d90856 0x1e4253840f0ee6 0xc1e14e83c30106) (w 0x18dc215c4730be5 0x10ae0eb842a94c3 0x8f46ba4aa78ee6 0x3dc0228a21032e)) (q (w 0x221c475892f11fe 0x63404b88bd1276 0x54421084f90a16 0x130c05c83b10856) (w 0x129c2af84c7154e 0x171c0f3862314c2 0x139c03182db05aa 0x1c1e181d900be))) (q (q (w 0xc1c1f18e87053a 0x18e1978b2a80bf 0x239447c8e791235 0xe4a0cbc937116e) (w 0x56c0c28095064e 0x25f41838e870786 0xa7402f832105f2 0x171e32b8e8489cf)) (q (w 0x288614e83c30761 0x3dc28881ab1445 0x221c47588ff1242 0x221c6eb892e954f) (w 0x10cc3dd874d117a 0x2a9e553891a9aeb 0x3145538d75032d 0xc2c1f18e8709ce)))) (q (q (q (w 0x254193829d0642 0x17c510818505f2 0x1a6c55141978b8e 0x65c1b281ec89cf) (w 0x65e02f829d059e 0x28244ac84e712ad 0xf8c49d84330f6e 0x35d619788fe954f)) (q (w 0x1ee44bb8e8f868e 0x2a9c210843311d6 0xc2c1f18a9d1d0e 0x65c16e81ef00be) (w 0x24841e18307053a 0x17e14e805f0642 0x65e10d865f15ed 0x17e1e1805f1761))) (q (q (w 0x217419387731d01 0xc1c14e83c316e2 0x48c1b38ab290bb 0x25f417c8095015e) (w 0xe3c37a4aa7830a 0x14ac21586230d32 0xcbc59b88fa95ef 0x1ae4432879f068e)) (q (w 0x298474188eb12ae 0x2da429e855f094e 0x79c1be8af70ee6 0xb5431f85c703de) (w 0x61442e8aa705b6 0x14ac1d583b1060e 0xa741e1805f01ba 0xd3202fca9d1d0e))))) (q (q (q (q (w 0x134406284870fa6 0x1454022859d02ca 0xdf420e888712e6 0x3574237820511fe) (w 0x23ac4978945129a 0x378c45e895912ae 0x3a0c6b286990af6 0x1f4e2aa85230c46)) (q (w 0xb6c16a81e70855 0x2dc04a442b853a 0x10ac4be82f90b3a 0xeac1d881850af6) (w 0x10441c9442b853a 0x10844b9816501ba 0xb7242ec5550846 0x1f4a530c21b0b8e))) (q (q (w 0x155454e885d0856 0x29841d881851d0e 0x17c29183ab060e 0x25202fc3c3053a) (w 0x84c5b883270606 0xc1c0c2805f0857 0xa741e183ab0762 0x2dc413e81ec80bf)) (q (w 0xe4a13ec29d0426 0x1f4e1b28ab31536 0x217627a84f102c9 0xc8404a80af0fa5) (w 0xb5418181ed12fa 0x9f41d881851d0e 0x17c14e83ab060e 0x184c23b43038786)))) (q (q (q (w 0x21743e9c49d092e 0xbe404a80af016e 0x11da057c52712fa 0x23fa05bc48d0bda) (w 0x255c17cc94d1aba 0x35c443a448d92b2 0x123446088c3115e 0x167c6ea8de311d6)) (q (w 0x1f642bd857d0aaa 0xf8c29387731bda 0x23a441688fc891b 0x303c4a249439286) (w 0x594062894311d6 0xe844d886b10a7a 0x2a8c438886b0f3e 0x8d24a1c93b0d36))) (q (q (w 0x254c12085a701ee 0x8d6482894b111a 0x22f411a894312ad 0x303c6a6881e846b) (w 0x23ac490894511fe 0x10444a1c8bd129a 0x11e45598a9b046a 0xdf47464a9b87c6)) (q (w 0x215c54d88030816 0x126c2f985f5091a 0x130c2538637016e 0xf8c7438a9d0fa6) (w 0x79c13e800714c2 0x2bc16d863f0606 0xc1c42e83b1030a 0x17c293829d0756))))))) (q (q (q (q (q (q (w 0xbe449040b78786 0xdf44ab895911d6 0x123217cc3e31d1a 0x15542ce448d8162) (w 0x103c02c82348fa7 0xf8c23c82f90816 0x15ec3e98e830c7e 0xb6c42e80b7091a)) (q (w 0x298413e8303015e 0xeac1d88185060e 0x3a1c54e829d0786 0x22f402f8527000e) (w 0xf0c1d5830704fa 0x10844a140b7853a 0xf8c74380b70822 0xb6c31f827d14c2))) (q (q (w 0xc1c1d88185015e 0xa741e1805f0756 0x33d436a85ec816f 0x6fc1c942358c26) (w 0xe4a17cc7730842 0x1bd40e18973083a 0x8d405b844505f2 0xec40c280af05b6)) (q (w 0xc1c13e830303ce 0x2a7414e83c30756 0x254a222c05f1d0e 0x252c47888c30262) (w 0x2482246cd77120a 0x12341be89571d16 0x123c2bd859b1276 0x111434c844105f2)))) (q (q (q (w 0x5540a884f908a6 0xb6c31f8235016e 0xc0c0f781e7015e 0xc1c0c28a6104fa) (w 0x149c1d583b107c6 0xa741e18a9d00be 0x16f44a5405f9d0e 0x26c435886830d36)) (q (w 0x2be34788490742 0x2de34787011571 0x3a0c4aa8945129a 0x8d62af84ce82ab) (w 0x24844a68c6f1b15 0xc2c1908955117a 0x17c0aa863f05b6 0xf0c14e8a6107c6))) (q (q (w 0x2e944754155860e 0x29840aa827d917a 0x3a1c18383c3053a 0xf0c51081850856) (w 0x7bc2de4155860e 0xbe616d82d50c7e 0x5561e181551761 0xc0e347832f159d)) (q (w 0x2ec2215c24f1c5d 0x2ec2183c3c3060e 0xd7447f44418786 0x269c1d085bd0d0e) (w 0x81413987770ef2 0x353442944458c0a 0x251236ac68f091b 0x39e44914445888a))))) (q (q (q (q (w 0x23ac22289471202 0xb7418583210c7e 0x8dc0f3825705aa 0x3a1c1e1829d14c2) (w 0x10ac18388bd00be 0x111622083e302aa 0x255a380c55f02c9 0x3741cd4857953a)) (q (w 0x1a6c4da843290bb 0x129a4a1c92112b2 0x14f42af89431106 0x215c1f1885d02ca) (w 0xc2c19082cf12fa 0xc1c02f8e870786 0x11140f684410856 0x592167c29d02aa))) (q (q (w 0x2bc52f80c50a7a 0x102c2078905038a 0x1b5447f48579cce 0x256442b88031242) (w 0x1b564758bb907c6 0x14dc2d484b30fbd 0x1b3c64882f91b1e 0x28243bf83a116d6)) (q (w 0x2bc42388531092 0x1b54364869b0d1e 0xf8c2e988eb128a 0xb6c31f89551772) (w 0x110422281ed03de 0x22f474382cf00be 0xc1c53081550856 0x2a744ab83c3053a)))) (q (q (q (w 0x2be4f2811080bf 0x2b5a08cc1191a35 0x1e6c4c3899910be 0xb3e528899482ab) (w 0x255217cc1750221 0x29b2183c8bd1772 0x2a5a220c4331366 0x2b246c544458dda)) (q (w 0x81406d8c0e8dab 0x21766548c0e90af 0x3be19d80ef06c1 0x24160d28549142d) (w 0x16f205bc5f7016d 0x1e7c4cb494381b6 0x26d60ce8b3092fb 0x1caa4f2ce5f0f35))) (q (q (w 0x28863ea830f062e 0x139a530c1ab1679 0xfc41ae4a9787c6 0x145c3824a9b865e) (w 0xc5c50f4a9d833a 0x2bde05d83609593 0x260a598c5f51305 0x36743f04b378d42)) (q (w 0x217634d885c96e3 0xda25d2c20504e9 0x18fc6d54c6f84ba 0x32a611b85f29923) (w 0x140a6bbc3bb0d81 0xcdc7394d9d86b6 0x37b62a48b769bc7 0xd8a717c2211ca5)))))) (q (q (q (q (q (w 0x6b43874e538482 0x276e07389da9cbf 0x260a739c3130e69 0x8b45aa4e818c92) (w 0x3a3601e82789d17 0x3a4601e88150e11 0x344660983171a21 0x3a4e024871f0e11)) (q (w 0xd3274ac23f04ed 0xfc46954e9783fa 0x3a6e29b86b49d33 0x96a52ac3c514a9) (w 0x16ac0f24e9d83d6 0x3a8629e88389d3f 0x922751c3d91431 0x39b41a642499b3e))) (q (q (w 0x3a9609e81389cdb 0x1bfa57cc33115f1 0x152c35c4ea781f2 0x3aae0ed899e9d53) (w 0x1c325b0cb6110e1 0x10ca756c0c901a2 0x3dc6364eaf87ca 0x3ace1e286c69d63)) (q (w 0x1ea275ac6ef1aed 0xfac21a47a98ad6 0x3ae62af84a69d6f 0x12b42c64ebb914e) (w 0x15844514ebd8b12 0x22942b0895a9d7f 0x309e613843a9d83 0x3b0e48185611129)))) (q (q (q (w 0x592762cc3f12ad 0x2b402e4ec7838e 0x3b2e064870c9d93 0x13e23ccc799068d) (w 0x191c2a640218042 0x170422984f89d9b 0x264415088909d9f 0x2ea42534ed18ac2)) (q (w 0x3b5623384f89da7 0x4ec0ad4ed781ca 0x3b6e6d084349db3 0x129a6bec2091af9) (w 0x1d545d94edd88ca 0x3b7e2e385ca9767 0x3b865c08b911155 0x28560d58a150869))) (q (q (w 0x3b8e36b84290af1 0x24ea772c1d90011 0xb9469b4ee78dce 0x3bae0ba81149dd3) (w 0x3bb630789fb1499 0x30c2777c609125d 0x2b3c0444ef187b6 0x3bd623184f89de7)) (q (w 0x3b5a77bc155068d 0x129c0048ed78abe 0x2277cc05f1756 0x1b943274efb88c6) (w 0x157432d86be9dfb 0x3c0626e85869dff 0x3c0e30486051255 0x3c1677f8c0b1315))))) (q (q (q (q (w 0x1732783c679094d 0x10841b44f099dba 0x3c3625984809e17 0x3c3e4a28603125d) (w 0x17ca788c6550b9d 0x185c2f64f138cf2 0x158c36346178be6 0x3c565d484a70cc2)) (q (w 0x323a78bcb690fb1 0x2d4c1384f198c56 0x15e436f4b538866 0x3c7602c80949e37) (w 0x17c26ecc1991bb1 0x171c2e74f1f84ae 0x356e2b08d5a9e43 0x1b0273bce77094d))) (q (q (w 0x3646314f23878a 0x3c961f1843498c7 0x3c9e234822f0b9d 0x2b7a59acb350d65) (w 0x195c2e74f298c12 0x3cb60df81229e57 0x3cb2797c0d9009a 0x158468a4f3181b2)) (q (w 0x1ee03d81649a2b 0x37625cbcb970d29 0x266c0234dd9817a 0x31cc64f499b890a) (w 0x96420e836898e7 0x311a558cab1193f 0x3cce0fe899714a2 0x205260ac3131829)))) (q (q (q (w 0x1a1c77b4f35807a 0x7f43038cab0c92 0x3ce62a284a29e6f 0x374279dc6f71431) (w 0x27ac6044f3d8d36 0x35fc33a49eb9896 0x261c504885f1bf6 0x20f440a83470f2a)) (q (w 0xfd40d6870f0e12 0xc4c64384330876 0x29444cb4f3f83fa 0x3d0e1d08d929e83) (w 0x3d1672887df0d99 0x30227a3c52b12a9 0x235c4888313145a 0x244e48983d70782))) (q (q (w 0x349a516c6f70d81 0x2c944e78433035a 0x245a693c8c90626 0x3a427a4c8db15ca) (w 0x273c5a98199035a 0x236418981fd164a 0x1a2c79d4e918786 0x22c27a6cf471e97)) (q (w 0x28246044f4f9812 0x3d4e34a8f51908e 0x3a327aacc091191 0x7f44848d270c12) (w 0x142c7aa8ae50626 0x3d3c4614d279e92 0x264c3cf877f1a4e 0x1a4442388531412)))))))) (q (q (q (q (q (q (q (w 0x268c34a4f498a16 0x237c4628609188e 0x3d2447888ad11c6 0x142c7a683db078e) (w 0x18ac7a249a39e8e 0x329c29f85451e93 0x2ddc55b856b1e9b 0x23647abc69b1e9f)) (q (w 0x21244d888471412 0x37478b4f598d22 0x19c6428a989eb7 0x6340cc81ad02ca) (w 0x7f44e7843b0666 0x13b47ad8f590626 0xe742e98c8701ba 0x214c3c6879f1326))) (q (q (w 0x10227aec50b0d22 0x36c40cc81ad05de 0xc4c0fe8b250866 0x18242768f5b11b6) (w 0xe741aa8f5d126a 0x142c34888531326 0x3d5c4604db19e8e 0x28244d88db11186)) (q (w 0x142c34888471092 0x36c64d18f470ba6 0x212450489b11e9d 0x23bc348869b108e) (w 0x174c2858db111e2 0x24526d8c9a31e8e 0x352475b4f4f9812 0x3d246fd4d4987d6)))) (q (q (q (w 0x14fc2a28d49171a 0x3d3c34d8b77156e 0x214c4c988471412 0x142c34888491362) (w 0x1a427abc5d312b2 0x15ac20a4f519ea2 0x211c3f889331d22 0x264c643877f0f3e)) (q (w 0x287a748c69110a6 0x35fc7aec53f0a8a 0x6640d68e9116ee 0x321c7ac83130876) (w 0x214c4c983c30ba6 0x3a4634888491362 0x15ac29f85451e89 0x22ac34d8b771afe))) (q (q (w 0xf0c2e98e911182 0x21244d888471412 0x1f82748c50b0d22 0x9e429f85451e6a) (w 0x35fc18981fd139e 0x257446d86090e22 0x26c474888c3126a 0x214c424879f0efe)) (q (w 0x1c461e1850b0d22 0x6640d68e51143d 0x15142c08a090c8a 0x211c4c18b250a7e) (w 0x1824348869b16ee 0x22b447188ef118a 0x36c41e1871111e2 0x3d1c28589a31eae))))) (q (q (q (q (w 0x268e37b86c28e23 0x13b44d14b258a7a 0x3a467a3868b1b63 0x386a79acc09112d) (w 0x1cf270dccdd07d2 0x69444d86091d1a 0x10ec1a68333066a 0x235418981fd139e)) (q (w 0x39b673683469eaf 0x1e7c4c98f571179 0xf1434888530efe 0x24427abc50b0206) (w 0x282479a81a51d6e 0x1a444298993108e 0x30e470d4f358a16 0x18244cb8af91896))) (q (q (w 0x230c49a88a9122e 0x264c3cf8f571e6a 0x3d1c285869110a6 0x237a48bce910e22) (w 0x231421a83c507d6 0x337442983131326 0x224c30481a50d2a 0x245c47888ad11c6)) (q (w 0x1c447a3850b1d22 0x151431587de922f 0x2adc6538af98a7e 0x142c453869b16ee) (w 0x386c6f689569c37 0x386e2e9850b190e 0x3a464608ded111d 0x264c4238a091c36)))) (q (q (q (w 0x1a4442489b110a6 0x2d742044e1b8a16 0x10d40bc8e050622 0x6944e8854919ba) (w 0x24d4454895d0c12 0x26c44078e1b1186 0x214c42488511326 0x224a702c50b0d22)) (q (w 0x386e47888ef1bda 0xd5438889171c09 0x30456d47119e8e 0x334a060cd2301fa) (w 0x1fbc26e40fd87ea 0x1c462948710922f 0x3d2a702c3c51861 0x32c56d4f35878e))) (q (q (w 0x360c7364f4b866a 0x6440d087089eaf 0x3d7e18c8c129eb3 0x3d867ac8705086a) (w 0x3d8e44e8f4b1eae 0x9da388c7111275 0x32a605180431952 0xd1c28180bb1b05)) (q (w 0x6bc342876915b6 0x28243f8808b1ca2 0x1a44429879f108e 0x247476285ce8117) (w 0x8140fe84531bf6 0x9e4244866d03de 0x28c02184d91952 0x22e0458b9a835f)))))) (q (q (q (q (q (w 0x6bc04581690a05 0x1dfc4238a090fe2 0x1a44428873910a6 0x2492045c6090ad6) (w 0x6be493869b1e6a 0x394434d86a50a9d 0x1d0c3a387c30e5e 0x1a444238a090182)) (q (w 0x241c0d78aa28ed3 0x140c3b483ff02ea 0x162475e858d09b2 0x11cc48c856b0116) (w 0xd54081813d0a52 0x203c4238a090fe2 0x2384285869110a2 0x1c4448d89271166))) (q (q (w 0x1d0c691408b9e8e 0x1a1456d8c7f0a06 0x214c3cf88470fe2 0x380a0d7cf4b0d22) (w 0x394438443ff8346 0x3d5c4238a09035e 0x1a44429879f1e96 0x2a8c0ba8502835f)) (q (w 0x370475e87e10d46 0x15ac1ff81af0326 0x3d2c7ab85291232 0x1e7c407808b1132) (w 0x214c42887f11412 0x22cc48d8691108e 0x40c38888e1124e 0x22e7a3850b06aa)))) (q (q (q (w 0xa4a0c9c0bb0e79 0x16a41f38711990a 0x1eb44ef83a5074e 0x36606c80088e87) (w 0x2432045c3790115 0xdbc04547c39812 0xc4c0d288908117 0x10ea63fc433086a)) (q (w 0x6946e84c858626 0x348e34d856b1953 0x1f9c0c881a10e1d 0x37466a88d7f190a) (w 0x972701c6050d19 0x3cd61b483ab05fa 0x7ae1b481eb0755 0x3af42c683191819))) (q (q (w 0x6b43974c0d8872 0x3f436984350ce6 0x3043a387451a22 0x264c4238a0901fa) (w 0x140a688c69110a6 0x11bc3ef4f6596f2 0x10e475e8c0d0622 0x214440788531326)) (q (w 0x3da61e389a29ecf 0x311c46f4f6b8ac2 0x268a693cf551a4e 0x3dbe2b08f6d87b6) (w 0x14a43458f6b1a4d 0x1e7c4c988471412 0x141a693c8530efe 0x22ac237856b1a22))))) (q (q (q (q (w 0x349c45d88ad116a 0x1a5442387f11ede 0xd54081852916fa 0x349e345808b0a16) (w 0x6ba7b8c1a51909 0x22444668f7387fe 0xcd47114f758ad6 0x388e1a682790666)) (q (w 0xc4c0fe89cf1632 0x214c3bf879f1eea 0x3dd634a8851101e 0x224c7bbc3131631) (w 0x31fc1fa8f75118a 0x3dd634a88531326 0x694450846f1135 0x1b4c35186a51ece))) (q (q (w 0x28243f88aa31bfa 0x226a7bcc56b108e 0x1fc42b588a11b12 0x142c5be8695108e) (w 0x2c6418c81ae9ef7 0x3de41fa81031ef6 0x142c5be86950ad6 0x1c3c75e87e69ef7)) (q (w 0xffc0d2866f0ace 0x238c449882708de 0xfd41f98f7b11d2 0x1fc4407856b1ef2) (w 0x2df434a884710a2 0x22c28583550a52 0x19bc6404f7b9a4e 0x3f421a89631d7a)))) (q (q (q (w 0x264c40783ff104e 0x214c4288b7d116a 0x6942b586910a52 0x349c7bd88bb111e) (w 0x22c2640c08b0a16 0x7ac79a4d279ea2 0x6b411f840883d7 0x7f464282730332)) (q (w 0x17fc1898ae517b2 0x236c3458f6e9e6b 0x264c3cf877f1e6a 0x254c285869110a6) (w 0x23c41aa88c30116 0x5d46b648db9902 0x14a438489350ada 0x1c1421a83190622))) (q (q (w 0x22a40d28f4b1eae 0x1fc44c9879f11b6 0x254c348884710a6 0x142c64088f11186) (w 0x28c21948db8116 0x30e40b381b107d6 0x320635383311d6e 0x9e479ac09d0361)) (q (w 0x7f46428c8707ea 0x233a7a8c31317b2 0x40c09e8f511ede 0x22dc49c85ff0d16) (w 0x1a44429877f1326 0x3dee285894111ca 0x3d2c7ab8c871ec1 0x264c3cf8f7b113a))))))) (q (q (q (q (q (q (w 0x250445b869110a6 0x22c28588db11ca 0x14a45be8f7491b7 0x56a7b0c50b0206) (w 0x362448c4f75836a 0x247c7bdc56b0a52 0x1a4442387f10116 0x236c48d89270a16)) (q (w 0x211c3f88f7a91b7 0x35166a28c849ef7 0x34442814f7d9afe 0x211c3f888d90ad6) (w 0x15ac6c44d118d22 0x15147be88cd1eff 0x26c468888390a7e 0x321c42387f11092))) (q (q (w 0x1a44429899301fa 0x15ac7468f3e9a23 0x234c4a8831303fa 0x1dfc4c98d11125a) (w 0x24ca688c69110a6 0x28413c4e8d9efe 0x287c10283191e7f 0x3dfe6fd866f0946)) (q (w 0x2e347c0c3c31eb5 0x15146a4853f1efe 0x20e464380fd0a7a 0x264c5048e8d156e) (w 0x21244d888530efe 0x211c3f88851101e 0x37ea7c1c2af0d22 0x2adc41c8c8715f2)))) (q (q (q (w 0x34447c189510ad6 0x26c442989931412 0x14a434888471092 0x40c1aa850b0116) (w 0x22c46d852916fa 0x10cc17985e295f3 0x1d1c3978311047e 0x14145a1856d0182)) (q (w 0x14a449a846f0a02 0x40c57c89530bfe 0x20843f8808b06aa 0x1ce44298993108e) (w 0x2be6285869110a2 0x1d166a787450181 0x329c237866f0a0e 0x1a6c29488b50ad6))) (q (q (w 0x230c45d88c101fa 0x28244c989b115f2 0x211c42988490fe2 0x142c1aa81030d22) (w 0x238a57cc8db0116 0x1fc42b585291b12 0x23c44748a8d108e 0x2be6045850b15f2)) (q (w 0x15ac4538f731265 0x14fc7bf88a09a23 0x37b441c8ab70a8a 0x26c43bf8a091a22) (w 0x3f4428880f1092 0x15ac4298993190e 0x3d841578691108e 0x142c2948b7d0206))))) (q (q (q (q (w 0x3b6a688c50b1d22 0x152458c8f4b1eae 0x254c45485ff034a 0x203c68888c312ba) (w 0x214c42889930f3e 0x2be470d850b0d22 0x236c045850b06aa 0x10d418c81b09153)) (q (w 0x3e0446748c38866 0x4f46408f511216 0x22dc49c85ff0206 0x1eb44a08b770a7a) (w 0x214c3bf8993108e 0x37bc7b1850b0d22 0x214c50489930f3e 0x24fc34d8691108e))) (q (q (w 0x23944a08939116e 0x236c045850b1152 0x247c7bd86909153 0x142c45489271236) (w 0xbf4712408b8116 0x25dc34489ce9153 0x10cc3db87b91412 0x14ac45248db8626)) (q (w 0x22e0458f46923f 0x203c50f84d30b0d 0x1fcc4318199035a 0x1a6c2b588391426) (w 0x25066768996924f 0x2dac4a9c5810869 0x22e1b7808a95f3 0x1212688cd01108d)))) (q (q (q (w 0x3042814e1b88de 0x38961f589108183 0x10ca045c3790115 0x264c1d28eb71bb2) (w 0x1a9c42388530f5a 0x376600d833107d6 0x29c6878ab5143d 0x3d943484ab587e6)) (q (w 0x11bc688868c9d23 0x203c4284d118bfa 0x3d1e00d873c9db7 0x3d8637f876f0489) (w 0x10cc051830f0361 0x76c2f04f63886a 0x1f5441a86769ee7 0x3d067a08eb69ef7))) (q (q (w 0x107404a8f1d1e59 0xf140f5441d883e 0x3e0618c87089e5b 0x2d4c018c18d0061) (w 0x2d4e18981fd190a 0x15ac25c853f1efd 0x236434d8b770daa 0x203c3bf8a090bfe)) (q (w 0x264c07e8c8710a2 0x3e0e6c5884710a6 0x7f4642803104f1 0x1dfc7c180318626) (w 0x17fc6c588531326 0x107620e8e8c9f07 0xf8c20e8af91071 0x264c4238a090fe2)))))) (q (q (q (q (q (w 0x362c42489b110a6 0x4f475d8f5a883b 0x3a847ad4af98786 0xf0c42489b115f2) (w 0x22c7c1841d1756 0x10767b5850f1b16 0xfd40d783190875 0x31fc2b5850f034a)) (q (w 0x63409141af9122 0x3c7435186a51ece 0x3de45518dfd0da6 0x1fc42e983e3083e) (w 0x3cb42b588471412 0xf143b185d30116 0x40c0d7850f15f3 0x264c3bf803106aa))) (q (q (w 0x22c2ff8d8b10a6 0x69445341af883a 0x211c5048b6b086a 0x3d5a746c8531326) (w 0x39bc60982031b36 0x69421a843b0632 0x15ac2878f7e9b37 0x1b5441c84b90a7e)) (q (w 0x3f46cd88a70d36 0xc420e81af190e 0x211c50485ff0116 0x214c3bf879f1326) (w 0x214440788491362 0x388c4e740319b16 0x140a0d7c31303fa 0xc4076856b0a1e)))) (q (q (q (w 0xc66c588470fe2 0x80c37f8d430e55 0xd241a68333066a 0xc40628c8701fa) (w 0x362c42989930f3e 0x1076053858c8063 0x19bc50f81ad0876 0x203c6f78dfb01fa)) (q (w 0x151429f8a091326 0x2ddc423885310a2 0x1a6c2b5850f13ae 0x3dac737c8c11c47) (w 0x258c55a4ebb8062 0x3f421a858d1d7a 0x21445048993101e 0x275c382884710a6))) (q (q (w 0x2ad60d2856b0a1e 0xc60188ebb111e 0x264c4498f711189 0x1a544298f6b15f2) (w 0xc445685ff0a1e 0x388c4774af986de 0x2be61b7803115f2 0x143c75dcf650d29)) (q (w 0x17fc57c80ed0ad6 0x2be61b78031115a 0x2be406e8ab51125 0x3d52018c36f0062) (w 0x228a57cc5611eda 0x143c6934ab5956a 0x4f40d78af89e3b 0x1e7c3bf8ab50206))))) (q (q (q (q (w 0x362c42388531412 0x6be0188f1d0bfe 0x211c5048e231e9d 0xc40d78e6f1b16) (w 0x2ad62878f52835f 0x6bc45688df0bfe 0xc64aa803106de 0x151429f8d450945)) (q (w 0x321c34d88390d66 0xc449041af81fa 0x169c2fd8ca28063 0x39be18a8f3e9a8b) (w 0x3c7675e8963143d 0x10ea796c5491ce1 0x321c7ac84351ebe 0x3d5c19a8d949ea7))) (q (q (w 0x2eaa7aacf531b2b 0x129c0268f3106ce 0x1f645b485630012 0x14f478b404d8786) (w 0x24fa1b3c3c31072 0x233c02f8367009a 0x26c47aa889d1ea2 0x21244c9879f0efe)) (q (w 0x17fc0818d8b10a6 0xd9e1b788e4809b 0x3202026c8b7009a 0x1eb44c9879f1eaa) (w 0x2da66c5884710a6 0x40c026890b06ce 0x17c467404d916e 0x3d5444e8f5101b2)))) (q (q (q (w 0x214c4c9879f0efe 0x3662ff81031b16 0x3641b3c0e111c9 0x246c49e804d116e) (w 0xd9a06cc08b0062 0x13406c890b16d2 0xc445b891b127a 0x3df2018c08b0206)) (q (w 0x3dd2026c53f0972 0x1f47978095026e 0x264c5a940d98012 0xf0c06c43678efe) (w 0x36664f88d900be 0x1d1631587450a05 0x1a6c55b8dfb01fa 0x15ac474895116a7))) (q (q (w 0x1d146fd4b698a1e 0x15ac46c869b156e 0x10541b347458a1e 0x40c07e874506cf) (w 0x143c2b5899306aa 0x3d6c75080d88e8b 0x1d1420a83c3055e 0x264c5b4850f0ad6)) (q (w 0x20e206cc10306aa 0x23bc4628ab7009a 0x2eac75c8f5a809b 0xf8c1fa804d0786) (w 0x23bc34d84e71ca2 0xc40458f6b01b2 0x26c442989931412 0x211c3f8856b1092)))))))))) (q (w 0x3667688a6a809b 0x3b5220ac3c50762 0x2ea476980091322 0x105409c841f1762) (w 0x3a2c891078a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222653386473476),(16,990910678431768709),(24,5152346125293940108693591097860199),(25,12645524643845),(26,1396185707433091094),(27,9150611980239077974053),(37,21762362033678585266511876),(38,155101561118653185987266930629002693785621927813061876939137490985),(47,102815948365981),(49,1396149973036736537),(52,90673421170501635002310673),(61,66498484090639526938181777),(68,1693419986250965033),(69,9371954915070881226905),(70,222654191878160),(80,12986944728738331500553),(84,128451320029296518781566984),(87,11400484171913575448596),(91,544994935452770340),(96,6937272415684188383997651363020824),(97,15237235799160585879571),(108,76471494908665259641634844),(109,196266382737444),(119,1396146123604959251),(126,1441221706257014815),(140,8523251546599267180693),(142,70124191552762045392953493),(152,3800484180133618819113),(170,11400650846886532259876),(179,96725650673923516201844767),(182,1720444884831445023),(193,10403119255),(201,1254504710997499092996),(203,125907840114851),(215,7708107969400784340695337205768233),(216,29015916919841163728584720),(217,29016581061176261829951504),(233,1008911880453062808),(235,1144045712897966267),(242,124825206662251983023669283),(245,69520245237368733740368022),(264,30224768984008544149979140),(274,99517145063586),(282,8707800064226497896588),(292,30829600855720030204313616),(296,71939609518613187676946601),(306,849258000516264605075458523177),(318,125356406538277),(319,6288081818312266927601168893272114),(338,1058452027922145455),(342,584378427639960483573290868876),(356,855786745148776602),(358,71636086715060426458071173),(359,176475307679764),(380,84628054283725385901482004),(385,544992733207896100),(387,136354744041577),(388,19345137664825822487494672),(397,7707625163716305592310036380844048),(400,7121285482900595490973),(401,106114751733918),(412,216057726263300),(418,37782916828106974120288297),(435,4828576877652695699965083471618053660398166057),(463,156683964022804),(464,3416421),(468,584365431650461100515561529484),(507,1783460091014864912),(511,106389051217824415410790417),(514,1788098380413870100),(515,38083524784860919274651664),(516,38083487868852574695440400),(518,7121289991997915218074),(519,106115691405456),(521,106115691372688),(522,9334894769545442328604),(526,106389051217824413800202257),(533,1040434329870999715),(544,38388006913682204338290733),(546,1139547610023428253),(582,13909137799641332883497),(593,4021867644610805334060),(606,128452353245149422426816524),(627,1720444885033295934),(678,3911142140323983622172),(691,1540284404982284358),(728,14499618279578013556770),(739,15906676909),(755,128106528039079),(756,77077544396103195135762582),(779,130857387237542),(807,140754468479133),(814,9408979014204630991021),(818,138554371768492),(821,1067482317055287450),(836,1720444882952634419),(874,4612235524109629186089),(888,1157564200911634496),(893,4686036011203349413976),(894,213862125879372),(895,216056316706820),(896,7564011834922329342092),(897,27202085455049552476389380),(898,544983937785921568),(899,220459195646028),(900,217706389553168),(901,11342651444),(902,224852409729028),(903,224853215133712),(904,32038231518424479794708496),(905,21542936664),(906,3481897),(907,3514653),(908,3547417),(909,1860020734655873049),(911,3252489),(913,3219725),(915,3350797),(916,213858098855952),(917,215507366297616),(918,129660245848911147956273160),(919,220455168622608),(920,15827531609519291531283),(921,208922041360492),(922,1441205211434975257),(923,3481959),(924,3514697),(925,3514711),(926,1254504710997364850692),(927,3252501),(928,3350805),(929,562166742929010381615983158689588224147472),(930,626462948772568137145411534876),(934,3449113),(935,2048741269480400219812491260272662),(936,3514649),(937,84628386370159656615223316),(938,3219739),(939,1058441031329284259),(941,427414925790639929054041969334664504246290),(943,1148521271623278762),(945,846779546565206189),(946,3547421),(947,299614134341578315137754177577),(948,11602018569360177038705901509664780747644128649232),(949,3416379),(950,107605761626497342771732516),(952,3252519),(953,140200551866512),(957,3449129),(958,11400556238304780255240),(959,3547433),(960,1148524020469555354),(962,3350827),(963,3416365),(965,3481901),(966,3547437),(969,14905257468874591666192),(971,139104127631533),(972,4686035995256739479588),(975,3547445),(976,1153060607593242781),(978,3449143),(980,1400689309610868758),(981,3547447),(982,3383611),(983,3449161),(984,3547451),(985,1540282755513245721),(986,4464440851152175808532),(992,21542936680),(993,115460828326234054130933825),(995,3252549),(998,3252551),(1001,8302034751047790231709),(1002,216061149134924),(1003,3252585),(1004,842273747243344016),(1006,1153061707843117231),(1007,4095654622005155168302),(1008,217710416576588),(1009,191871893323852),(1010,1396149973036736550),(1011,224307486343244),(1012,1396149973036736534),(1016,3383639),(1017,4612122918174885347398),(1018,12654903335411828588576),(1019,463910897484898329),(1020,1783634368037486621),(1022,57430913249735399829643408),(1025,1148521271623344298),(1027,3137889),(1030,2892105),(1031,3514721),(1032,562167574122539872643765533257642019012612),(1034,218256615301124),(1036,37783433354926297895436300),(1037,3449189),(1038,3121509),(1040,3383655),(1041,14130701413602044723238),(1042,1148520721598988442),(1043,4685968447862754517065),(1045,109961364316249),(1046,11363649243207575085076),(1048,11437445230550361497641),(1052,208915733127260),(1055,2548021),(1056,544992186539212836),(1057,229256362475570),(1058,279253417023684628),(1061,11585127269531094761514),(1062,123155503849561),(1066,8264961083725065166902),(1067,3984960646211776692265),(1069,25569468504),(1070,38388006945228295068098601),(1075,3137845),(1076,97318390276254),(1089,1148547663124029610),(1108,126455314186407),(1121,6490608777303409500866889977659416),(1133,38386863053418397889306665),(1154,4612172460517820334109),(1161,42041865872275713524072823089896169504),(1163,1837513183288950800),(1167,977366891315003420),(1171,21104029996758604115374469991100850222),(1184,4501446939187763101732),(1185,32644834507279761295163428),(1193,11806353108571011948606),(1199,126459139006569),(1200,1008906380210020406),(1201,12986944727089064181789),(1202,1540284404780687391),(1203,1396170314471628838),(1204,886458763938104537795170590761),(1205,11476967556),(1206,16711491636),(1207,16710533160),(1208,12148088997),(1209,123706736386205),(1210,1807988108998335512592),(1211,3416373),(1212,3088693),(1213,14966800539),(1214,238048227270692),(1215,3121529),(1216,25569468520),(1217,563017031751663720),(1218,208915598770235),(1219,3449141),(1220,1153060608667033781),(1221,140754468831457),(1222,3911115109376611991556),(1223,103366241058837),(1224,16980459741),(1225,3547457),(1226,169328482099220),(1227,169328750534692),(1228,3481957),(1229,54503702640835042062978554688285376516),(1230,218255339962372),(1231,1697253593662491852804),(1232,2629929),(1233,76776124715046117282676924),(1234,207262304419872),(1235,3383607),(1236,2629943),(1237,31132238197548901095252000),(1238,3088695),(1239,12148121765),(1240,3416445),(1241,3121473),(1242,2398342472200047796249),(1243,127558718398628),(1244,209461327675424),(1245,169328750534676),(1246,3121461),(1247,1441205211435089945),(1248,1387164214124494889),(1249,1044961021121634436),(1250,169882667515992),(1251,27649843304),(1252,20871848040),(1253,123708011561121),(1254,1387164214124494893),(1255,1387137825644060713),(1256,106390084249006641569333277),(1257,27918278760),(1258,20737630312),(1259,25233924193),(1260,886458763938104537794700689430),(1261,102816485245085),(1262,103366241058973),(1263,227057339220018),(1264,125905424130180),(1265,208923115102330),(1266,11400632832487955669028),(1267,2048741264040418498981349084528648),(1268,15369412773),(1269,4685909879624370184221),(1270,108202919607636519910039593),(1271,139103590645948),(1272,3449175),(1273,3137879),(1274,3137847),(1275,139104060145821),(1276,1139536612423999645),(1277,16980484325),(1278,12987079838376689074208),(1279,227055460089878),(1280,1715941283526803478),(1281,13909340484717530103846),(1282,3449209),(1283,11074289813),(1284,3383679),(1285,129757741351045),(1286,4686022494354267422752),(1287,129757741351061),(1288,2398342471100536193044),(1289,37783433305411993916342304),(1290,29319919509901366918627353),(1291,4612172457769041264672),(1292,140754468438173),(1293,127558718529700),(1294,170978420703280),(1295,3911115109377417396240),(1296,32039854976030249945767966),(1297,217896187293811511616619069460),(1298,14093884496543291498551),(1299,14966554779),(1300,2548009),(1301,125906699329684),(1302,76776124715052714620879036),(1303,1153058409308528856),(1304,9371810715761507786807),(1305,31435871762646291563749444),(1306,125907571646628),(1307,99516070953000),(1308,563017031751532632),(1309,99510097608728),(1310,21542936673),(1311,990910678432129177),(1312,3219755),(1313,103366643687583),(1314,16980484269),(1315,106113677860960),(1316,11342651456),(1317,10268180520),(1318,129757943210185),(1319,208915598639155),(1320,2629941),(1321,11476983940),(1322,1153060608197222573),(1323,106389051208817216625811481),(1324,97318120980524),(1325,544988885588246560),(1326,1387138925356941332),(1327,4464580470439084851220),(1328,4464548963384440635417),(1329,15348127970173154623520),(1330,11208532100),(1331,208915598639163),(1332,544992733878943776),(1333,139102986404013),(1334,1711437685778587693),(1335,4464580488581832114208),(1336,228706539602008),(1337,3088681),(1338,23958855784),(1339,2398315446753187594260),(1340,1153047413453594748),(1341,140754468429981),(1342,140754468577477),(1343,1139538264442904745),(1344,846776247359135892),(1345,1139510223138218132),(1346,16980484140),(1347,1139515171880018074),(1348,71333560175304735051776163),(1349,1148557009912398040),(1350,25234710649),(1351,27918278753),(1352,1153060607593193629),(1353,6369444187942954241130943197143090),(1354,1031445275444060308),(1355,1720480069539831905),(1356,6085460710890110692861538700902412),(1357,11437553318590417379366),(1358,544971292261195801),(1359,846779546565075101),(1360,103366241099924),(1361,1720444884831969342),(1362,103366241099933),(1363,7969853724688536248468),(1364,788223404620939427),(1365,84628386370159656816549908),(1366,127558718357613),(1367,127558718398573),(1368,69822402900790295800234128),(1369,12215083159),(1370,4686017987458252677179),(1371,208915733127276),(1372,13134626775416653520932),(1373,37782732306603249683062825),(1374,1062976521021759651),(1375,169883070341228),(1376,25233924169),(1377,127558718136453),(1378,127008962584740),(1379,97318457319579),(1380,262470491963639807555798409246),(1381,869298094726373530),(1382,1139547610023493780),(1383,207261499015204),(1384,37783433354953237272592409),(1385,89464311135655545251635236),(1386,208915598770275),(1387,114861087508179586827198500),(1388,4612172442925231693872),(1389,544983936980631572),(1390,881488572200419183259267137589),(1391,1693419987324903497),(1392,11437445230550093021225),(1393,1693419987324706841),(1394,1387141124380270633),(1395,9335110950025413558412),(1396,940942028867007175288410570788),(1397,26598766387492194846162952),(1398,85838345315541998721253396),(1399,36573843362444225194147860),(1400,12483518615),(1401,71334187369106840803901597),(1402,89464347790447414392070149),(1403,11437229051169768382483),(1404,4259788101846006652447043975612820665972301868),(1405,71636972302900499246719124),(1406,1693419987257720905),(1407,1062976521021759652),(1408,9335174027361385980077),(1409,84628054328766330044620820),(1410,1153058409174204617),(1411,106114751766686),(1412,2924841),(1413,10957852425724612870180),(1414,1441187619047448601),(1415,2695489),(1416,36573252999098015563456544),(1417,125907840041101),(1418,31434469602905265302405128),(1419,36573991008493446672089124),(1420,36573843403007410850627613),(1421,170982179143768),(1422,2988714853098133372944),(1423,71334187369105191335133341),(1424,1153058409308422345),(1425,4464580488581026824228),(1426,76776124715046115403595869),(1427,26598323548540835505274888),(1428,1612345298226061350),(1429,1396149973036711961),(1430,16624427273292065200537604),(1431,169328482099236),(1432,1049407440842334316),(1433,3800475185030400983044),(1434,37783433354957087979618340),(1435,563016481123401787),(1436,10330847766002486419464),(1437,36573843362462368478339104),(1438,544983937786036256),(1439,563016481123270715),(1440,4612235524109159301165),(1441,812120101421584147896101838865),(1442,1013420430231576724),(1443,235303609368664),(1444,1396151622572630041),(1445,1396146124611698710),(1446,26598323611591230288461832),(1447,32644797613767974040444964),(1448,70729171052472615723876506),(1449,285881050713476936780682224169404821681335353509060632),(1450,842272647731773588),(1451,2398355982999265525792),(1452,2398355982999064150041),(1453,1711437685778554909),(1454,1711436584387567645),(1455,74961665948353913049776276),(1456,210560839303200),(1457,11474271148208413655048),(1458,10330573028282805157896),(1459,2804229396312455528452),(1461,1720444885033271358),(1462,4612231004565740625940),(1463,842268249215500451),(1464,262470491963585756112791707652),(1465,131403183644834),(1466,125352715067437),(1467,572025880273715288),(1468,3088727),(1469,140200551833744),(1470,1035937876733272169),(1471,1387138925357015081),(1472,1026913077574344741),(1473,11400556238304780271652),(1474,20871848024),(1475,12483272827),(1476,4464566977782278955049),(1477,77077322904563323418026144),(1478,1144037463137443898),(1479,11437445230550093045801),(1480,1026915276597567525),(1481,108202698242201286787514391),(1482,12617969301671677190183),(1483,4612235524109360660568),(1484,1153061708111863998),(1485,19344510362924130330935312),(1486,4685950428514630352912),(1487,855787295844057244),(1488,1693419987123503177),(1489,1153061708246114494),(1490,89464348029142592689324040),(1491,8412471985915394564120),(1492,1058450378654703789),(1493,1058450378587480221),(1494,209460522156052),(1495,38387896323305699291963447),(1496,855787295844180131),(1497,65304694271634111474427761275846230034),(1498,13909394504820361412634),(1499,8671001142324062691491),(1500,125352446599209),(1501,89464348038150891455676424),(1502,13208364209916567396390),(1503,1148548761762881719),(1504,206716307046497),(1505,1148547113166889158),(1506,11437260579116744564777),(1507,1396148323769245737),(1508,89464237222574612355031048),(1509,89464347821972611783745544),(1510,16710631476),(1511,170979964272662),(1512,16624242828369326241873924),(1513,146090526637718666236546646020),(1514,1157564209166024768),(1515,140754602672223),(1516,1441187619047579689),(1517,32038231518424479794610180),(1518,33549388792942766262992900),(1519,4095654622002202001424),(1520,1445684620799877161),(1521,99516675235989),(1522,574474000999981869804061909045),(1523,89464347758918368374235141),(1524,124825391170226766032961571),(1525,84628386437713650757304337),(1526,38387305919409498479771664),(1527,1121527164602753190),(1528,3763460089245669244944),(1529,131407344877745),(1530,13221798050),(1531,76472675527300427052908684),(1532,1144042963783704774),(1533,1121526065091354788),(1534,572010482949873689),(1535,3800358059550829625364),(1536,314470321470415540719135735824),(1537,1008892082800304153),(1538,131407546204334),(1539,107598382910851810972770345),(1540,1720444883153985595),(1541,139104127590604),(1542,3925366733985287044785140527034263442259517472),(1543,13134568225872584024105),(1544,11806208963692498034720),(1545,1783495275789672464),(1546,2398315445104255696916),(1547,2941237),(1548,124830151204862004619362392),(1549,4685765761137155244052),(1550,1787947745441669124),(1551,104465885880343),(1552,147891428212812),(1553,408356786708674301568382375699105685045252),(1554,11806488200064876650521),(1555,2398315447853504561184),(1556,1139539913710731452),(1557,8412490009117514285197),(1558,9150485846458861035529),(1559,1153058409174278345),(1560,1139536614571606189),(1561,127558851878951),(1562,141304224292990),(1563,141304223744064),(1564,1441187618846269481),(1565,1441187618846138393),(1566,141304224292960),(1567,139104126533676),(1568,141304359002208),(1569,141304223744096),(1570,89464347903035205851840537),(1571,11806488200064876781609),(1572,10920940892388331929605),(1573,1441205211435089949),(1574,84628054292737532555853841),(1575,13134568226422339739683),(1576,1765480877145907216),(1577,140754603065407),(1578,139104127385773),(1579,84628054184644544429195281),(1580,8377269059618448893371775378735166),(1581,983019296370716496260558503940),(1582,1396148323769114649),(1583,10920940892388331905032),(1584,1441187619047464985),(1585,59243748473242993885773957),(1586,89464348029139843910148101),(1587,14610114065644726239257),(1588,767541564736506847820750389252),(1589,89464347821974261319671843),(1590,227055057289238),(1591,69520245214843587771252886),(1592,125906229436548),(1593,52174673558427725714604732584797896727),(1594,8264992624863697272860),(1595,103915996815404),(1596,103915995889692),(1597,1441187617638129681),(1598,1148547113099706558),(1599,96720411951746562608578601),(1601,1071984270166646947),(1602,1441187617906696224),(1603,1441221704109383721),(1604,3726688208735562776580),(1605,13134568228071808999492),(1606,49187399129987718660760320031118868488),(1607,4095654622005155168305),(1608,1067422939064770664),(1609,1878068121601269795),(1610,12986944727638819987479),(1611,13134563722822712401961),(1612,309521886043776919736875819033),(1613,1860053723763269682),(1614,31133308239319462188605481),(1615,1040434330542137494),(1616,1076460377775333538),(1617,107599010100150317097525289),(1618,209460522270756),(1619,1720444884832075873),(1620,37783433305411993647718429),(1621,37783433336941040000933929),(1622,89464348038150891925479432),(1623,1153061708111528111),(1624,7121294495048188510236),(1625,842272647731773593),(1626,4464535438291236077593),(1627,32644797613773472068378665),(1628,1697253590914048327684),(1629,1058448727910678691),(1630,1720444884026376243),(1631,1387141124380139545),(1632,84628054184646193965113349),(1633,272378244514438206082985115689),(1634,544992733073653780),(1635,108202919607636519909892131),(1636,9445746396616224137249),(1637,11437553318590417379350),(1638,128654404575399),(1639,140754602549415),(1640,176480005865580),(1641,1441205211435089951),(1642,1441205211435032607),(1643,1135009372893569078),(1644,4464580493529634439197),(1645,140754468741308),(1646,36573843402999164513419293),(1647,15369347237),(1648,139104932864188),(1649,84628386437707053687554068),(1650,1044961021121700003),(1651,140754200363209),(1652,140754468438189),(1653,10872889493),(1654,169882734575666),(1655,3800484176835083935785),(1656,1860043275852242969),(1657,140754200363233),(1658,140754200355017),(1659,15034212513),(1660,1387164214258737193),(1661,29318849481636657039089684),(1662,1445689568937811990),(1663,106389051217826614904102941),(1664,227055460089926),(1665,1540340480276627478),(1666,4685909879624369905686),(1667,84628386370166254490329113),(1668,15237506058024618049606),(1669,1540284405183340569),(1670,1720444884026638427),(1671,4686026979260921790480),(1672,544992186069614665),(1673,14647169698224553762867),(1674,139104060022941),(1675,22971287808256118655918084),(1676,103366240927781),(1677,1040435979809480854),(1678,4686036004053637849120),(1679,343042845704939769748439498909711468052520),(1680,29319956290787428287234064),(1681,4686035998007867482141),(1682,176479871082532),(1683,460564474184603260297169870888),(1684,106390084249006641569308697),(1685,38388006895683748948852761),(1686,38387305887873854989656080),(1687,93095811537533775709282357),(1688,114859316620744658996461597),(1689,940942028867007175288410570820),(1690,37783433336942139713888297),(1691,762587084164157736837386993668),(1692,855784545655701656),(1693,1032479776197330577304945197081),(1694,1788098380413829145),(1695,1878219301228675097),(1696,26598766346961997491544072),(1697,1441205211434917905),(1698,13134644787066249257001),(1699,792313665255936879660489957424),(1700,945882908765635698365110427707),(1701,2576175533992322258557043017588769),(1702,15975173135896802664489),(1703,14611532742964030554209),(1704,208915598630941),(1705,208915598680155),(1706,118760410349661),(1707,1711436585126076507),(1708,32644797613767974376046633),(1709,1139529466135158937),(1710,38388006922689403123310633),(1711,208915598770227),(1712,14500536988059312504836),(1713,99517413490845),(1714,1148554809748234456),(1715,10330573028283274960904),(1716,2576168106353045822008168984789000),(1717,16624242828372074685399044),(1718,12618036868861905149974),(1719,1720444885033009183),(1720,38388006891162556464275481),(1721,38388006891164205731717145),(1722,12214247475),(1723,1153060608667033787),(1724,8412553061708635938874),(1725,3578961114515223289864),(1726,762587084164207280281914384400),(1727,208915598762029),(1728,6308138901064340297025579884216336),(1729,1787958191875989522),(1730,1396183508611162137),(1731,15237560103968790954021),(1732,1540287703718494281),(1733,206716307038249),(1734,106114550341789),(1735,107598382910851808959569961),(1736,14647169687227289714692),(1737,107605761608481292780216356),(1738,1788098380413870109),(1739,544991086893244457),(1740,13208337187768711389231),(1741,792374717116663582005657935901),(1742,12617996333165046063143),(1743,162181052350480),(1744,980554900165229994935591510048),(1745,25233924121),(1746,13909331477518141374500),(1747,14020912673430140526628),(1748,207266465685612),(1749,572025880273846376),(1750,4021714505177285935108),(1751,163285597749336),(1752,76776124715046117081350332),(1753,106390158035981287140491293),(1754,238047824478228),(1755,207261498900500),(1756,140754468479149),(1757,14020912673430744506413),(1758,206716306989081),(1759,4612231007312170688537),(1760,106390158035981287140098077),(1761,36573991008492346287743012),(1762,36573991008492346287759396),(1763,208915598762085),(1764,11363649242107258019859),(1765,4464580488581161066532),(1766,9372067512760630034615),(1767,15369314469),(1768,7708107968794513465291524056358941),(1769,84628054328772927114387461),(1770,990902432094724249),(1771,84628386370172851560062996),(1772,933445176594910608464818774037),(1773,141303955857534),(1774,14093884496543492849695),(1775,10404391531424638001170),(1776,15053106174030913511514),(1777,1396185707433091110),(1778,141303955308608),(1779,141303955292224),(1780,141304224751742),(1781,125907571744937),(1782,4686036011202611183645),(1783,14093884496543895527471),(1784,1076489516310028442),(1785,127558718095469),(1786,12148031637),(1787,1153061705091317911),(1788,1153061708312830135),(1789,1720444885033402462),(1790,1540300898059354182),(1791,32040260867454665727688722),(1792,14611532742964030513249),(1793,1693419987123503145),(1794,1139536614571597997),(1795,1071984270166532259),(1796,1139540462862295197),(1797,1153060608600219836),(1798,1040457421292904614),(1799,10872922261),(1800,1040457421293019305),(1801,114912388489360),(1802,107598235323386771469148165),(1803,169882935984220),(1804,208923115102300),(1805,99135754595086068942929928),(1806,10330613560679719968788),(1807,1153060608599883949),(1808,2398342472200383283220),(1809,4686036011203013910593),(1810,102263104741439),(1811,119695462494940364351602718),(1812,66497856833788126115897492),(1813,115460680734267067421147190),(1814,855786745148711066),(1815,71333560125763489614766213),(1816,945879886450987580949023612969),(1817,140754602934335),(1818,84628054328766330044620822),(1819,940872817863802708718784856080),(1820,1711436585126076493),(1821,1711436584656314445),(1822,9371972910221762240575),(1823,99517413499042),(1824,66498041368780108037496965),(1825,1067482317055295675),(1826,56826413396900891879309452),(1827,1950114167948484653),(1828,1031427680908771461),(1829,201763470950416),(1830,84628054184646193696653329),(1831,84628386437713650757320721),(1832,1720444884831944751),(1833,11437445230550092947478),(1834,1031427680908894356),(1835,544983937383309332),(1836,1391682112235282477),(1837,113945870734168820793319450),(1838,940872213290234954960546979844),(1839,15089873537195483340830),(1840,125906229502109),(1841,3911142140323043704859),(1842,819754649057148972),(1843,1148524020469555370),(1844,30829600855720030204215300),(1845,154484940767252),(1846,1788098380413829149),(1847,58492035665299827393081978341587976209),(1848,1878069770264682516),(1849,11806353092075116109849),(1850,140754468577468),(1851,1148557009912414396),(1852,30527775301252385926938665),(1853,2398315446753187569689),(1854,63144820485331225134495233259878989840),(1855,125357748199465),(1856,4612235524109360734253),(1857,126459139391593),(1858,130307833241773),(1859,99517413482653),(1860,4686035998006323953689),(1861,1031427131153162388),(1862,933482957703768610394625024062),(1863,169337004924964),(1864,66526762434582),(1865,21762361988639290457923588),(1866,89464348038147043567673352),(1867,1387137825308483604),(1868,38388006895683748948795417),(1869,1711436586065584219),(1870,819750801170038951),(1871,124825317342716425280978979),(1872,208922041376893),(1873,140754468380829),(1874,10604470301),(1875,1769944892408258564),(1876,1711436585125912605),(1877,13904085938255664949362692),(1878,1842001386934575125),(1879,1441187618846335024),(1880,1860035029313708057),(1881,1139540462862295213),(1882,1139547610761666747),(1883,1441221704109482016),(1885,544992735825428502),(1886,12986944728738331992096),(1887,16980353052),(1888,1117014211945234460),(1889,995395581528948764),(1890,130300450209836),(1891,68010194767478374821666956),(1892,756693258285949060),(1893,15089675361768039424004),(1894,309517956961094227341381156892),(1895,881479806860929592300569116708),(1898,990910679035838597),(1899,118761014403205),(1900,56826376431345803499569292),(1901,3088737),(1902,15705350341),(1903,127558718169252),(1904,1026915284315185189),(1905,9445881514501187559607),(1906,1081379),(1907,141304358969440),(1908,6247138154389739492442332469526532),(1909,84628054283725385901481992),(1910,139103724937417),(1911,109959283810345),(1912,1139536614571483293),(1913,36573252999091418627907620),(1914,990910678767403141),(1915,37782916828106973113630756),(1916,972881985667440797),(1917,13490495650),(1918,140204712665245),(1919,140754468774093),(1920,7140240105511707292694328877056016),(1921,1026930674324283433),(1922,140754468774113),(1923,140203773452492),(1924,128658431582372),(1925,1148520721598955670),(1926,812120101274010199155186147398),(1927,125357748330601),(1928,1139539913710534820),(1929,1148547113099509926),(1930,9334908288592877297821),(1932,4095668132804037279793),(1933,1148548761897123998),(1934,58488181990143066109791306326946848784),(1935,1044962120432017571),(1936,125907236135076),(1937,1153060608666984621),(1938,175934678769696),(1939,129757741424773),(1940,1693419986854944809),(1941,1058471819668201636),(1942,15385147560757058314260),(1945,4685765761137155350569),(1946,29015916919841163728584713),(1947,37783433323414844936134697),(1948,309517956961089724291509600300),(1949,76776124715046115403595933),(1950,38388006895683750492110877),(1951,58492035665299827393081979990855417873),(1952,4685765761137155276832),(1953,126041880357604387694485540),(1954,945824577910286286126261682252),(1955,1365212199236610990098),(1956,7748194942241249754916668503179340),(1957,544983936980459539),(1958,7748194943148349947997262195703901),(1959,115461713769949593800024129),(1961,14611262528082074214429),(1962,96725429335512629421350941),(1964,1783461189653897245),(1966,37782843009601082367393808),(1968,16322195845417702990692356),(1969,792310641760670104535796252696),(1971,4203841572908173929498881624266051403232124960),(1972,628950013665657792779689353373),(1973,76776124715046115403587741),(1975,76776124715046115403473053),(1976,11806353092075116109853),(1977,108202698242201285109784611),(1979,299612925157436709688140177437),(1981,4649079464413601824814),(1984,14610114067294866186270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472014,get4 s2472014 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472014 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9c3a28b53114d 0x15ac287804d1126 0x1fc450489931362 0x40c42388531092) (w 0x1364eb808b06aa 0x1d163cf89931ea9 0x214c3cf89931b35 0x2d4c5ad88ee96a7)) (q (w 0x29aa5a9c8491362 0x32144628b69878a 0x143c2c4853d1eaa 0x1e7c4078b530ad6) (w 0x69442988511326 0x366e4328b5a9903 0xdbc0268c8113ad 0x26ec6ec8996809b))) (q (q (w 0x1e7c44988971903 0x6b4382489790a6 0x302446f4dd98632 0x2e3428783669d73) (w 0x1fc40458af91e66 0x211c5048eb910a6 0x1da4281408b809a 0x35245c6850f1bb2)) (q (w 0x3d3c07e88390a8a 0x40c44b8eb90116 0x28243f8804d06aa 0x26c44298993108e) (w 0x3654384408b9092 0x321c1f5831911be 0x694625843b01fa 0x1e7c4c9804d0116)))) (q (q (q (w 0x1364eb836f10a6 0x22e429879f1901 0xfcc39787470181 0x3f421a843b014e) (w 0x3dac44781a50b1a 0x349c2b583550206 0x264c42387f10a1e 0x275c428880f10a6)) (q (w 0x20e2060c04d115a 0x230434d8ab71e9a 0x212450489b10182 0xc42b589d7108e) (w 0x2282026c36f009a 0x1052060c8e91eaa 0x107c63f8bd90272 0x374004811907c6))) (q (q (w 0x3740608f5501be 0x4621b3c9930f3e 0x224c00481a51e4a 0x37406f80c106ce) (w 0xc442989930f3e 0x228a1b3c9d7009a 0x1e7c75c80dd1eaa 0x211c4298a091326)) (q (w 0xd9e4eb8367009a 0x4641f189531d19 0x229c06080091072 0x1e7c4d880dd01be) (w 0x214c4248b531326 0x10563a28d9a8183 0x3044eb441f92a2 0x384026803106ce))))) (q (q (q (q (w 0x28f421a40c1809a 0x240d2811907c6 0x13406e80df111e 0xc606080311176) (w 0x2f64026ca510699 0x143449840c183fa 0x1f8401b8ebd1dda 0x1a2435186a5068e)) (q (w 0xde2b588ed1546 0x25521b3c74510c9 0x28413b40318062 0x225e6f689248e8f) (w 0xc649d80311241 0x15846ad85c50d8d 0x1a241a34953878e 0x1edc3dc8a0912ee))) (q (q (w 0x291468a4a3d886a 0x252420a889e95f3 0x11bc286850096a7 0xc61be8030971b) (w 0x250e34286831285 0x34424a0c3311281 0xc2640c56b0a1e 0x187424d403186f2)) (q (w 0x366e02d8d4988c2 0xd32631c22f18c5 0xc44ac4e8d8416 0x35fc7ae86b48063) (w 0x6c0ed873c9da3 0xfc41f588f29da7 0x269c5048e309e2f 0x177a792c7b71c63)))) (q (q (q (w 0x1f7a797c8430d96 0x34642df4f31847a 0x2f7a68cc6d10d06 0x3d365d786d30d46) (w 0x3d3e33682370bdd 0xd741af80f91ad5 0x1076051841c9ea3 0x2e4a7abcd4d10e1)) (q (w 0x17fc7188e5312ce 0x2e4e41089a70482 0x17c42f581e71941 0x2f865f08bd89943) (w 0xc0a7adc69b175d 0xa42354f5f9dc2 0x11ae1ec8f3a8053 0x369279dc52b072a))) (q (q (w 0x3d963488da58d06 0x1da279dc0311e75 0x264c2a2850301fa 0x37645bb87698fe2) (w 0x2a342b5884710a6 0x40c48088dd1206 0x6b47b34f6b8a16 0x1b4c7b6c23d1e9a)) (q (w 0x2e4c54d89650a02 0x1a944d387f11412 0x2a345d788470d46 0x3dd628583f10ad6) (w 0x3dd44ad8f5709cd 0x23ba7abc3f10a56 0x15ac7ab88ed1eb6 0x3d5e295850b1ed6)))))) (q (q (q (q (q (w 0x231c7b5c05f1c7d 0x27744f488fb14da 0x2ad44d888f3077e 0x240c54686091092) (w 0x14a4295890111ee 0x1a947b6835c9eeb 0x37f434486d30d46 0x2e4c7b6c9651546)) (q (w 0x211c4d387f11412 0x15ac1f8850b151a 0x3747b58b54951b 0x3dd454689549ed7) (w 0x2a36295813d1eae 0x22fc460856b1eb5 0x3cec5468f57915e 0x2484295850b0062))) (q (q (w 0x242c5e388c2951b 0x15cc46788e51ed6 0x24fc5b58bd91a9a 0x269c50489931e76) (w 0x182434a884710a6 0x246c49e892907e2 0x14a454688f9116e 0xc4081813d0a56)) (q (w 0x203c60648c38a16 0x214435186a51326 0xfc43488baf10a6 0x2a364dc88389217) (w 0x3cc2606c1991cbd 0x1a8c352835d09a6 0x38c434486d30b0e 0x397e50489a70da2)))) (q (q (q (w 0x3cee18c81a10871 0x269c3f88a091ed9 0x3ca464e8f5b908e 0x223c44d83f10ad6) (w 0x247e2858895123e 0x14f448183c11345 0x3d542c489d111ba 0x23cc4c9879f101e)) (q (w 0x3ca455a885310a2 0x240447b856b0c12 0x3d9c3694ab5834a 0x1a943f88a090a02) (w 0x3ca45d788470d46 0x24c42b5890a993b 0x15ac1f88c9c9217 0x242c28581a512aa))) (q (q (w 0x230c48f8ab5034a 0xc4285852b0a52 0x3af41718d0e9217 0xd744b2843907fe) (w 0x269c3f88993101e 0x1a14423885310a2 0xfc40d28baf0d22 0x22fc21cc8b50ad6)) (q (w 0xc448f890b115e 0x14ac29488c30a16 0x247e2a38d0e9217 0x397c07d835d05e2) (w 0x140c55186890da6 0xffc50487f1134e 0x1e7c6ca4ab58ad6 0x142c304869510a6))))) (q (q (q (q (w 0xf046d84c9d9246 0x1c2464e88e1112e 0xfec2018401120e 0x214440783ff156a) (w 0x18242b58695108e 0x22cc44c89231232 0x142c018890b11ea 0xffe294852b1186)) (q (w 0x3ec1ae82f11e99 0x269c28186890da6 0x211c5c98a090fe2 0x23e4304869507e2) (w 0x242e32c8a2c912f 0xf5c48589911345 0x23941f88bd9119e 0x214c4c9879f1eaa))) (q (q (w 0x246c49e850b0d2a 0x10cc25c8f189217 0x1a6c55b86cf16ee 0x225c2b8890b127e) (w 0x2e4c4c989b11e76 0x211c42988491412 0x24a41f886090d2a 0x22dc48d889d127a)) (q (w 0x14ac29483ff11f2 0xffe018850b1186 0x38fa44bc2f106b9 0x23c04348c39506) (w 0x86610c8a889217 0x2daa48cc2411779 0x246e1f88d4d10e2 0x1a9c6f189f50da1)))) (q (q (q (w 0x28b61c488ee93eb 0x1fa2544c1850271 0x19545fd4ab58f52 0x2ef63068ca117f2) (w 0x3da264ec6050d1d 0x1d1447988951d86 0x24044eb88530116 0x2e4c423408b8d5a)) (q (w 0x275a5c9c3f11b16 0x22c246c3f1091a 0x3dbc46b4db18062 0xfc45f08db1114a) (w 0x36c6018808b065e 0x1a3c4a78d95006d 0x9044bb8b2f04ce 0x204c42988710f72))) (q (q (w 0x6946a6843516ae 0x22c1f883411b62 0x10e444740378062 0x22e28789530c1e) (w 0x223c21cc1a51679 0x17d40458f5f1ede 0x176c33688bb0bde 0x1404369823708da)) (q (w 0x269c3f88a091536 0x143c4eb8d27108e 0x22bc45f83f10ad6 0xde01883ff006e) (w 0x2ddc423876910a5 0x376420a856b13ae 0x40c480890312c2 0x256c2b5891a8117))))))) (q (q (q (q (q (q (w 0x3d5a045c08b091a 0x22c246c8bf0a1e 0x32ca01bc031006e 0x2a32045c0e11186) (w 0x3b0a3b4c1a50a92 0x3a2c4d188c71ee2 0x3b0a461c3c10d5a 0x114c7b384f9034a)) (q (w 0x37f468c86a30d4a 0x15ac4b086d31c56 0x282442483a10fe2 0x246e30289d7108e) (w 0x7a444a8bf51ab5 0x2c942c4494f8756 0x246c1f1894f034a 0xf041a988c311f6))) (q (q (w 0x264c4078c0911e6 0x211c42988511412 0x24044b086ad13ae 0x237407080310ad6) (w 0xdc1ff8031115e 0x15ac2878f5a9187 0x162248dc3f113ae 0x246a4a7c56b0a1e)) (q (w 0x254e461891b9726 0x22e5ec808b11ad 0x1f7c41e84d70e1d 0x3ec11e87df8cea) (w 0x18a4352835f06ba 0x2a8c36986890b16 0x268c504853d1322 0x1edc3df89a7101e)))) (q (q (q (w 0x244c2b583f10116 0x3c9423588a5034a 0x22944f589110116 0x254c476856b08d6) (w 0x22e46183f1006e 0x20f617885db0fbd 0x259428086d30b1a 0x1fc4504880f06ba)) (q (w 0x1a1435186a5134e 0x275c5d7884710a2 0x694287856b07e2 0x22fc456846b111e) (w 0x22e01b88c30116 0x11ae78b83bf1455 0x11ac47d8a6d1cc9 0x139c78b83bf06a6))) (q (q (w 0x212444a8a091362 0x3843488ca9108e 0x23744b0869b0ad6 0x143c5d7446b9206) (w 0x230e477869b0ad6 0x38fa235c91b08d5 0x235c489cd631d0e 0x229248dc3f117b2)) (q (w 0x21c44c9891b1896 0x256c47683f109ce 0x22c246846b1202 0x293201bc031006e) (w 0xc447f408b8c32 0x2be45f088d488d7 0x2ef2246c32f07e2 0x7bc7708ac508e6))))) (q (q (q (q (w 0x15ac7188a3d11a6 0x224463f81a50f6e 0x246e19783f117c2 0x254e1d58a890761) (w 0x254a3cbc7970d8d 0x1e5a06cc3c501b2 0x254c15087979322 0x1236246891b078a)) (q (w 0xfc46a688711811 0xc4235848d1222 0xe24475448d806e 0x25961c488929237) (w 0x123601b848d1235 0x162a48dc4c9010d 0x267c3f0854709ae 0x26540ed801b133a))) (q (q (w 0x1a8c35282f1165e 0x2a8c36980f901f6 0x28244bb880f1996 0x1edc3dc87bf134e) (w 0x162e0d28c4b16ae 0x3b72246c48d1179 0x128c47d89eb8c52 0x151429f8e3709f2)) (q (w 0x1ad435983190a7a 0x26c421980fd190e 0x21c443588db1326 0x240c34d84e70ad6) (w 0x10cc6a584349513 0x4cc2508292951b 0x2c9654689568943 0xd1c4ca82030325)))) (q (q (q (w 0x2a6c11c8193865e 0x1ee44d389771996 0x40c5448b250f6e 0x4f424683ff0062) (w 0xfc447f4a8981ba 0x2a260188a89164b 0x2e4e48184151129 0x2a366258a8d114d)) (q (w 0x107c5d7c6f5145d 0x8e45c78b530326 0x25dc6658a9b19f2 0x2a343db87b9134e) (w 0x2e4c01b83ff0206 0xfc4018848d1512 0x12340188a891726 0x107e1c488dc8327))) (q (q (w 0x18fc0168d550d61 0xec455383a905aa 0x3b5c03e84a70542 0xf0c06e8ef90012) (w 0x139c43589b100be 0x2a2634d8389118a 0xe8c1d280f90941 0x1eac3d88239006a)) (q (w 0x21c44fa87551482 0xfc475c856b0e56 0x3f418c8389066e 0x2a244888c390866) (w 0x28b434d813d17b2 0x64c018841f07e2 0xffe1ff8037091a 0x1edc250ca0909cd)))))) (q (q (q (q (q (w 0x107c1f88a2d07fe 0x64c24680370062 0xfc4625896487ff 0x28242738a2c883f) (w 0x23fc1f8841f0f6e 0xdc018819307fe 0x3e47a34193891a 0x332c54d899503b6)) (q (w 0x22b41ffc32f068e 0x21c43cf87ab0712 0xdc081813d09ce 0x22bc1f8848d1182) (w 0x223a01bc0310326 0x123446080370ed2 0xc40c988af07e2 0x26b45c740379242))) (q (q (w 0x15242878b768327 0x12365278ae0883f 0x24ea0c9c1931b15 0x264c5ec4037806e) (w 0xd1a4b2c68f10a6 0x39124fac81503ee 0x93c2f8431f863e 0x2a261108286945b)) (q (w 0x219e4cb88671811 0x34c25882b500e1 0x1c8409a814b029a 0x39b439787290eb2) (w 0xad62c78da1014e 0x312c59780bb1da5 0x264c3cf8a9b1996 0x2b6c4238853134e)))) (q (q (q (w 0x2a361f8832f0d22 0x11ac285810312aa 0x14402b891a954f 0x634092812302ba) (w 0x264c3d88435074a 0x24443538c0910e2 0x356c7b789a3078e 0x1ab44528ec101ba)) (q (w 0x1634351883c80af 0x2a8c6fe86d312c6 0x1efc3f88a09101e 0x6946258b570f6e) (w 0x2ad407d80ed00ae 0xdc0818a8d0ad6 0x2a9c235832f07e2 0x219a41ec50f00af))) (q (q (w 0xf1c4a389110416 0x3dbc4d1846111ae 0x1ab44528ec11ab6 0x15ac28689310b16) (w 0xfc45538057107a 0x23ac01b839108d6 0x2ada02bc037070a 0x26c4235cca71e92)) (q (w 0x14fc42388491412 0x1a442b58e230a8a 0x240c480869b16ee 0x237446188ec8b17) (w 0x24044b0858a907b 0x40c2878a8c8b17 0x1e7c3d583fe914b 0x256c3b484e710e2))))) (q (q (q (q (w 0x40c2c583f1114a 0xe4402b8031107a 0xc601b8385006e 0x2b9c16b83270109) (w 0xde32c83c50542 0x2732018c0311241 0xc449d40579cb2 0x2162e984768063)) (q (w 0x84e109824f050d 0x3e021ffc6491a39 0x264c3cf843b1b2a 0x28c1718eaa8b17) (w 0x20f621984350fca 0x35aa452c3170e09 0x185451648c38086 0xc601889589237))) (q (q (w 0x287a4b0c9e91589 0x181418149a38622 0x2ec41e4a2d840a 0x318a41ec01b0fd2) (w 0x17c004805108d2 0x27343248e1680a3 0x33545108d46951b 0x12cc25c85c29443)) (q (w 0x1a942b486d0954f 0x15bc338872e95cf 0x1c1c35186d10d9e 0x19c6573854f0ffe) (w 0x1c1e04f80111a6d 0x1ffe3db8a090d11 0x23525c9c6610d8d 0xa8416b4c639e2a)))) (q (q (q (w 0x1342184c7f8cb2 0x116a654c31303fa 0x19c42c44d198f8e 0x203c3db8a091d7a) (w 0x3dc55a46718f7e 0x8140fe84a29a4f 0x1b342bf80a89a97 0x15146bf862b00e6)) (q (w 0x28244d888391a9e 0x1edc3dc87bd15a2 0x34463d8319007e 0x34f41a687251826) (w 0x452039c69b0356 0x35fc56440a98142 0x1ef632d86c68aff 0x3c02564c2ef0bbd))) (q (q (w 0x1fbe3878bed0fde 0x345a5f6c3131791 0x158c3de4d17801a 0x356e14482ba8f7b) (w 0x9e26d8c4af0b1d 0x1a226ecc0450c12 0xdb44604dfd93e6 0x8742e54e179206)) (q (w 0x378c61986ce9c47 0x1caa619c9a71412 0x17ec6034e2b834e 0x25c445f4e318b4e) (w 0x39663238b9c9c8b 0x397e2fe8601117d 0x121a21bc317086d 0x10da732c0a7013e)))))))) (q (q (q (q (q (q (q (w 0x26bc46a44378342 0x39b614d832c935f 0x2f8e5f18e3f16a9 0x91a755c04504ed) (w 0x17c7144eb983c6 0x3b064888e298786 0x319a5f1c05f17c5 0x8ac5aa4c67832a)) (q (w 0x191c3208c8e9d87 0x217c40d85be991f 0x1a6c3cc86b50d0e 0x321c2b987089da7) (w 0x28244c98b6b18f6 0x1e82780c85910ca 0x5dc5ef4f258ab6 0x39e436886cf0632))) (q (q (w 0x269c54d823d07e2 0x129a54dccf90f2a 0x19843624e798c72 0xf147918c550aae) (w 0x38ae0ca8e2a98ab 0x45279dc3d90889 0xce41af4c1f983e 0x3d1e0ce8b3c8673)) (q (w 0x37c20d0c1a10875 0xcd41a44df18272 0xbf617e8e9c9e93 0x3b12014c4c90051) (w 0xf4432e44c98b66 0x8661de82188cbb 0x246263fc3c518fd 0xf1c78a49198bf6)))) (q (q (q (w 0x345e04c8d169d3b 0x318a01bc4a5006d 0x17ec3b34c63878e 0x1fce29f87f28ecf) (w 0xad26b4c5111ad1 0x1a8472d42b585ca 0x15fe187857e9cb7 0x29fa493c50d124d)) (q (w 0x25cc0b24ec58c22 0x282465e8b2a9e2b 0x87c5aa4cbd934e 0x3d5612983689e9b) (w 0x1ad269ac5fb1a69 0x17ec2d385bf103a 0x3d5e25c875a903b 0x11027adc6650c79))) (q (q (w 0x14dc50f4f5f8626 0x3da61c488869ecf 0x26c46a18cd51cf9 0x39f6438886b1326) (w 0x2fbe336823717dd 0x97a7b5c4f50b99 0xa9c65d863d060a 0x3da67b48954860b)) (q (w 0x350a7b6c17d01fd 0x19bc6968b43161e 0x2c3e23788270fe6 0x2c3c3378545124d) (w 0xfcc300846f104e 0x2c3e31f808a924f 0x2c12286c50d124d 0x11cc2f549278dea))))) (q (q (q (q (w 0x3dc64fd86be9edf 0x3dd661487bd094d 0x2b0c0044f79878e 0x2adc0f78df29efb) (w 0x37ce3ca8859165e 0x1fa27bfc5310061 0x21c44d38dc71536 0x33e46a6879510ca)) (q (w 0x228a54dc69b07e2 0x14f42aa86b506ce 0x3e061be88fe86cf 0x221c47588bd1aba) (w 0x2a6c7c04f839ed2 0x221c7c188bd11d6 0x221c1c889451ed2 0x3e1667788fe9f03))) (q (q (w 0x3e127c3c6a71281 0x23ac1be88bd164a 0x3d427c2cf69110e 0x1a46c780fb08ae) (w 0x1e2c4cc88d50fd2 0x39fc31f83c5134e 0x228c3ca879b125e 0x33e467a898b0d86)) (q (w 0x154c53d83f1065e 0x255c47f894d0dda 0x1b242168031040a 0x230e01e88c29ea3) (w 0x9e418983190e21 0x39fc4a085a91186 0x8e405f816f125e 0x1f943f48bc719ea)))) (q (q (q (w 0x255c47f894d0dda 0xe944d3879b0e2a 0x265c3ca87ad0746 0x3c5c3538331040a) (w 0x10b40188f511222 0x63462c47118d92 0x1c4445e4c598f2a 0x23ac7c08f8506fa)) (q (w 0x221c1c88f69110e 0x273c61f898a8e23 0x1c444a24f51865e 0x208e41186ce8e23) (w 0x25dc2f08687068d 0x9cc3bb87791042 0x129a7c0c31303fa 0x13e406f8009032e))) (q (q (w 0x1a6c1b34f859dba 0x3e0e7c1895686cf 0x3d427c4c6ed185d 0xfc45c787a312ee) (w 0xdf445e85b311fe 0x10b40188f830dda 0x221c38888eb0d92 0x2c3c55b4f519ed2)) (q (w 0x2f944328473161f 0x183434d83f11a9a 0x23ac4a6895711fe 0x3e2e517894c9f07) (w 0xc47bf8f830dda 0x1b3a7c1c42d0d92 0x282423987e517de 0x1a6c6f98be5134e)))))) (q (q (q (q (q (w 0x28bc30686ed1182 0x3e0c45788bb07e2 0x23ac0188f5106fa 0x1b247b488871efe) (w 0x221c1c88711085a 0x1c460fb898c8063 0x261c3dd8bd90945 0x12e431587e11b2a)) (q (w 0x2adc35a8d510d9e 0x1a6c3a2886510e2 0x2fbe06f84f897cb 0x2fba0d0c3190341) (w 0x32ec76e4bef88d2 0x3da606f8ef49ea3 0xd8a7bfc03112a9 0x3dc4d38cbd1e9e))) (q (q (w 0x32663248c989e9f 0x35a61f880f71ad1 0x2c543678569191d 0x1a6c73e8d2b1a3a) (w 0xd12647c3f10356 0xd1630384550c8e 0x37fc3f885710a01 0x20e4199833510b2)) (q (w 0x181c1028ed30f32 0x34f46098b6a9cfb 0x264c3cf886d18f6 0x14dc28087fb13e2) (w 0x19042378e7d0a9a 0xd140228d4110ba 0x321c64649f1840a 0x144c9877f0eea)))) (q (q (q (w 0xccc19a845710ca 0x8143cc8ed31072 0x357454d40058c0e 0x45411d8c1c9537) (w 0x264c38c8b291ea6 0x115c42c88651042 0x11434d881d1072 0x2daa40ec19d0a2a)) (q (w 0x17743378b9d1a5a 0x32e260ec8211412 0x330408a82750476 0x152c60e87490eee) (w 0xc4418c881d0a86 0x17ec2d3819d162a 0x20762378515008a 0x34b260ec5370a01))) (q (q (w 0xdc44754c8d8c8e 0x14362868e889abb 0x2ca273ec37111c9 0x219441089931822) (w 0x3c42824c1190b2 0x191c3f08265133a 0x1acc6e38d510b72 0x7d4103819d1822)) (q (w 0x207434d846f0a2a 0x3a1c71f89dc84cb 0x231c48988948b73 0x34d413287f711ba) (w 0x2daa132cf7f0d36 0x207663d8c871cb2 0x1edc43686b31b8e 0x1e8c4d387a51362))))) (q (q (q (q (w 0x23dc1f880f71ca6 0x3dfc34d8d5d04ca 0x30465fa84f884cb 0xfc407b851515d5) (w 0x1140ce8e3f91fe 0x31e401481649cb3 0x15540c68f5f09f2 0x228c71f83f101ce)) (q (w 0x148c02288ff11d6 0x323c49d4e3f9cb2 0x323e022860711fe 0x39c5aa8f171a55) (w 0x23e444a88c70ad6 0x31d44ee4ed391ba 0x3b4c6b488e5113a 0x38fc64781ef0402))) (q (q (w 0x3574022869b1cb2 0x99649782651efe 0x22f263ac37b1179 0xfc43b44c8f870e) (w 0xfc407b8d048ed3 0x38fe46e88e51a0b 0x22bc72cc56b1d31 0x9944b74e99916e)) (q (w 0x1634406848684cb 0x159c29f87f4901b 0x25be4f98d0a8feb 0x9964ab82651289) (w 0x36124f9c3131629 0x25326b4cd690f52 0x228a6c2c51513e2 0x235428a8d411df2)))) (q (q (q (w 0x8141f183eb1222 0x11434d8f370a46 0x13421a4ed39efe 0x3612026c19d019e) (w 0x3c526c2cf7f0afa 0x1d8c00480e500fa 0x1d0a78ac3c300be 0x16a42d587951cc6)) (q (w 0x25044cb8195034e 0x3c5448883311e82 0xd9c46a88a3000a 0x3b4c0268d850ba6) (w 0x3dfc1a28f37008a 0x99410283550d36 0x354469643678afa 0x39ec3a2831910ca))) (q (q (w 0xd9e1b3892e9b0b 0x27c628a89f11271 0x398e03989bd1c6d 0x556039864102a9) (w 0xfcc1fa8345143e 0x1140d58b150632 0x284c29f8607040a 0x1a6c4f881ab0ad6)) (q (w 0x11410285151a82 0x8140aa8d2c93e3 0x15ac509853f02ab 0x24ec0d58b150632) (w 0x350430383450d36 0x3dfc02282050a2a 0x26fc69d87b89da7 0x1a6c7bf8ed31276))))))) (q (q (q (q (q (q (w 0x3f47314ed3840a 0x1ee46958c7b190e 0x24a469d856b082a 0x3dfc10283671da6) (w 0x1de21b3c2650d36 0x2c5413c8c671a7e 0x20543dd8f529a7f 0x34f43844e638e9a)) (q (w 0x15cc339831912ee 0x28f45068b150f72 0x352a2b9c69b086a 0x121c337857109aa) (w 0x1b446f78d37156e 0x25dc4d887af0d9e 0x1ee43dd80f51412 0x11421a8aeb0f6e))) (q (q (w 0x18040f982030a2a 0x11aa07ac69b08de 0x1e544c38a0910be 0x251226ac56b0d36) (w 0x35c447f436786ce 0x23da506cb250afa 0x14fc26a4ed39536 0x23e42e98073000a)) (q (w 0x35041a283f113e2 0x1602282050a2a 0x27c67448d7111f1 0x167698a0d000a) (w 0x23ec71e8e891ae1 0x3dfc3648367000a 0x155478a400584ca 0x1b321b3c8d51146)))) (q (q (q (w 0x371c3238675173a 0x261c504885f156e 0x23469e883b0f2a 0xfcc1fa869b1826) (w 0x25064a08910973b 0x34b2002c00518e9 0x16343378d7189b2 0x209c3f988091d7a)) (q (w 0x1a6c0d58d3b0ad6 0x298a2fcc5f908de 0x1a6c69d856b09b2 0x3245a64a63834e) (w 0x34b440a899d0082 0x107469b4d2d8fc2 0x218c568879f101e 0x34b46e3864110ca))) (q (q (w 0x298c2fc8b9c95a3 0x83c0fd8ad08bf3 0x284c2a2853f0bf2 0xfcc47c81ab0ad6) (w 0x145434d83f107ea 0x396449445f993e2 0x1450685f911ee 0x442002c2651efe)) (q (w 0x10744ba42658e92 0x1600289448bf3 0x2194384879f1a79 0x5924f8ca6d062e) (w 0x144ab4a6381ca 0x2b463db8434800b 0x398a5cec0cf1089 0x35045a681170406))))) (q (q (q (q (w 0x1012696c19d019e 0x101669e8d830192 0x264c3cf8c7b1826 0x2b460ce8ad09cb3) (w 0x398e4a687f711fd 0x3c5645e8ed3925e 0x3cde1168f6b1d15 0x2824367866d1edd)) (q (w 0xfc418984330f6e 0x3cdc34d88ff11aa 0x23ac78a88bd0c1a 0x3c560028f7f1aba) (w 0x3cde47f87f7125d 0x309446a8e611145 0x23fc61987b717b2 0xfac34d8ed30c1a))) (q (q (w 0x24446ae8393117a 0x3dfc081842d1e2a 0x34fa6aec96d000a 0x7f41898f81047e) (w 0x14542378d2d06ce 0x253449780450c02 0x373269fcf7f117a 0xe4c3648d3f08e6)) (q (w 0x147bf8103085a 0x4ca69fcd5d0682 0x1e7c1d289bb0192 0x121c3e887db0f5a) (w 0x15942b887d309a2 0x4ce28a83310d36 0x1cec4dd81050a0d 0x2dac438886f0f3e)))) (q (q (q (w 0x63471587550266 0xfac64384351876 0x3d5a099c515008a 0x299c0b9853b0192) (w 0xe945b589bb156e 0x1eb450489771362 0xfac34d87b70f72 0x11bc09941738662)) (q (w 0x2f9445181730c02 0x16cc45e894d125e 0x306a099c52307d6 0x2fea39dc19d019e) (w 0x18345fc865719be 0x22f479988d508e6 0x34fc48886c90266 0x4ce6ae80051efe))) (q (q (w 0x23fa3e8c37b1649 0x1c6c6f947d386f6 0x186c3e887d3065e 0x140998d5d1efe) (w 0x1c6e48d80088267 0x35c248dcd010e91 0x1fd4406866f09a6 0x18042b5846f104e)) (q (w 0x238c45688e9008a 0x142c73e81ab06e2 0x1edc2508e7c964b 0x3a2473e44a1886a) (w 0x34a2592cb2517cb 0x1a6c2b58ca7100e 0x2c00448079cfa 0x1364609873f01ae)))))) (q (q (q (q (q (w 0x375c08a858d0176 0x21c44378719101e 0x22b4022856b194e 0x39f40d5837111c6) (w 0x2f94285869b100e 0x183478f85eb0cda 0x34b206bc473164a 0x24a445b873f808a)) (q (w 0x16b42ee48079a46 0x30742a68b258c56 0x121455b8839096a 0x1f6c3fd882910ca) (w 0x3964022860108de 0x11aa3edc9291272 0x3964286886510e2 0x14fc2a2856b0d36))) (q (q (w 0x1a6c0d5856b1426 0x6bc528807288d7 0x2adc653866f1a96 0x24b472c886510e2) (w 0x284c2a2853f08d6 0x16cc3ed81ab0ad6 0x120a0d7c8070d36 0x1c643d78dd308ba)) (q (w 0x13642c688131016 0x1f8450f87c70082 0x1cd46bf85f88083 0x21bc4c989b1101e) (w 0x19bc366887110d6 0x284c3f985450082 0x1060d5856b08de 0x6bc45a88b71176)))) (q (q (q (w 0xfcc1fa869b0b66 0x11cc3648dcc835f 0x15ca235c50b035e 0x3d6300804501ea) (w 0x121c55b84b509bd 0x261c39c885f090a 0x1ca43f584050f3a 0x69c0ca804518ce)) (q (w 0x19cc11f88228907 0x11bc30080f50906 0x3a2434d89291272 0x120e74488b681eb) (w 0x321c21a840518cd 0x1b3c43889930f3e 0x3d430685eb0cda 0x1a6c06b846b0906))) (q (q (w 0x300206bc4730a16 0x203441384d309b2 0x15ac23786010fea 0x18346508a1a88d7) (w 0x6ac23588fd0a1b 0x22bc47b88f9008a 0x11cc1f883f507e6 0x1fdc49c45738a16)) (q (w 0x17e6744892911f2 0x15cc68f80d70ae6 0x35c286850b0206 0x4cc0028f7f08e6) (w 0x23a4022846a81af 0x39f40d5837111c6 0x144425083f307ea 0x24a2250ce7d0356))))) (q (q (q (q (w 0x3d2286c5150a22 0x22f428684a1035e 0x3d6364842d175e 0x23f402281ab08d5) (w 0xfcc45788f711f2 0x6be28683f107ea 0x40c0d785f91a3d 0x1b242168baf0a1a)) (q (w 0x1cec0b940f581ea 0x3dfc06b80f482e7 0x239206bc133000a 0x3d647c8d73070e) (w 0xfc42b5896f1545 0x1020d7c69b11ba 0x1c6c47e40418d36 0xfcc47b8ac30082))) (q (q (w 0x9842d983f107ea 0x10674484730c36 0x3d40208387035d 0x4cc06b837b0a1a) (w 0x164ab80051efe 0x10639487eb09bd 0x319a06bc20113e5 0x264c3cf843b1a7a)) (q (w 0x29b4105886513e2 0x35ba07ac3f307ea 0x216418789f11412 0x4ce536820b0882) (w 0x3b32002c00512a9 0x20e46128b6b0a76 0x21b41d28dc7156e 0x1e943b589b10f6e)))) (q (q (q (w 0xfac34d87a3134e 0x110619b8b2b035f 0x11ae1df89e913b9 0xef40748bb10011) (w 0x19143f344a19d16 0x1c3455b84df8c9a 0xcd42b880d11362 0x236c06087b90666)) (q (w 0x137a060cbd917c2 0x35f469e45718a7e 0x14dc78c45738e12 0x17e655b88390972) (w 0xfc4339c37111fd 0x3c940ce88928e37 0x181c02286ed01ae 0x1ebe45688e711ca))) (q (q (w 0x6740678c1518e9 0x130c04784e88fb7 0x6342cf85a50af6 0x227c447804501ae) (w 0x262c34c85f50fb6 0x1bb429185531e4a 0x33341b444e98d92 0xeac0c18e430fb7)) (q (w 0x15841e38a870d8e 0x11460180d68fe7 0x13a449b88b70c0e 0xabc38d87f30f5e) (w 0x35a274c10307c6 0x22b44738607008a 0x2c54303889e8f5f 0x1fd602283131a82))))))))) (q (q (q (q (q (q (q (q (w 0x322423f86430b81 0x16346e08f1d01e2 0x203c4cc81111d7a 0xec3ce879b0ea2) (w 0x39ec6a0834d062e 0x1fd445c888f019e 0x6ac2b587af1702 0x1fcc1f983f509d2)) (q (w 0xf8c157871b0a2a 0x39ec44d403b8206 0x238c1898b910fe6 0xf8c081803b116a) (w 0x111201dc2af0e36 0x6ac44a88f9078e 0x11428a80d71a82 0x23dc46e820b0c0e))) (q (q (w 0xfc401d88fb115e 0x364448403b8e36 0x22ac3768c5481af 0x3a743f940d9916e) (w 0x36439f80d6888b 0x1cfc45140d78a2a 0x318c06b88bd0a36 0x1c6c01d892f11d6)) (q (w 0x146c6a0403b87c6 0x35e49d827d1146 0xea06cc3c511a9 0x33c60a403b8fa2) (w 0x13a63768f0488ff 0x11bc067891b022d 0x228c49d80450ad6 0x373445e892f129a)))) (q (q (q (w 0x300c28684730d92 0x23ac081844509d2 0x23fc1f1803b0e36 0x141f5891107e2) (w 0xee1f887d31efe 0x22f402280f71ad1 0xdc447f850d1276 0x1c6e49783c119c2)) (q (w 0x1cfe0ce80cf1951 0x22f447588a311aa 0x1bb467083c51e4a 0x1f4653588d48f5f) (w 0x35c46d8561078e 0x23ac49d80450ad6 0x1c6c3d7892f117a 0x312c3ff8cfa81af))) (q (q (w 0x2c9a38dc56b019e 0x67457547af819e 0x11447f88a301ee 0xd23e9c3710a2a) (w 0x309407b87b7134e 0xdc43e9888f115e 0x2ff447f47d39e76 0xcdc59547f39276)) (q (w 0x1fce1b887f28feb 0x2d8460447d38fa6 0x1f4c49747fb8356 0x3d0462c89968fa7) (w 0x1bb435388eb04fa 0x1ffe3e985530a46 0x24ec13e81ab1e81 0x1f4e3e987ff11d6))))) (q (q (q (q (w 0x1df43ffc205132d 0x24423bec2050c0e 0x147bf80d70fa6 0x2ef473140d78076) (w 0x24bc23986c906e2 0x228c39f84c88fa7 0x3c944c586ad11d6 0x30a4253473f8dda)) (q (w 0x202e2b08f78900f 0x285402684d90ce1 0x3afa26cc1ab190a 0x136446a8e05009a) (w 0x34b475f44d98d5a 0x13640fe88d51c0a 0x1434475893b0ad6 0x1f4c49780450e7e))) (q (q (w 0x1fec49d44d9917a 0x35c26c891109d2 0x35e01d80051efe 0x288a1d8c6390761) (w 0x244226cc19d019e 0xe1c06b44e98fe6 0x1edc58688a28ce3 0x3dc26c473f934e)) (q (w 0x24bc47588a30a2a 0xdec3768f2511fe 0x1b446648eb68fa7 0x269c3d287b710da) (w 0x23fc37687f50d4e 0x1a623f9c5530a46 0x1fcc488480d8c2a 0x147bf837b0fa6)))) (q (q (q (w 0x1633880d70076 0x23fc49d8d2711d5 0x22523e9c50d06f6 0x1c6e46e88f90e36) (w 0x3dc69384d91139 0x143e944d98e36 0x19c406b803b1efe 0x25c44ed400592aa)) (q (w 0x2cac6fe8d0a8077 0xfac3fd40d78f52 0xefc1de88908ce3 0x224c1e188c48e37) (w 0xffc339471b8e36 0x67446a8957128a 0xefc45183bd1efe 0x25147af88bc87ff))) (q (q (w 0x24441f5838712ae 0xa4c62d47a987fe 0x7d622d85bf03ea 0x330406684fb021d) (w 0x169c36881f50072 0x11e44a68e831bde 0x251435383eb000a 0x1edc50487ad033a)) (q (w 0x1eec3a687b90742 0xe645e8f7f184a 0x184c1b88c3311fd 0x1fd447f41f58d4e) (w 0x1f140fa803906f6 0x1f9c37e87e10f0a 0x371c3598d510c8e 0x1edc3dc89a71362)))))) (q (q (q (q (q (w 0x255c63c8945184a 0x24441f586a70f52 0xe67bf800507fe 0xd3c0fac619136d) (w 0x23ac01cc0050072 0x23540ce89aa87ff 0x253445e88ff1146 0x3cec1e083d71222)) (q (w 0x33d47bf838706e2 0x23ac00283ff0dda 0x1d363238d8487ff 0x21941b38ab71b8e) (w 0x2a6c47f8e5901ea 0x13409983668f53 0x4ce54d88ff0f52 0x2adc6e385391bc1))) (q (q (w 0x1c3c3d6885f074a 0x321c61d8795130e 0x5cc3ff879918f6 0x24441f583678662) (w 0x251413e869b0266 0xffc1a08957117a 0x101478047a99efe 0x2c3c432879f1cb2)) (q (w 0x143d48957117a 0x3a3a3d4cf7f07fe 0x28347bf47c58f3e 0x255c3d4837b07fe) (w 0x1f4e30f86988f53 0x228c40f80cf1b69 0x244431f83c7181e 0x25342d38f871316)))) (q (q (q (w 0xd0413e88bd128a 0x1bb459083ff1efe 0x1f4c002852d0f52 0x1429687a90dda) (w 0xffe00287a91f12 0xd23d4c61919cd 0xef44888337035e 0x3dc1f88f5f119e)) (q (w 0x6be7bf893711f2 0x326446387691121 0x38f474447698d36 0xef43b447d38d92) (w 0x19c44884769877e 0x6bc3e987690fe7 0x1c6a0d7cf7f1d32 0x19c428889111a46))) (q (q (w 0x22b44728c991efe 0x3414481476991ce 0xffc1b881ae8ff7 0x3dfc1ff869b0ed2) (w 0x24fc1b887fa835f 0x3dfc1ff81af11de 0x371c3a6889c835f 0x233c43283c3156e)) (q (w 0xfac07a8e591222 0x24423a6c2051efe 0x233c44e83c306ce 0x8143a680c1009a) (w 0x1a6c7bf88b7126e 0x5543dc8d42809b 0x2284060c5fb1a76 0x234a0aac2050d36))))) (q (q (q (q (w 0x32640aa83c30182 0x1ca060c2050d36 0x14fc2a28d2309aa 0x1a6c0d5856b1426) (w 0x174c06041558a22 0x151429f8e8902aa 0x14442b58d231426 0x1a6c1028f411222)) (q (w 0x3212060cf7f0356 0x2344039815594a2 0x3a2448883c31dc2 0x3045a984150ce2) (w 0x1ce7bf804d0356 0x348c45583c3111d 0x19c428880f51222 0x13403988b90906))) (q (q (w 0x33c5d6404d9efe 0xffc026407396b6 0x1a1460c404d835e 0x1edc3dc8977068e) (w 0x245a060c56b190a 0x6be387858d1d7a 0xd9e3a2803f1026 0x24ea026c04d12ad)) (q (w 0x341447f441587fe 0x135629389268907 0xffc00286c9085a 0x35cc47c404d809a) (w 0x231c1e18f168e9b 0x3a2479e80f5112a 0x1f4c288856b1a0a 0xe471f874d0356)))) (q (q (q (w 0x1341bd8f7f07fe 0x3af420e8b1c8073 0xfcc288856b0b1a 0x203c21a843b01fa) (w 0x219443181ab1326 0xe1c71f8b0f0e9a 0x3dfc1ff84790072 0xe6002804d06f6)) (q (w 0xe449f837b0ff5 0xe61ff8f7f009a 0xffc7bf83c109d1 0x3d6475804d8072) (w 0xf1c46a847f1145 0x3dfc0d587f3078a 0x3d420a8039117a 0x1a6435e808a81eb))) (q (q (w 0x11fe1bd80f4882b 0x33c46783db1139 0x13a659789950416 0x1056293861f0829) (w 0x3dc274883f0fd1 0x13a647c893707e2 0x1d544b18135028d 0x1c5c407800100d6)) (q (w 0x27c3ce804b0e56 0x33c6a08e7b069a 0x225410583f507e6 0xf141e388c709b2) (w 0x1444682891111f6 0x105427481ab0ce2 0x98423f804d1c7e 0x1423c8f7f01ea))))))) (q (q (q (q (q (q (w 0x1cfa000c03907fe 0x3dc46a836317c6 0x251469a824107e2 0xe634d894d11fe) (w 0x3c5c47f84411289 0x15f47bf80391222 0x17201cc957117a 0x12540588a2b01d2)) (q (w 0x12e30c84610936 0xdc429384770072 0x3dfc08180050002 0xd8c6a88f308073) (w 0x19044d38cbd1362 0x34743db87b90c8e 0xfc407b819d086a 0x1342dc88a2809b))) (q (q (w 0x25141f88f5f11aa 0x174c7bf800111fe 0xe41b888bd12ae 0xe6002803912c2) (w 0x2254026c3e31df1 0x348c69588c71222 0x14442b58c990ce2 0x3d634d8f7f11f2)) (q (w 0x21b46e3881d156d 0x269c3d289b10f6e 0x341449c8e530f46 0x3dfc07a83f101ee) (w 0x3d43e9893681eb 0x24fa07acf7f1d32 0x12c7bf80f50ff6 0x3dfc000810308ee)))) (q (q (q (w 0x14293803906e2 0x3d637a8cf48097 0x1b2421680390096 0x4cc4a04039800a) (w 0x25344a2827d0b4e 0x3dfc01c88eb117a 0x165c010404b8d36 0x126c24a80b100ba)) (q (w 0x12c30c8461185e 0x14b47bf810308ee 0x371c33a4021800a 0x282442f883b0d9e) (w 0x30ec3ca8987011a 0x5cc3ff8c7b190e 0x9f4099891107d6 0x31d434d8f7f128a))) (q (q (w 0x842e9803911d6 0xb2c64f82a88097 0xeb41d5818303d2 0xfac48881339c86) (w 0x2b147bf810307c6 0x281c27c4173800a 0x1ae4336853d1906 0x1ee450489b10d9e)) (q (w 0x18fc562869b0f6e 0xd8e30984610b92 0x2f641ffccdf11a9 0x1e7c2aa8d2e882b) (w 0x2c3c4328415111e 0xd8c21a88eb033a 0x118456285c902e6 0x401086130096))))) (q (q (q (q (w 0x147bf852d0072 0x40c216839312ae 0x287a010cf7f0072 0x19043dc853f18f6) (w 0xfd41f98a130c8e 0x14442b5885d1a76 0x251413e81ab1d12 0x1a6c475893b129a)) (q (w 0x7ac54f80fe8097 0x840258f7e82e7 0x5cc447404b8072 0x3a244888f3d07c6) (w 0x6ac33885110ad6 0x4081804b116e 0x10b407a80211efe 0xe4c01080050d92))) (q (q (w 0xe47bf8103085a 0x17401189b68097 0x118424d84950162 0x8426a804a80bb) (w 0x12e21686c9000a 0x20a42ef866f1e39 0x1d1401f82691026 0x14440d58d411cf6)) (q (w 0x3d61f983f50ad6 0x169c07a8173114d 0xf8c08189510bf6 0x240c2b581ab147a) (w 0x219c4888f7f1a0a 0x350207ac8c1040a 0x6ac002847906ce 0x3be445342699efe)))) (q (q (q (w 0x184c06088d904d2 0xf8c1fa83f301ea 0x6ac2938001147a 0x219c488856b0a22) (w 0x1426a8949040a 0x23bc21686c91efe 0x12c49f88c10072 0x467040218042)) (q (w 0x120c49d40398042 0x149c30c805c8097 0xdc401c804a8183 0x60c0f5404b9efe) (w 0xf8c1f58911075a 0x28f207acf7f0206 0x6ac475827d0ad6 0x3d47bf893b06c7))) (q (q (w 0x408184770182 0xe40028f7f0096 0x14442b5826881eb 0xfd4475827d1146) (w 0x2444222893b07e6 0x8408183e307d6 0x9a67bf80390096 0x118456281330b91)) (q (w 0xf8c1f5891104d2 0x184c0008f7f0206 0x24ea099c00501ea 0x3dfc02583630072) (w 0x1aec4f740398266 0x401c84610b92 0x3d467a86130042 0x12c1c98c75000a)))))) (q (q (q (q (q (w 0x167bf8103085a 0x15ac06b402186f6 0x255c6b988ea8073 0x3dc2888ab48097) (w 0x35e1f88e8911de 0x12a010c02111fd 0x141c3802101ae 0x144401c40059efe)) (q (w 0xfc449d803981ee 0x46708f7f0042 0x128a000c955000a 0xf0436340058c56) (w 0x12e28889fc8043 0x16fa06bcd09108d 0x1a3207ac2051b2e 0x2672099c6030a26))) (q (q (w 0x8241a6426993ea 0xcc467689ba86c7 0x244348e2e86cf 0xcf4146884a882b) (w 0xa5614a8e9e8883 0x3922222c64d0d71 0x156403d40e381c6 0xa9c2538973012a)) (q (w 0x2d0445c447f8546 0x3dc05744839156 0xbe60b582f8892b 0x2fa224dc1870af1) (w 0x19fa26ac1f10476 0x129a26cc63b0602 0xf9448144e98c6e 0x165e57d86c68ab3)))) (q (q (q (w 0x222309c539074d 0x26e43594671940a 0x1af63898bd88d77 0xe4a37acd5f1655) (w 0x1cfe2968d650c3e 0xd9a3a6c8010ae9 0x27ec4a243678d42 0x1f4e1978ada8ed3)) (q (w 0x23ca3f9c95511fe 0x12623fdc32f0662 0xda436f85e90bca 0x13c110802e903b) (w 0x209e07b8a229047 0x108c1d583010dbd 0x58c055815e90bb 0x21ae1078d9090cf))) (q (q (w 0x2652437c0f70221 0x33f421a4495892a 0x2dd41058ef6911f 0x17d430d8957128a) (w 0x226e679893a9123 0x23ac773832f1122 0x22461c388ff11aa 0x22761f2833716b1)) (q (w 0x34da44fc0f7111d 0x2cbc0fb8b2f0412 0x255444888bc9143 0x229e01d88be9123) (w 0xf9419b81ab16b1 0x229e4538911116f 0xc5c18d89bd1141 0x285a45dc3ef07da))))) (q (q (q (q (w 0x1a7c26f898d0a8a 0x3244ce870d1a9e 0x26546bf81f70412 0x1ee44bb89b1165e) (w 0x2282469c1ab0e6a 0x10d407987b912ee 0xc3c6c088bb06be 0x23b419788d3062e)) (q (w 0x235c480895b114e 0x3c6a450c8910356 0x7a409b88a796e6 0xefc1d583ad13ba) (w 0x236e1f183e51222 0x11ac45c86490de9 0x1fd448846f5870e 0x1ee44d389b10dea))) (q (q (w 0x236c0d584350f6e 0x1bd646a89570afa 0x1fd647588bb11a5 0x1edc4d3806311d5) (w 0x1fd63fa81ab086a 0x255a46dc1ab113d 0x224445086f50fea 0x32413446f591aa)) (q (w 0x1bd447f47f58692 0x22461058b2e8deb 0x23aa450c6e11ee1 0x2512472c6e11d46) (w 0x18c3d189771122 0x244445088e507ca 0x2554370856114f6 0x233a450c8ff0dea)))) (q (q (q (w 0x1b8430d8cf311b6 0x2b342298adc91b7 0x26fc46748e599e6 0x3141d087b711ca) (w 0x18c71087a3134e 0xf9446d88d101ee 0x29ec35f89110c7e 0x231c45588c50ac2)) (q (w 0x25543708ea31142 0x14fc50946f58dea 0xd1c69e86850fc2 0x20543fa48a18356) (w 0x1f8434f8d4e8feb 0x1bd41bd8954918b 0x22ec62546f5917a 0x26544c387bb11a6))) (q (q (w 0x33c5ff48bb819e 0x25341c388eb01ee 0x23fc30f8615125e 0x228c30ac19d1136) (w 0x1bd445148d39dce 0x323c45d88ea91b7 0x255446988db11fe 0x22ee4ab88d50dea)) (q (w 0x2442469c4cb0cd1 0x33c70e48db936a 0x1d242b289fe91cb 0x209e41381111c66) (w 0x209a30ac6e10c29 0x209e06780f7033a 0x15f430f88eb0a1a 0x142c41388ea8c3f)))))))) (q (q (q (q (q (q (w 0x1b8430a861f1516 0x1bd4451838711fe 0x185645e88bb12aa 0x187e53389bd1375) (w 0x22f44aa837b0c29 0x2d744d98c4a8c2b 0x33c4ca46f587ca 0x2d542158df4904f)) (q (w 0x3dc422421f843e 0x144449e48bb87ca 0x2be057899491cf 0x172a474c96d12a9) (w 0x6ac24a48ed8cae 0x594521809491fb 0xc7c233855f1046 0x208e1e1822100fa))) (q (q (w 0xb5419387730ff9 0xc7c41184a70542 0x383c004822100fa 0x88630a805f0786) (w 0xeca031c3e300c5 0xc7e252867f0536 0x129c150863705b1 0x1b6c36c8a27063e)) (q (w 0x265441f8062863f 0xc9e28688fc80c7 0x143647f851111f9 0x2523b9cb6f0011) (w 0x2042bb84a70cf6 0xc7c36d86d900ee 0xc7e06788a28103 0x20343b9808100c6)))) (q (q (q (w 0xa1414182810dce 0xc9a031c8ff1aca 0xc7c2864081863e 0x255430a80631276) (w 0x24ea031c8e90442 0x148c04082818a46 0x18c47f89550a4e 0x227a031c8e90442)) (q (w 0x25ec2cf408187ca 0x634040422182ba 0x31427c80290442 0x22ec18f85551176) (w 0x359439f861b11fe 0x255408186e70a46 0x10b403189110682 0x6ac49d422191d2))) (q (q (w 0x244411088ff0102 0x25541bd88e900c6 0x269c5684063917a 0x2061f283371656) (w 0x26fa110ca451e45 0x21244c989b10636 0x1c14348831710a6 0x3b42141c1ab0a3a)) (q (w 0x14fc38842859876 0x162445080d10192 0x6ac0bc82f91d7a 0x1fd406889ba8637) (w 0x35fc18d87090812 0x1c644d8880f137e 0xc5c18789930f3e 0x1c14429884910a2))))) (q (q (q (q (w 0xc6e28e81ab0d22 0x145c397874d0a05 0x3a6c281431f81ee 0x287c07b85170d3e) (w 0xc9c24f831e864f 0xc3c219431f9afe 0x140a1bdc3ed064f 0x140a24fc69f0aea)) (q (w 0x1acc26f850d8a6e 0x1c3c400849f0d6a 0x225224fc0f70e5e 0xfbc4ba46158076) (w 0x1c1421a809f07da 0xfbc18f461b822a 0xdec21d8435062e 0x21243f889931362))) (q (q (w 0x23fc6d1884710a6 0x26c41bd831e8cf7 0x214c42487f11326 0x15f43648da3108e) (w 0x19ec47f81a7032a 0x18c46a857d0d92 0x1fd41048d3c863f 0xc7e18f89568cf7)) (q (w 0x223c21a8107059d 0x4240858844859f 0x69c45242cf859e 0x1b9e1f78c60834f) (w 0xdec0d38283093d 0x21244d888470fe2 0x1a4442989930dce 0x186a141c103109a)))) (q (q (q (w 0xa0c46780f70356 0x1a4442987191326 0xc7c3648103109a 0x274430a428380c6) (w 0x1b241ce840902f2 0x23cc66b8284893f 0x21444d8880f093e 0xc3c18b81ab1092)) (q (w 0x214c4c989bf0e6a 0x215418d88dd0d22 0x40c14188c711f2 0x255c031831f0d92) (w 0xa1672586768507 0x9e218dc16b1dd5 0x17f42f0431f840a 0xac44ba449f88de))) (q (q (w 0x59c21982e185c2 0x214c3d689930746 0x1a843478983108e 0x10cc17086b28c2b) (w 0x264c4d883a302ce 0x211c42988490f5a 0x239c44442e18d42 0x5f4637461b909a)) (q (w 0x3c1a373c0930852 0x1b9c00486df1dae 0x972373c4290302 0x2cda388c36518fa) (w 0x232c483891d0c92 0x1a4c4d2873f924a 0x1dce09d81628e9b 0x235c4ad86a11931)))))) (q (q (q (q (w 0x222449e89471222 0x1ff64918e450feb 0x192435086051305 0x22cc4658907123a) (w 0x203659e8801924a 0x203449187f5117d 0x15841ec87728feb 0x10845bd80ab0fea)) (q (w 0xdac0c683e302fe 0x149c28580e7168a 0x2584489811f06da 0x33dc2f4477388ee) (w 0x39c5a284770ee6 0x207223bc11f1eda 0xdb431080b5015a 0x2b405a84990af2))) (q (q (w 0x39c5a2836b03aa 0x11dc08f8f6d0a4e 0x12662b086f888ef 0x58c0f382d31855) (w 0x1be41ec89dd0d8e 0xdc41b486db0932 0xdac0be817b0302 0x5f61b680e7168a)) (q (w 0xdc4169c4990db5 0x5f423b84f90af2 0x5f60738b4506d6 0x13e42b083710df1) (w 0x11de0738b4506d6 0x4ec43383d90df1 0x47c29381d509da 0x10a4210836b08ee)))) (q (q (q (w 0xda208fc0e7168a 0x56c57881870e22 0x24c2148a9f0dce 0xb4e2aa82d288ef) (w 0x1ff476c818d1019 0x15e416983e30842 0x9c30d84ed08ee 0x15841b5822b094e)) (q (w 0xdbc1b8855f0aaa 0x24073836d13ba 0x21dc35e887488ef 0x1cfc3a6893b0356) (w 0x1ff47ad86791d06 0x158423b8e8703d2 0xdbc30d836d13ba 0x10841f1855f094e))) (w 0xdc42aa857905a6 0x11de0738a2b06d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523808833),(2,4095668131704525652012),(16,1139540462862295221),(20,125357748953229),(24,1121466134257213464),(25,12645524643845),(26,1396185707433091094),(27,626468691170166277785617924228),(28,572010483151200281),(29,102816485286045),(32,3542139695506580029456),(37,12987079838376688615449),(38,972880335460343871),(40,8449451054008391409817),(43,4686036000204541804589),(46,70126147119322284827148440),(47,102815948365981),(49,1148483880039546905),(52,90673421170501635002310673),(57,38388006895661207014055961),(61,66498484090639526938181777),(64,292766415063326745),(66,1630311),(68,1693419986250965033),(69,136905037226185),(70,222654191878160),(80,12986944728738331500553),(84,7140101456227307312058351917121553),(87,26598397412078324008796180),(91,544994935452770340),(96,9187509983536232071320),(97,15237235799160585879571),(107,13909340484717530333254),(108,139100906020908),(109,196266382737444),(113,1031427680908845189),(119,1396146123604959251),(122,107598862526197725407911977),(126,1441221706257014815),(140,8523251546599267180693),(142,70124191552762045392953493),(143,5213210678314269262494798596808861),(152,3800484180133618819113),(153,206716307021897),(170,1391648022005620768),(179,96725650673923516201844767),(182,1720444884831445023),(185,569509848984524666801094893720),(190,5172579010344844506608459914158237),(193,10403119255),(201,4464575970687882534953),(203,125907840114851),(208,1441187617638162449),(211,4464508418342068101137),(215,7139648369266013065187985455300624),(216,29015916919841163728584720),(217,29016581061176261829951504),(233,1008911880453062808),(235,1144045712897966267),(242,124825206662251983023669283),(245,69520245237368733740368022),(250,136904567234724),(264,30224768984008544149979140),(265,70126220726139199461548168),(268,8707705475438841536675),(271,1040434330407903401),(272,140754468429997),(274,99517145063586),(282,8707800064226497896588),(292,30829600855720030204313616),(296,71939609518613187676946601),(306,15200513451097743081492),(308,14648101932350692278276),(318,125356406538277),(319,6288081818312266927601168893272114),(320,16711884896),(321,631425589077569216715839307801),(322,4649079464410648657936),(330,562195986046418829164042496053483441258531),(338,1058452027922145455),(342,584378427639960483573290868876),(346,2157984220444107820639663822714763576321437954625096622098),(356,855786745148776602),(358,71636086715060426458071173),(359,3283813213184631152665),(361,77078171585413796022698141),(368,933444570951395669633736704016),(380,10330573032681254363156),(382,100067035119783),(385,544992733207896100),(386,584378731420946396319946408099),(387,136354744041577),(388,19345137664825822487494672),(397,10330573032681254363144),(399,89464348029142593159110664),(400,7121285482900595490973),(401,106114751733918),(403,1441187619047596077),(412,14500536991908744052740),(418,4612140924325849374761),(433,1387137825308311557),(435,563003833450930196),(445,1441187618577834029),(463,156683964022804),(464,3416421),(468,584365431650461100515561529484),(472,1067482316921069722),(507,1783460091014864912),(511,15369281580),(514,1788098380413870105),(515,38083524784860919274651664),(516,38083487868852574695440400),(518,7121289991997915218074),(519,106115691405456),(521,106115691372688),(522,71333560112250491239645341),(526,12986944728738331762705),(527,572025880273756189),(533,1040434329870999715),(539,11806208975237772714001),(540,4464548963384440635421),(544,11585127269531094720547),(546,1711436584052170797),(565,125906632220829),(571,77077175308090536916926621),(575,557129844091795500000271900820),(577,564552647923045860206673854504),(582,940928126220059082455077281833),(586,3246874684091592286228),(589,15034212507),(591,13208413748962376884262),(592,1031428780823322797),(593,4021867644610805334060),(606,128452353245149422426816524),(612,130307496837164),(618,15237474508084322050083),(620,16040902827),(623,1837537374759501869),(627,1720444885033295934),(628,16040960204),(646,1540282205959028758),(678,3911142140323983622172),(684,9297978736455878959163),(691,1540284404982284358),(696,15053106174030309466157),(697,93089243672388583548985360),(703,940872212109508208661860032542),(709,1072075721021270115724938166301),(715,76472675581359015945543828),(728,14499618279578013556770),(732,103366241132701),(739,15906676909),(755,128106528039079),(764,114852638899395476985733169),(777,94905178264187172429381674),(778,2535600813380435530985488628645904),(779,130857387237542),(781,136354475475033),(783,563000534916046868),(807,140754468479133),(814,1148557008569901229),(818,138554371768492),(821,1067482317055287450),(824,1896081969482637353),(825,16711589942),(829,1788098380413902873),(836,1720444882952634419),(861,4612235516959917588512),(862,4464508418343209115689),(874,4612235524109629186089),(888,1157564200911634496),(890,4612122903329330618397),(893,4686036011203349413976),(894,213862125879372),(895,216056316706820),(896,7564011834922329342092),(897,27202085455049552476389380),(898,544983937785921568),(899,6247113394379917298270761296011273),(900,217706389553168),(901,11342651444),(902,224852409729028),(903,224853215133712),(905,21542936664),(906,3481897),(907,3514653),(908,3547417),(909,851283137400242204),(911,3252489),(913,3219725),(915,3350797),(916,213858098855952),(917,215507366297616),(918,129660245848911147956273160),(919,220455168622608),(920,15827531609519291531283),(921,208922041360492),(922,1441205211434975257),(923,3481959),(924,3514697),(925,4685765761137155219481),(926,1254504710997364850692),(928,3350805),(929,562166742929010381615983158689588224147472),(930,15975452360722832760861),(931,58492035665299827393081979990855434257),(935,2048741269480400219812491260272662),(936,3514649),(937,84628386370159656615223316),(938,3219739),(939,1058441031329284259),(941,427414925790639929054041969334664504246290),(943,1148521271623278762),(945,846779546565206189),(946,3547421),(947,36573991003988746660323369),(948,16980484196),(949,3416379),(950,107605761626497342771732516),(952,3252519),(957,3449129),(958,30528070435645666550423560),(959,3547433),(960,1148524020469555354),(962,3350827),(963,3416365),(965,3481901),(966,3547437),(969,14905257468874591666192),(971,139103925928109),(972,4686035995256739479588),(975,3547445),(976,1153060607593242781),(978,3449143),(980,140754200338633),(981,3547447),(982,3383611),(983,26598323548540835773751304),(984,3547451),(985,1540282755513245721),(986,4464440851152175808532),(990,1139536613564973213),(992,21542936680),(993,115460828326234054130933825),(994,238056481660964),(995,3252549),(998,3252551),(1000,139102986403884),(1001,544983937114873876),(1002,216061149134924),(1003,3252585),(1004,842273747243344016),(1005,8633932011042128617622),(1006,1153061707843117231),(1007,274854729019146898384798203934),(1008,217710416576588),(1009,191871893323852),(1010,1396149973036736550),(1011,224307486343244),(1012,1396149973036736534),(1015,479138676269290048259153044319351743954960),(1016,3383639),(1017,1116992769052024852),(1019,463910897484898329),(1020,1783634368037486621),(1021,102266795630643),(1023,1387164214527172649),(1024,623990695655937180816550862912),(1025,1148521271623344298),(1027,1139536614571737276),(1029,139103590375581),(1031,3514721),(1032,562167574122539872643765533257642019012612),(1034,218256615301124),(1036,37783433354926297895436300),(1037,3449189),(1040,3383655),(1041,61964348116748967380942981),(1042,1148520721598988442),(1043,1387138925356883993),(1045,109961364316249),(1046,11363649243207575085076),(1048,11437445230550361497641),(1052,208915733127260),(1054,6491138615640223684163540988706837),(1055,2548021),(1056,544992186539212836),(1057,229256362475570),(1058,279253417023684628),(1061,11585127269531094761514),(1067,3984960646211776692265),(1069,25569468504),(1070,1148539963388158127),(1075,8117414155484147122321),(1076,97318390276254),(1077,1787984580960362514),(1079,10330573028283274960916),(1089,1148547663124029610),(1096,1387164214258737197),(1099,11437481259347111985199),(1101,140754200363104),(1102,292766415063351321),(1107,77077285997556130443968670),(1108,126455314186407),(1115,436884901942714393),(1121,22064925534484117701410825),(1122,14611532742962956738636),(1129,1135037413930541228),(1133,6862481559635523510297),(1138,10330613560681330614297),(1142,1058473471150235812),(1154,4612172460517820334109),(1157,918828892655034500),(1161,12148121757),(1164,13208364209366676987945),(1167,314473948026526950027279179792),(1185,4538385488073688784932),(1191,12987079851571164184608),(1193,103366643761308),(1199,126459139006569),(1200,127008962584757),(1202,4464580475937247043625),(1203,1396170314471628838),(1204,886458763938104537795170590761),(1205,11476967556),(1208,12148088997),(1210,1807988108998335512592),(1211,3416373),(1212,3088693),(1213,14966800539),(1214,238048227270692),(1215,3121529),(1216,25569468520),(1217,563017031751663720),(1218,208915598770235),(1219,3449141),(1220,1153060608667033781),(1222,3911115109376611991556),(1223,103366241058837),(1224,16980459741),(1225,3547457),(1226,169328482099220),(1227,169328750534692),(1228,3481957),(1229,54503702640835042062978554688285376516),(1230,218255339962372),(1231,1697253593662491852804),(1232,2629929),(1233,262470491963639807555462742032),(1234,207262304419872),(1235,3383607),(1236,2629943),(1237,31132238197548901095252000),(1238,3088695),(1239,12148056108),(1240,3416445),(1242,2398342472200047796249),(1243,127558718398628),(1245,169328750534676),(1246,3121461),(1247,1441205211435089945),(1248,1387164214124494889),(1249,1044961021121634436),(1250,169882667515992),(1251,27649843304),(1252,20871848040),(1253,123708011561121),(1254,1387164214124494893),(1255,1387137825644060713),(1256,106390084249006641569333277),(1257,27918278760),(1258,20737630312),(1259,25233924193),(1260,886458763938104537794700689430),(1261,102816485245085),(1262,103366241058973),(1263,227057339220018),(1264,125905424130180),(1265,208923115102330),(1266,11400632832487955669028),(1267,2048741264040418498981349084528648),(1268,15369412773),(1269,15369543787),(1270,108202919607636519910039593),(1274,14648101932350692417540),(1275,139104060145821),(1276,1139536612423999645),(1277,16980484325),(1280,1715941283526803478),(1281,13909340484717530103846),(1282,3449209),(1284,3383679),(1285,129757741351045),(1287,129757741351061),(1288,2398342471100536193044),(1291,4612172457769041264672),(1292,140754468438173),(1293,127558718529700),(1294,170978420703280),(1295,3911115109377417396240),(1296,792313665255936879660489957421),(1298,14093884496543291498551),(1299,14966554779),(1300,2548009),(1301,125906699329684),(1302,544991083940454441),(1303,1153058409308528856),(1304,9371810715761507786807),(1305,31435871762646291563749444),(1306,125907571646628),(1307,99516070953000),(1308,563017031751532632),(1309,99510097608728),(1311,990910678432129177),(1312,3219755),(1313,103366643687583),(1314,16980484269),(1315,106113677860960),(1316,11342651456),(1317,10268180520),(1318,129757943210185),(1319,208915598639155),(1321,11476983940),(1322,1153060608197222573),(1323,106389051208817216625811481),(1324,97318120980524),(1325,544988885588246560),(1326,1387138925356941332),(1327,4464580470439084851220),(1328,4464548963384440635417),(1329,8117414157133615825029),(1330,11208532100),(1331,208915598639163),(1332,544992733878943776),(1335,4464580488581832114208),(1336,228706539602008),(1337,3088681),(1338,23958855784),(1339,2398315446753187594260),(1340,1153047413453594748),(1341,140754468429981),(1342,140754468577477),(1343,1139538264442904745),(1344,846776247359135892),(1345,1139510223138218132),(1346,16980484140),(1348,70124191570778093303955589),(1349,1148557009912398040),(1350,4612140932570844381229),(1351,27918278753),(1352,1153060607593193629),(1353,6369444187942954241130943197143090),(1354,1031445275444060308),(1355,1720480069539831905),(1356,6085460710890110692861538700902412),(1358,544971292261195801),(1359,846779546565075101),(1360,103366241099924),(1361,1720444884831969342),(1362,103366241099933),(1363,13134550210374026240036),(1364,788223404620939427),(1365,84628386370159656816549908),(1366,127558718357613),(1367,127558718398573),(1368,69822402900790295800234128),(1369,12215083159),(1371,208915733127276),(1372,13134626775416653520932),(1373,37782732306603249683062825),(1374,1062976521021759651),(1375,169883070341228),(1376,25233924169),(1377,127558718136453),(1378,127008962584740),(1379,97318457319579),(1380,108202919607636519910105135),(1381,869298094726373530),(1383,207261499015204),(1385,89464311135655545251635236),(1386,208915598770275),(1387,114861087508179586827198500),(1388,4612172442925231693872),(1389,544983936980631572),(1390,881488572200419183259267137589),(1391,1693419987324903497),(1392,11437445230550093021225),(1393,1693419987324706841),(1394,1387141124380270633),(1395,1720444883154198590),(1396,940942028867007175288410570788),(1398,85838345315541998721253396),(1399,36573843362444225194147860),(1401,71334187369106840803901597),(1402,89464347790447414392070149),(1403,11437229051169768382483),(1404,16979959965),(1406,1693419987257720905),(1407,1062976521021759652),(1408,9335174027361385980077),(1409,84628054328766330044620820),(1410,1153058409174204617),(1411,106114751766686),(1412,2924841),(1413,10957852425724612870180),(1414,1441187619047448601),(1416,36573252999098015563456544),(1417,125907840041101),(1419,36573991008493446672089124),(1420,36573843403007410850627613),(1421,170982179143768),(1423,71334187369105191335133341),(1424,1153058409308422345),(1425,4464580488581026824228),(1426,13208359707966274592838),(1428,1612345298226061350),(1429,1396149973036711961),(1430,16624427273292065200537604),(1431,169328482099236),(1432,1049407440842334316),(1433,3800475185030400983044),(1434,37783433354957087979618340),(1436,10330847766002486419464),(1437,36573843362462368478339104),(1438,544983937786036256),(1439,563016481123270715),(1441,812120101421584147896101838865),(1442,1013420430231576724),(1443,235303609368664),(1444,1396151622572630041),(1445,1396146124611698710),(1446,26598323611591230288461832),(1447,32644797613767974040444964),(1448,70729171052472615723876506),(1451,2398355982999265525792),(1453,1711437685778554909),(1454,1711436584387567645),(1455,74961665948353913049776276),(1457,11474271148208413655048),(1458,10330573028282805157896),(1459,2804229396312455528452),(1460,139102986395821),(1461,1720444885033271358),(1462,4612231004565740625940),(1464,262470491963585756112791707652),(1465,131403183644834),(1466,125352715067437),(1467,572025880273715288),(1468,3088727),(1469,140200551833744),(1470,1035937876733272169),(1471,1387138925357015081),(1473,11400556238304780271652),(1474,20871848024),(1475,12483272827),(1476,4464566977782278955049),(1477,77077322904563323418026144),(1478,1540287703919870025),(1479,11437445230550093045801),(1480,1026915276597567525),(1481,1139531665762648237),(1482,12617969301671677190183),(1483,4612235524109360660568),(1484,1153061708111863998),(1485,19344510362924130330935312),(1486,2287643992258494275606),(1487,855787295844057244),(1488,1693419987123503177),(1489,1153061708246114494),(1490,89464348029142592689324040),(1491,8412471985915394564120),(1492,1058450378654703789),(1493,1058450378587480221),(1496,855787295844180131),(1497,65304694271634111474427761275846230034),(1498,13909394504820361412634),(1499,8671001142324062691491),(1500,125352446599209),(1501,89464348038150891455676424),(1503,1148548761762881719),(1504,206716307046497),(1505,1148547113166889158),(1506,11437260579116744564777),(1507,1396148323769245737),(1508,89464237222574612355031048),(1509,89464347821972611783745544),(1510,16710631476),(1511,170979964272662),(1512,16624242828369326241873924),(1513,146090526637718666236546646020),(1514,1157564209166024768),(1515,140754602672223),(1516,1441187619047579689),(1517,32038231518424479794610180),(1518,33549388792942766262992900),(1519,4095654622002202001424),(1520,2398355981899552628777),(1523,89464347758918368374235141),(1524,124825391170226766032961571),(1525,84628386437713650757304337),(1526,89464237222583958203867144),(1527,1031445275443667077),(1528,3763460089245669244944),(1529,131407344877745),(1530,13221798050),(1531,76472675527300427052908684),(1532,1144042963783704774),(1533,1121526065091354788),(1538,131407546204334),(1539,107598382910851810972770345),(1541,139104127590604),(1542,1842025578270933025),(1544,990910676351598740),(1546,2398315445104255696916),(1547,2941237),(1550,1540282205959028806),(1551,693303852728149318016837033992),(1552,147891428212812),(1553,408356786708674301568382375699105685045252),(1555,2398315447853504561184),(1558,9150485846458861035529),(1560,1139536614571606189),(1561,1022608598670229541839668994103),(1562,141304224292990),(1563,141304223744064),(1564,1441187618846269481),(1565,1441187618846138393),(1566,141304224292960),(1567,139104126533676),(1568,141304359002208),(1569,141304223744096),(1570,89464347903035205851840537),(1571,11806488200064876781609),(1572,10920940892388331929605),(1573,1441205211435089949),(1574,84628054292737532555853841),(1575,13134568226422339739683),(1576,1765480877145907216),(1577,140754603065407),(1579,84628054184644544429195281),(1582,1396148323769114649),(1583,10920940892388331905032),(1586,89464348029139843910148101),(1587,1783461189653897241),(1588,767541564736506847820750389252),(1589,89464347821974261319671843),(1590,227055057289238),(1592,125906229436548),(1593,52174673558427725714604732584797896727),(1595,103915996815404),(1596,103915995889692),(1597,1441187617638129681),(1599,9335110950025614958756),(1600,572023680042541129),(1602,1441187617906696224),(1603,1441221704109383721),(1605,13134568228071808999492),(1606,2576175537620723238065341880328208),(1608,1067422939064770664),(1609,1878068121601269795),(1610,12986944727638819987479),(1611,13134563722822712401961),(1612,309521885785522502704942096409),(1613,1860053723763269682),(1614,206716307021865),(1615,1040434330542137494),(1616,8560329690579020873893),(1617,107599010100150317097525289),(1618,209460522270756),(1619,1720444884832075873),(1621,37783433336941040000933929),(1622,89464348038150891925479432),(1623,1153061708111528111),(1624,7121294495048188510236),(1625,842272647731773593),(1626,4464535438291236077593),(1627,32644797613773472068378665),(1628,1697253590914048327684),(1629,1058448727910678691),(1631,1387141124380139545),(1632,84628054184646193965113349),(1633,272378244514438206082985115689),(1634,544992733073653780),(1635,108202919607636519909892131),(1637,11437553318590417379350),(1638,128654404575399),(1639,140754602549415),(1640,176480005865580),(1641,1441205211435089951),(1642,1441205211435032607),(1644,4464580493529634439197),(1645,140754468741308),(1646,36573843402999164513419293),(1647,15369347237),(1649,84628386437707053687554068),(1650,1044961021121700003),(1652,140754468438189),(1653,10872889493),(1655,3800484176835083935785),(1656,1860043275852242969),(1658,140754200355017),(1660,1387164214258737193),(1663,106389051217826614904102941),(1665,1540340480276627478),(1667,84628386370166254490329113),(1670,1720444884026638427),(1671,4686026979260921790480),(1672,544992186069614665),(1673,14647169698224553762867),(1674,139104060022941),(1675,2804112281281264459785),(1676,1787970838340345860),(1677,1040435979809480854),(1678,4686036004053637849120),(1680,29319956290787428287234064),(1682,176479871082532),(1684,106390084249006641569308697),(1688,114859316620744658996461597),(1689,940942028867007175288410570820),(1691,762587084164157736837386993668),(1692,855784545655701656),(1694,1788098380413829145),(1696,26598766346961997491544072),(1697,1441205211434917905),(1698,13134644787066249257001),(1699,792313665255936879660489957424),(1700,8449581673792694198408),(1701,32947139699608022897991717),(1702,15975173135896802664489),(1703,14611532742964030554209),(1704,208915598630941),(1705,208915598680155),(1706,118760410349661),(1707,1711436585126076507),(1708,32644797613767974376046633),(1709,11068816619138860818468),(1711,208915598770227),(1712,14500536988059312504836),(1713,99517413490845),(1715,10330573028283274960904),(1717,16624242828372074685399044),(1718,12618036868861905149974),(1722,12214247475),(1723,1153060608667033787),(1724,8412553061708635938874),(1725,3578961114515223289864),(1727,208915598762029),(1729,1787958191875989522),(1731,15237560103968790954021),(1732,1540287703718494281),(1733,206716307038249),(1734,106114550341789),(1735,107598382910851808959569961),(1737,107605761608481292780216356),(1738,1788098380413870109),(1739,544991086893244457),(1740,13208337187768711389231),(1741,8449581673792694198425),(1742,12617996333165046063143),(1743,162181052350480),(1744,980554900165229994935591510048),(1745,25233924121),(1746,13909399033711776538660),(1747,14020912673430140526628),(1748,207266465685612),(1749,572025880273846376),(1750,4021714505177285935108),(1751,163285597749336),(1752,106389493953195183352422432),(1753,106390158035981287140491293),(1755,207261498900500),(1756,140754468479149),(1757,14020912673430744506413),(1758,206716306989081),(1759,4612231007312170688537),(1761,36573991008492346287743012),(1762,36573991008492346287759396),(1763,208915598762085),(1764,11363649242107258019859),(1765,4464580488581161066532),(1767,15369314469),(1768,7708107968794513465291524056358941),(1769,84628054328772927114387461),(1770,990902432094724249),(1772,89464975092337560468619289),(1773,141303955857534),(1774,14093884496543492849695),(1775,10404391531424638001170),(1777,1396185707433091110),(1778,141303955308608),(1779,141303955292224),(1780,141304224751742),(1781,125907571744937),(1782,4686036011202611183645),(1784,8818602117611753029788),(1786,12148031637),(1787,1153061705091317911),(1788,1153061708312830135),(1789,1720444885033402462),(1791,32040260867454665727688722),(1792,14611532742964030513249),(1793,1693419987123503145),(1794,1139536614571597997),(1795,1071984270166532259),(1796,1139540462862295197),(1797,1153060608600219836),(1798,1040457421292904614),(1799,10872922261),(1800,1040457421293019305),(1801,114912388489360),(1802,107598235323386771469148165),(1803,1135006620221620264),(1804,208923115102300),(1805,99135754595086068942929928),(1806,10330613560679719968788),(1807,1153060608599883949),(1809,1062977070777671843),(1810,102263104741439),(1811,119695462494940364351602718),(1812,8117409660681015500948),(1813,1765446791144415257),(1814,855786745148711066),(1815,71333560125763489614766213),(1816,13134568225872583958569),(1818,84628054328766330044620822),(1819,940872817863802708718784856080),(1820,1711436585126076493),(1821,1711436584656314445),(1824,66498041368780108037496965),(1825,1067482317055295675),(1827,1950114167948484653),(1830,84628054184646193696653329),(1831,84628386437713650757320721),(1832,1720444884831944751),(1833,11437445230550092947478),(1834,1031427680908894356),(1835,544983937383309332),(1837,13909408013969573388314),(1838,940872213290234954960546979844),(1839,1116985073611890761),(1840,125906229502109),(1842,99135754527523827993681937),(1843,1148524020469555370),(1844,30829600855720030204215300),(1845,154484940767252),(1846,58035339221018021035573392),(1847,58492035665299827393081978341587976209),(1848,1878069770264682516),(1849,11806353092075116109849),(1850,140754468577468),(1851,1148557009912414396),(1852,15906472107),(1853,2398315446753187569689),(1855,125357748199465),(1856,4612235524109360734253),(1857,126459139391593),(1858,130307833241773),(1859,99517413482653),(1862,1387164214124453908),(1864,66526762434582),(1865,21762361988639290457923588),(1866,89464348038147043567673352),(1867,1387137825308483604),(1872,208922041376893),(1874,10604470301),(1875,1769944892408258564),(1876,1711436585125912605),(1877,89464347903039054343880729),(1878,1842001386934575125),(1879,1441187618846335024),(1880,1860035029313708057),(1881,1139540462862295213),(1882,1139547610761666747),(1884,10847144907794861588519),(1885,544992735825428502),(1886,12986944728738331992096),(1887,16980353052),(1888,8117346603139205333050),(1889,842272647731642501),(1890,1139537714687090857),(1891,68010194767478374821666956),(1892,756693258285949060),(1893,15089675361768039424004),(1895,881479806860929592300569116708),(1898,990910679035838597),(1901,3088737),(1902,15705350341),(1903,127558718169252),(1904,1026915284315185189),(1905,9445881514501187559607),(1906,1081379),(1907,141304358969440),(1908,6247138154389739492442332469526532),(1910,139103724937417),(1911,109959283810345),(1912,1139536614571483293),(1913,36573252999091418627907620),(1914,990910678767403141),(1915,37782916828106973113630756),(1916,972881985667440797),(1917,13490495650),(1918,140204712665245),(1919,140754468774093),(1921,1026930674324283433),(1924,128658431582372),(1925,1148520721598955670),(1926,812120101274010199155186147398),(1927,125357748330601),(1928,1139539913710534820),(1929,1148547113099509926),(1931,837769594772398143),(1936,125907236135076),(1937,1153060608666984621),(1939,129757741424773),(1940,1693419986854944809),(1941,1058471819668201636),(1942,15385147560757058314260),(1943,8458651208178107058519281360060454),(1946,29015916919841163728584713),(1947,900819987944775705),(1948,309517956961089724291509600300),(1950,38388006895683750492110877),(1951,58492035665299827393081979990855417873),(1953,126041880357604387694485540),(1954,945824577910286286126261682252),(1955,4464508418343208984601),(1956,169328347611155),(1957,544983936980459539),(1958,842272647731814548),(1959,1022608598670549300161991335961),(1960,8449496097701045239971),(1962,1040435979809530006),(1963,427414925790647360925518050267516010463250),(1964,1783461189653897245),(1966,37782843009601082367393808),(1968,16322195845417702990692356),(1969,792310641760670104535796252696),(1970,37178933551661625973080100),(1971,32040039520038227819085840),(1972,990910678767444101),(1974,10805772439),(1976,140754468774108),(1977,108202698242201285109784611),(1978,1139536614571606173),(1979,299612925157436709688140177437),(1981,4649079464413601824814),(1982,127558718136482),(1984,257522660594051107315461201958),(1986,8634107671771513987225),(1989,1153058409174204518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472014 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c1b4802714c9 0xb4c0c081870316 0xdc41b584770852 0x222a0adc9dd01ce) (w 0xdbc70b82d39ce6 0x1a846bc447786aa 0x255224cc6b50d72 0x25fc24c44ed86e2)) (q (w 0xb4c46045e98d1a 0x26c424c893f11b2 0xb4e42988491326 0x1b6224cc8010d22) (w 0x173c31b86f91dc6 0xd3c30d84990c43 0x13b4345836d06de 0xefc1ea84f1094e))) (q (q (w 0x15842aa855f02b6 0x140a0adc36b0a7a 0xbbc1b480ed1ece 0x9cc1f1816b046e) (w 0x9e4219809d154e 0x18141898c850402 0x14fc61c8a1e8933 0x232461d8c7b0a8a)) (q (w 0x1b9e43b88cf11b2 0x12644428e73126d 0x1a8424144998dce 0x2342241c8b11182) (w 0x2362373cdc71afe 0x1264373893f08ee 0x264c3bf83a11362 0x214c42482d30fe2)))) (q (q (q (w 0x20042418691108e 0xdac4ed8d6305a7 0xdbc1b8861b06da 0x186c1b682d288ef) (w 0x229a169c36f06e2 0x10841d58a9f03d2 0xd3c2dc834f05a6 0x3762169c36b08ee)) (q (w 0x8043028ae314e6 0x120e18988bc88ef 0x21244d88b750d65 0x1a3a2dcc6910933) (w 0x21d224cc4991772 0xdb42dc84990a2e 0x260a24cc6a106de 0x145c34a85b99b4a))) (q (q (w 0x22c430282010c92 0xdb424c890d10fa 0x233224cc95706de 0x16fc2298457168a) (w 0x1d0c65c8687040e 0x14dc29c8c930a06 0x153461c8c3b18f6 0x191c3f889930742)) (q (w 0x211c42988490c82 0x1a8434985e91306 0x22ac46485170c0a 0x21dc46588d911a2) (w 0xdac073813d0932 0xb4c2be836f06da 0x9c76344999226 0x11fc0c180091562))))) (q (q (q (q (w 0xeac1d68a9f02e6 0x12641df842113b6 0xdb40ad80e705a6 0x38c638417386de) (w 0x23c032802e85a7 0x1b7a0acc13b02b2 0x11fe33c8b990b26 0x57401781c700c9)) (q (w 0x129c23f86248933 0x2d140ac84991626 0x11ac1b7837106da 0x56c07384f901c6) (w 0x11fe23482310b9a 0x124c2538b13005d 0x11a42e685350c42 0x2dec03a84988927))) (q (q (w 0x124c5a2847f02b2 0x38c234823109f2 0x56c1b580e70012 0x11ac1b7837106da) (w 0x11470d40e382e6 0x566460888b1266 0x11842398f130c49 0xaac31c8e230b9e)) (q (w 0xdb4213836503da 0x874730846b06e2 0xaaa23fc17301c6 0x7b478985f30602) (w 0xc06562825708e6 0x1b6c60280930af1 0x18945a286f90db2 0xdac76e85cf0b9a)))) (q (q (q (w 0x124e073837106da 0x12662308b450c41 0x243a2c9c6250b99 0x1a0c3508909093e) (w 0x5644a845e99306 0x214441087390bd2 0x7b411b8695108e 0x18942e5863f0c72)) (q (w 0x20ac5be859308a6 0x11fc18084930932 0x398423580e3043a 0xdb41b580e702e6) (w 0x3dd2071c36f06e2 0x47c0be415987b2 0x13345af8165023f 0xdbc1b880e7098e))) (q (q (w 0x2a4437183d90d8e 0x242a0b9c15b02b2 0x57c0b2813b004e 0xdc408f8b5e82fb) (w 0x5f40ac8a910dc6 0x129c32c86391006 0x27740b986c706de 0x47e073815b07b2)) (q (w 0x10a45bd813b10cd 0xb411981e706d2 0x200c0be8f6d023e 0x5cc25386590c72) (w 0xf644ee86c702b2 0xdbc1b6815b01ce 0x1ee41d085c0823f 0x192464c8e730d06)))))) (q (q (q (q (q (w 0x38c27641598402 0x2c2c5e440e3823e 0x181c18982010c92 0x56e1f28830823f) (w 0xa0a0b9c64915ad 0x32344c1417d84c2 0x264c34d81a11aa2 0x1a3c42489b110a6)) (q (w 0x29c50f42338c0a 0x163c257869d02f2 0x354435c86b51a52 0x212442889b1101e) (w 0x1c4c39a82e51b7a 0xc060d5851d0a92 0x11ae28e8acf0d21 0x180c23fc51f1645))) (q (q (w 0x12662a48b968927 0x353a2c9c6071945 0xb9468745e99afe 0x1b0230dc6cd0da6) (w 0x1474701462197aa 0x140407d8bf08d9b 0x27541a646e38a06 0x1c462b587b28dcf)) (q (w 0x1a4a39fcc371431 0x1dce302874d8a2e 0xff41d182ed0d9d 0x1fd628f8ba087fb) (w 0x1ff64bb88491b45 0x1a4a400c977151d 0x21243a6480d8a3a 0xeaa40ec34d12ee)))) (q (q (q (w 0x22a47854831854e 0x361c359484d904a 0x219e22f84a690ab 0x1032447c1a50875) (w 0x10361e18d8d0536 0x273244ac40f1c85 0x1e7c597489f8662 0x1ae42a287e09143)) (q (w 0x276c43948a59afe 0x22ae2b08e08914f 0x2a4a45dc1fd1645 0x231e19b87b10f56) (w 0xcbc1208b83068d 0x128a466c1fd1193 0x1acc35a84b9164a 0x23460b58f34919f))) (q (q (w 0x278246bc56b0a0d 0x3bec27c48d99586 0x1b3c2fc843291cf 0x28244c989b116d6) (w 0x1a6c42388531092 0x3143438ece91d3 0x21da47cc34d068e 0xfac474487780be)) (q (w 0xeac26c86d891fb 0x1a7432086b09217 0x244e0cf8f3c921f 0x38ba44cc3bf1131) (w 0xeca48bc2af14b2 0x3aaa161c3ad0586 0x13bc517491b8c02 0x250c3438b3489df))))) (q (q (q (q (w 0x6c69b49279dee 0x24b6377864e9253 0x170a3bec0450ef9 0x12de32582c1096e) (w 0x1b9a49bca451195 0x29342e785f503de 0x93c18346e788c2 0x17d44af85ed0012)) (q (w 0x3dc5ce49398d16 0x28d430e88d8927b 0x24fe3fd834691b3 0x1b3c05d81db17b9) (w 0xfec01a8de31096 0x2f6a4a0c3fd0036 0x1b3c31a81dd017a 0xff400d884b074a))) (q (q (w 0x49c0948bd287fb 0x251e35383a51096 0x134c37f803d090d 0xf65a18a1f0e56) (w 0x211c350833110a9 0x2ada42ac8491362 0x3247a44951955e 0xbcc07c803c92c7)) (q (w 0x16bc2d6896706c2 0x159c2f1856d0d0e 0x9042378b8d093e 0x1a844f1403d8c12) (w 0x157c22f8dd492db 0x163c053827892df 0x1ae2053c1a9007e 0x26c4574497392fe)))) (q (q (q (w 0x8544ee498b8742 0x26ce4358d3c842b 0x1c641a68707022d 0xfd41f983330f3e) (w 0x3d1c56d870510a6 0xfce0ce80cf0d22 0x26c41d0820102e5 0x5ac1778f3487eb)) (q (w 0x264c219827304f2 0x15c435947078efe 0x2fc428345718d6a 0x275606e8bf69373) (w 0x278623085611ba9 0x10361e1840d02c1 0x55e003815701d5 0x298a4f7c6e90db5))) (q (q (w 0x147453049f180fa 0x9ac6cf8eb893e7 0xe8c0b382e30146 0x1ec4757843506ba) (w 0xf9419b89930f56 0x6c46a8857e8f63 0x4240b4858512ea 0x10d4171826b0146)) (q (w 0x1acc35a84b91d5e 0xcdc1ae835f0d42 0x136c396410987ca 0xcc123860904d6) (w 0x4fc0a0876f0fda 0x26343ea8a1f0dea 0xba40f1862f0eb6 0xe8c0b780bf0a72))))))) (q (q (q (q (q (q (w 0x1edc3df87ad074a 0xcdc1af835d0212 0x1ad425c869107ca 0x1a3c3d888650d66) (w 0x4fc2a640338d42 0x10d429c862f0b0a 0x1dac3db83a50746 0x12e401987a3134e)) (q (w 0x1ec443286b50d66 0xf9419b868f0d22 0x4fc7ab40338d42 0x260c35a80bf0a72) (w 0xd7c1d28167086a 0x1eb44c987b11362 0x211c4298849134e 0x4fe35083e5066e))) (q (q (w 0x17e436740338066 0x29c20a0c69b16d6 0x10e20b3c60507ea 0x170a0d8c51d0602) (w 0x18143e042e988a6 0x302c35f4301990a 0x136e42d8b5c8873 0x1616079818f0221)) (q (w 0x1c422fcc19b1c99 0x147434888470fe2 0x1c462bc885c8deb 0x276c396c9e90cc9) (w 0x1ec63538a248eb7 0x210a011c0230171 0x145c5c240b98c62 0x354415a47bf9656)))) (q (q (q (w 0x1e7c3b289b1101e 0x1a44429884910a2 0x3ba215ac5491e96 0x1c140ba809f0022) (w 0x6ac0888117086a 0x27f61a48333069a 0x27fe4ba84050e11 0x281e28d80450f5d)) (q (w 0x261c2e4885f1c31 0xd8a506c0c5069a 0x19ec2f4436381a2 0xe9e19883a68bd3) (w 0x124a33dc3d30d81 0xeaa249c6031b86 0x131c3344a138816 0xeec37786c2942b))) (q (q (w 0x288e43587e09433 0x366a512c3d11861 0x3d745334a2f8a52 0x387a51ec3e907ce) (w 0x1a9c1fe4a5187a2 0x2966353894087fb 0x2122530c3eb07f9 0x1a3c2a18a639ce2)) (q (w 0xccc10785b7131a 0x191c4b18349069a 0x22532c0cf0c82 0x37c76a4a6b97de) (w 0x29c651383ac94db 0x16d44214a738db6 0x13e0278a88950f 0x2a264438f371179))))) (q (q (q (q (w 0x140a547c32f1989 0x6a40544a918176 0xbbc1208bf08153 0x2a4e07b8b2b06c2) (w 0x2eea54dc22d1e55 0x51408a4a9f808a 0x2a9e0b48434828b 0x2abe0fe85ff1b95)) (q (w 0xcbc4e6820b13c9 0x18962e986249563 0x257a23ac5d308e9 0x17ac4a6495f8ba6) (w 0x17c62f8894c8bd7 0x25322f6c5ed1299 0x17cc4a645ef8bde 0x19fe2e9867e8be7))) (q (q (w 0x97a12ec5d304b9 0x183c4a6425f8ba6 0x1846308894c8c1f 0x188a306c60d1299) (w 0x94c4a646238ba6 0x19e633c894c84a7 0x253233ec67d1299 0x95c4a645e58bca)) (q (w 0x93e127894c84af 0x253212cc2591299 0x2af44a64ab5958a 0x2b162e98b7c957b) (w 0x2532128c2511299 0x220c4a64acd9786 0x2b3e5fd894c9107 0x2532568ccf51299)))) (q (q (q (w 0x2fe44a64ae99a36 0x1f763ee894c95d7 0x2532578ce0d1299 0x174c741442b8856) (w 0x22a62e988a895f7 0x253208cc1191299 0x185c4a64b0b9dda 0x2c3e789894c8c2f)) (q (w 0x253258acb991299 0x32844a64b1d993e 0x7ae2e981ea964b 0x2532109c2131299) (w 0x3b144a6496192c2 0x2cd6708894c964f 0x2532590cb211299 0x174c1824b379c0e))) (q (q (w 0x2d067aa894c860b 0x25325a2cf4f1299 0x87c4a64b539866 0x242e2e9890a843f) (w 0x2132277c4ef1299 0x2bfc4a6484d8ba6 0x13662e984d8929b 0x17a22e9c5d317e5)) (q (w 0xf043614aff8d36 0x2d660678ce296ab 0x5b62b7816d0b11 0xc9a11ac4670469) (w 0x2b6c61d892907ce 0x1e7c1a381f71326 0xc9e198869110a6 0x299c72d853909bd)))))) (q (q (q (q (q (w 0x21244d886a10d66 0x3c4425484a68a73 0x15be4a2845308ba 0xcc40fe860908fd) (w 0x69e0d3832696bf 0x3c2a193c60d0b99 0x200c7218ccd0306 0x27c25b0c3751596)) (q (w 0x363425380090996 0x221c7218dbf1146 0x2d845d8876306ea 0x272c5c54b6f9242) (w 0x2dee1b588ea9397 0x1d8c4e5893b16de 0x2d84163837712aa 0x255a3b1c9211006))) (q (q (w 0x2d841578763150a 0x112436d47639242 0x37da401c3b9144e 0x3334785844906ea) (w 0x20961db8803104a 0x1d8c41288030cd5 0x145c3e947639242 0x15244b947d3819e)) (q (w 0x1bac49d880393ae 0x8240658268904b 0x26c459789950ff2 0x2d8642988490f3e) (w 0x169257ec51315f9 0x149446986690986 0x1b6449d8637039a 0x1f4c4128803110e)))) (q (q (q (w 0xee445183b70c7e 0x1d8c47f83bb12ae 0x24441da88eb0822 0x111c2d241cd9242) (w 0x2394291c93b0a46 0x2654261879d0ea2 0x18dc06788d30cd2 0x37941c786d9110e)) (q (w 0x23fc36481cd12aa 0x228c1db84110ec6 0xeec1da88eb0772 0xe5a0e6c9211222) (w 0xa6c4e548038646 0x132c25342c7858e 0x2dcc0f48326904b 0xb1c24d49cb8cca))) (q (q (w 0x242c25384c71396 0x39dc4f787811cce 0x272e2088ba30db2 0x1e024f7cdbf110d) (w 0x29c224dc9210936 0xaa41cb81e913ba 0x165422882f50646 0x2e8c24d82c70a4a)) (q (w 0x1d8c4e58781030e 0x1142163c9210822 0x39c0a880dd1006 0x131c16384f9144e) (w 0x2e8c0c384a70996 0x10443b189cb0f02 0x248420886db1242 0x23aa0a8c9211cce))))) (q (q (q (q (w 0xd4c09082c793de 0x131c16584f9059a 0x217425382a90996 0x289c451863912ae) (w 0x3a41634121800e 0x228c4ab812101be 0x217c5028bc08243 0x131c2e686b90bea)) (q (w 0xa740f486690cca 0x255c2a486390c7e 0xbd4090800885eb 0x1c4404a41219146) (w 0x331217ac0e51c82 0x173419780c50bea 0x1d6c6c688eb02ca 0x17c0f482a30cca))) (q (q (w 0x133426382f50012 0x48409b84a70996 0x399c1d686391276 0x1b943758de512aa) (w 0x1d8c47f81cd02a2 0x248448886c90822 0x129c2658a6c8243 0x1a44067850b110e)) (q (w 0x217c3cf8a050692 0x18fc1978ab710ca 0xb2c332415192ae 0x23ac6fa835313d2) (w 0x1c4ac895502a2 0xe3445e41cd8c72 0xe0c4758abf19f2 0x255c4ac863f128a)))) (q (q (q (w 0x18e474241cd839a 0x24c17f8b9e85eb 0x23fc0e682f50552 0x228c31c80071242) (w 0x217c5028da2839b 0xddc4aa82f5956e 0x255c31f80df110e 0x216c55b40df92b2)) (q (w 0x142c4ac89550937 0x18fc06f837709f2 0x131c33140df92ae 0x209406f459588d2) (w 0x280206fc6390b2a 0x221c49d8ab701ee 0x13340b281c10392 0x18fc27c850b094e))) (q (q (w 0x23fc31c859512ae 0x2094072895901be 0x18e449080df039a 0x394227816481bf) (w 0x24c17f8b9f0d86 0x39e426686610552 0x37c31c8991000e 0x110c1d540df9242)) (q (w 0x25620e6c9910d86 0xe3c443415182a2 0x24f42cac95505ff 0x19920a8c8ff02a2) (w 0x37d41a989e90456 0x20947204711800e 0x102c0a888a301ca 0x1c4447583e3081e)))))))) (q (q (q (q (q (q (q (w 0x37c49081cd0756 0x736072895282a3 0x390a388ce411129 0x21645048957152e) (w 0x14f42aa893b0d62 0x256434d89530e22 0x73631f8957039a 0x1d6e2b080e50e21)) (q (w 0x1d8e49d8c3d19b5 0x5440e6875b12a5 0x1a4206fc92101be 0x28143f48995020e) (w 0x219442f89a70f3e 0x2772083cab710b2 0x199408388eb043a 0x18fc004895300be))) (q (q (w 0x18e450988ff12ae 0x22f2083ce4307c6 0x21943cf89cf0716 0x254c02f88d5156e) (w 0x18fc475832f0012 0xe0431c8a1311fe 0x255c4ac8107110e 0x3cc1788928820f)) (q (w 0x1f943678347132a 0x269c504879f0fd2 0x1a6c55b885910ca 0x18fc00481d9065e) (w 0x225404b88ff12b2 0x25541c188eb12ae 0x390c1f181070b2a 0x23fa079c6391426)))) (q (q (q (w 0x41e3b18a130072 0xbc42de86030dc5 0x1f9455186d30d06 0x269c3f88a090742) (w 0x143c2b588471092 0x54610580b713ae 0x5440e6c38111d5 0x1d8c08388870b2a)) (q (w 0x25c0798769150a 0x23fc721889507c6 0x256431f86391426 0xcbc4e68a8481e7) (w 0x275c429879f020f 0x1d6e1ba88fe82a3 0x1d8c1c088eb02a2 0x5464c88a1912aa))) (q (q (w 0x2b2c50981830fb5 0x15ac3d988ff0816 0x36f442387f10a3a 0x28644aa8763110e) (w 0x1da40a88a451322 0x244449080df01e6 0x24ba0a8c12112b2 0xabc3324781946a)) (q (w 0x200e2b589128fb7 0x254a42dcb310b99 0x13e242ec29d00be 0x225625384cb098e) (w 0x22f418389b71ddd 0xd3447f81ef06e6 0x1e7c44a80c5132a 0x2adc28585f510ca))))) (q (q (q (q (w 0x18fc345849b1306 0x255c4ac869b01e6 0x31455f89949227 0x2a2457549298c7e) (w 0x2254293869708e6 0xe3c1c688ff1252 0x2564489895506ee 0xd4a34bc95701e6)) (q (w 0x216a396ca810e5a 0x18fc3348665098e 0x168449d466592ae 0xebc3588a270a92) (w 0x10fc226844b1362 0x130c34782d51092 0x198c18384cb099a 0x228c332829d0b8e))) (q (q (w 0x255439680e706a2 0x1a5c4758bcd06fe 0x255c34d80f30c7e 0x248406f800912b2) (w 0x37e090891102a2 0x3a4a079c2a31551 0x2b4c5d282e5013e 0xcbc1b08b8f02ea)) (q (w 0x18c4ac41218482 0xe4449088870002 0xd46130868b071a 0xd221fc4731599) (w 0x14cc590444b81ee 0x14ce553883c889b 0x264c21d81fd0e0d 0x198e31f8d768b43)))) (q (q (q (w 0xae2332c40f0759 0x64421a469785d6 0x13c04a472d87d2 0x1e7c1d088f8809f) (w 0x216e23985f0907b 0x45c089819b1659 0x225622089468337 0xe9247cc60f1499)) (q (w 0x2b8a489c6ab025a 0x2b3478449298c12 0x11ca4a3c60d164a 0x27a450d49cb92c2) (w 0xb1409b840c9403 0x3aa2162c321160e 0x3d8c6a887e709be 0x1a6c36743218e1e))) (q (q (w 0x1b3e0f78a34881b 0x1252509c2370be1 0x2145174a19819e 0x1314260849c948b) (w 0x26c46af89ce94db 0x82c2fb892694e3 0x365c6554a978c92 0x11162a58444954f)) (q (w 0xa0a554c3cb13b9 0x260a071c6ad01c6 0x214c342879f14ca 0x33c2fb868f198a) (w 0xa8432b82dc8507 0x214c42a897c957f 0x25f6301868f10ab 0x269c4c9853306bd)))))) (q (q (q (q (q (w 0xc0c662884710a6 0x242a299c32f0d1e 0x28244a0490b8842 0x1e6442c89a70f5a) (w 0xcc43508a670c3e 0x2bae0748ec29283 0x34c2277c4ef064d 0x319c18e4b2d840a)) (q (w 0x19423c8c0a30f22 0x177c41784b90c56 0x1a1c52788150daa 0x231a328c5ff0d0a) (w 0x8143d7482f87f6 0x214c3cf8b2c8f5f 0x112a463c8491362 0x288c251444b934e))) (q (q (w 0x10762b5841c9447 0x27f406889f51a6d 0x214c38c879f1326 0x147438283170d22) (w 0x2ea44c849f58356 0x2cc617c8ddc965b 0x2845b7ce510611 0x1a14598856b1546)) (q (w 0x67c56d8117132a 0x282428e8cbf019e 0x21444078719108e 0x2cc66de88530f3e) (w 0x25625a9c3fb16a5 0x163a5b9c9210002 0x249a5bec4d30a8a 0x11ca5c0c2050bf6)))) (q (q (q (w 0x144c6c44b8395a2 0x271e41089c6970b 0x2de65c28b7915f9 0x2e2e67c8c171231) (w 0x2532296c52d1275 0xb4410942238446 0xb46290893a8427 0x24ea290c6ed1275)) (q (w 0x1bac49d41c98392 0x1bb6379893a8dd7 0x24ea298c5311275 0x149449d45538aa6) (w 0x156e2ad893a8a4b 0x24ea0e3c1c71275 0x155449d41c38386 0x1386270893a8aab))) (q (q (w 0x24ea2abc5571275 0x15dc49d45518aa2 0x16462c8893a8aef 0x24ea272c4e51275) (w 0x166449d44e389c6 0x14be297893a8b33 0x24ea0dec1bd1275 0x6e449d41bb8376)) (q (w 0x73e0e7893a8373 0x24ea0e5c1cb1275 0x166c49d45a58b4a 0x167e2cf893a8b37) (w 0x24ea2cec59d1275 0x15f42bc45a38b46 0x74e2be81d28af3 0x1be2275c57d09d5))))) (q (q (q (q (w 0x15f437b46f38afa 0x14d62be85348def 0x3da20eac57d03a9 0x7044ea457d8a52) (w 0x24ee3008a9e8df3 0x38a4eac69b1d01 0x291c2d240e384c2 0x154c3614a9f8a5e)) (q (w 0x2e6661e83cd171b 0x2e762cf80b50b35 0x168e27281cf0b45 0x17825cfcedb0b11) (w 0x3aa1acc68706b2 0x79c12e4ba1827a 0x3bfc2a984389747 0x2eb62968b048873))) (q (q (w 0x2ebe00684b100e1 0x2eee22d87c70fc1 0x125dec5ff0d25 0x20dc33a40058972) (w 0x2f0e28e8dc4906f 0x21ac2da833513bd 0x1e662a487988b6b 0xfa4611812f0749)) (q (w 0x4c1458d170132 0xaec1608d8f096e 0x1c543c58999063e 0xcc43ca879b0f5a) (w 0x4be10289430ffe 0x266442f8ad50b81 0x2b56597879b130e 0xe8c0b880bd0e05)))) (q (q (q (w 0x7cc6a5862f074e 0x26045ae40bd8036 0x10d405186148c5f 0x269c4c98ae11d5e) (w 0xf944238853027e 0xd7209fc3370d1e 0x90419b893b1452 0xee40e484508c2b)) (q (w 0x28a632480b68e07 0x2e322dcc5b90d1d 0x1f8c2a74bc99882 0x1f8e5cf86948a9f) (w 0x73e0de81cf0129 0x1b6a4d2c9a50d1d 0x334a214c4290aee 0x11cc2f54b9f87d2))) (q (q (w 0x4a4096898c97a7 0x2f6e0c3857897ab 0x1a7c6ff80f90a09 0x19242dd86b31b8e) (w 0x11bc28985f70b4e 0x2f9620783aa97c7 0xa143958ea713b1 0x31ac6bf83ef013a)) (q (w 0x2f641bd82771892 0x20844c9877f1362 0x211c4298849134e 0x17fc1208d8b14d2) (w 0x268448d4bf38626 0x2fde26f8e389343 0xf940ad89a917b1 0x2fe60e380949353))))))) (q (q (q (q (q (q (w 0x35a5fdc3e50a65 0x35e2fe8afd08de 0x265a5fece4710a5 0x10ca41fc15b107e) (w 0x350c384831107da 0x234413b4bff99aa 0x31ec18c81a10876 0x264c3bf870917fe)) (q (w 0x64c42983ef07da 0x234612085ff1b16 0xd32600c5530d7d 0x3aba00fc01f003a) (w 0x4dc3324c038e26 0x254a191c3230656 0x147462142a7854e 0x314550432b8d22))) (q (q (w 0x30266e78ab4980b 0x303e316862b01ad 0x3312609c69d0d66 0x354451183350196) (w 0x16dc34788491362 0x34c260bc6470c82 0x214c424879f1362 0x12cc6ff8b669833)) (q (w 0x33142dd86b90196 0x1a7434f83a11362 0x260c42486850d06 0x180c5cb4c1b8d1e) (w 0x82c4934b978a32 0x81e1038be69847 0x31c08a818f1ad5 0x66e11c819b17a2)))) (q (q (q (w 0x8e610180d114b9 0x44c057809d080d 0x26543ce87510b0a 0x2be1ad82ef019e) (w 0x124e10586490925 0x8046a28b091275 0x24ee3248c228b0b 0xd1c6c98d131189)) (q (w 0x19044bb83a11362 0xc646564b09924e 0x10c18c831e97a3 0x15ac20e874697cf) (w 0x11c43e688368e8f 0x2a8c36986a30a02 0x1a5442387f11412 0x161a41bc56b0a1e))) (q (q (w 0x12cc2a740a5814a 0x20dc05081a30912 0x17bc2fa873909ce 0x163411b866d08da) (w 0x14042ed87df0b0e 0x3ec344835d05e2 0x1fc436986a30a06 0x214440786a5134e)) (q (w 0x143c5048aa30d22 0xc12341a38ad6 0x12cc24488c3008e 0x1b8c687871d0eea) (w 0x161c0d18729011a 0x203c2f787df0bea 0x214423685db0e72 0x1a44280823705e2))))) (q (q (q (q (w 0x1a94351866d06ba 0x1b4c34480fb01f2 0x1fc450485031546 0xe42b5850f134e) (w 0x255c1ec88ea8347 0xa3c1458a1e89cf 0x68c42389d6851f 0x21fc1bf88748347)) (q (w 0xe04459454f81c2 0xf34483468990ea 0x153c550471d8782 0xfec47586890e3a) (w 0x232a2a7c1a307e2 0x1a2637b8221139a 0x247238ec38b110d 0x1a26364871d0d12))) (q (q (w 0x221c5178b79125d 0x1a2c042856b0d12 0x214c3cf8911117a 0x143c2a7832f0d22) (w 0x153e0d183fb07e2 0x176634185d9194d 0x28243f8856b0a02 0xd5e1ab85028d13)) (q (w 0x1fc441086891e5e 0x17fc34a88471092 0x143c2a787df8482 0x3a422a7c1a30ad6) (w 0x15ac287854f01ee 0x20de30888bc8a9f 0x15ac287841d1e7d 0x211c3f88d9c9197)))) (q (q (q (w 0x68c287856b0d22 0x1f5464d861a923b 0x2e6c6d985471a1e 0x282423d85870b1a) (w 0x15ac3f885010ad6 0x247413a82730dc6 0x100c1f888cb18a2 0x1dfc37a854f0802)) (q (w 0xd5c428880f10a6 0x68c34888470fe2 0x1bfa30dc50f0ad6 0x9bc18e81ff1796) (w 0x10042b586e2863b 0x210c48f8b9a9197 0x11ec0f085870b1a 0xc7462482770dfe))) (q (q (w 0x140c28080f906b6 0x3144394878f1196 0xd5c200840307e2 0x36743a3431d8ad6) (w 0x1bd42a781a3063a 0x203c429877f1092 0x1a4442387f110a2 0xc7630d850f0ad6)) (q (w 0x17d461f85cb1771 0x7bc15e847b8c0a 0xd6c68185ee857b 0x7c414b45ef846e) (w 0x1f2a15ec47b057a 0x11c40f086310b62 0x9c43f8850113be 0x153c33686cb0bde)))))) (q (q (q (q (q (w 0x1fc41ab88530efe 0x18142fa81a3108e 0x28420e831d0c12 0x1a44428880f0ad6) (w 0x12e415e447b8a1e 0x3af426b809b0b0e 0x1f2c0f78a410faa 0x14041ad847104e2)) (q (w 0x329c35286a30a06 0x15ac20e80a108f6 0x153c0d1840107f6 0x214c3bf878d1412) (w 0x211c3f88851101e 0xc74304850f0d22 0x1fc418e86090dc6 0x15ac2878691108e))) (q (q (w 0x26e2a781a30802 0x1b1a052c0a50b11 0x292c44342bd8ed2 0x68c1f886f50136) (w 0x107606f86c6863b 0x68c2b5850f0fbd 0x29432387ee88f7 0x2e6a26bc90f0df6)) (q (w 0x11c42c688d701ee 0x1fac3e7866f09ba 0x15ac394870f143e 0x2943d98b9a8a9f) (w 0xfc42b5850f0b12 0x161e0d184010806 0x22622c6ccb1120d 0x3d122c6c58d076a)))) (q (q (q (w 0x161c29f85450172 0x1fc4504880f06ae 0x224423884910a2 0x143c1bf88bd08f6) (w 0xfc449086cb0ad6 0x2e618e89570346 0x37ec45e867110d9 0x2e4490895706fe)) (q (w 0xfc418e856b0a1e 0x67c71a40b98346 0xdfc44588c101ee 0x1c6420f89250702) (w 0xfc4287869110a6 0x2e605c831d0346 0x1a242ea85db1e5d 0x2084200840317e2))) (q (q (w 0x107e2b587f106ae 0x29442480b90a02 0x211c3f88851101e 0x143c2b588eb0d22) (w 0xe0444545018346 0x67c2808dfb124a 0x68c1f8856b0b12 0x203c4238a09063a)) (q (w 0x23ac287869110a2 0x11ec05489b88a03 0xdfc44588c101ee 0x14042a489250702) (w 0x21443f88719101e 0x143c348884710a6 0x100420183f10ad6 0x23ac05c831d0346))))) (q (q (q (q (w 0x141c1ab8a9288f7 0x1fc438c880f0152 0x214c42880f7134e 0x2304348888b108e) (w 0x143c492837f0702 0x2a420f85068a03 0x2a63f8856b01ee 0x18c423887cd0fc1)) (q (w 0x151429f88430bb2 0x23ac05c841f014a 0x214440788490d36 0x37ec0d187f106ae) (w 0x143c34888471412 0x1d1c2a7441f8ad6 0x221426b86050a8a 0x21f443988a705a6))) (q (q (w 0xd6c51d89210702 0x2a420f88d70ace 0x1dfc4d8880f1bf6 0x21443f88a090e32) (w 0x1a4442388531092 0x14042c684010a1e 0xc7447580b908f6 0x68c1f883fb0806)) (q (w 0x21dc70740a98ad6 0x221a05cc87d10e6 0x2e6c2c442d38dea 0xc744ab441f814a) (w 0x1d0454880d4863b 0x2adc00d862b0fce 0x26c442387f115b6 0x1e7c1a386911092)))) (q (q (q (w 0x140a238c69110a6 0xb14488447b81f2 0x11c2162c8a311aa 0x37b420f85450a7e) (w 0xb4c081831d1bf6 0x211c4288a09101e 0x1004054832f0d22 0x15ac0d183f10806)) (q (w 0xfc447440a98a1e 0xc7619787be8347 0x1e7c083c1070ed1 0x175c1788bde8803) (w 0x1b4436984370d46 0x269c50487bb0fca 0x3ec27d8795130e 0xfc456d88450692))) (q (q (w 0x16c497441f865e 0x3b40c685130246 0x21243f484350d22 0x261c4bb89a70f76) (w 0x22f418e88870f2a 0x255a238c32f17c2 0x253442988e90802 0x24bc28985fd0d22)) (q (w 0xd1c4a281ef146a 0x31429284711122 0xc7444380a9083e 0xcbc5f088bd0a66) (w 0x3ec7b1440187e2 0x214c4d389930fd2 0x1b3c4a2441f908e 0x135e1978891068e))))))))) (q (q (q (q (q (q (q (q (w 0x24bc26b80dd08e1 0x107c348850b0a26 0x2f8445e84011146 0xc74443832f0152) (w 0x2a14759440187e2 0x255c488841f8aa6 0x1a4427d8b6b0f62 0x269c46a83f11996)) (q (w 0x21244eb87951412 0x257c10944fb92ee 0x1b0c35f857d0012 0x1ab4621855314f2) (w 0x25d2109c5f500b6 0x10cc21a82e30146 0x269c3f487e501f6 0x28e4c387bb0f2a))) (q (q (w 0x942280ca4512bd 0x254434867d0536 0x10aa128c1cb0376 0x48c1ca8ceb0a02) (w 0x17fc2f643958d16 0xcb445e82f705f6 0x2acc1ca805900b6 0x10ec1f1818d0586)) (q (w 0x17d4216830b0866 0x16c4e183068587 0x14e2fa868b00a6 0xe540e181bb0271) (w 0xa1a17bc0531566 0x33ac164825104fe 0x1404051842b07c6 0x14c2fa832f04c2)))) (q (q (q (w 0x42448882f70586 0x217c3dd8795134e 0x24bc27d8959130e 0x142c28b88870a26) (w 0x21244eb868f0d22 0x10b41a088d512ee 0x337c4db405386aa 0x28e2fa868b060e)) (q (w 0x28c109805312ad 0x144c443892f09f6 0x2354348868f0a2e 0x14e4bb884913ae) (w 0x4262a98a850d7d 0x13a128c5a71289 0x4dc004829b10d2 0x228c1e18e2d0756))) (q (q (w 0x2d2c5ac842b046e 0xf944d387191222 0xc74423885307c6 0xb4444389d701ee) (w 0x17d446a850b0a52 0x3c3c345830712be 0x228c026831c809f 0x13602988d5104e)) (q (w 0x2acc08081890765 0x166425383950542 0xbc24e807709d6 0x17d42be846314da) (w 0xd1c06281ef0012 0x134443805b132a 0xd0421683550856 0x257c02988d5065e))))) (q (q (q (q (w 0x13c787868b060e 0x63452d81ba809b 0x3b450e87e88313 0xc2c43481890246) (w 0x23541fe82128313 0x1dac423886d13ae 0xd743d189a70f4a 0x16c0c48287046e)) (q (w 0xf942fa88d5065e 0x26ec062803312ae 0x626029899703de 0xf940c4831d110d) (w 0x3c3c027804d1222 0x136345895f060e 0x2352027c1070d7d 0x31fc3cb41898442))) (q (q (w 0xfc4621888f0616 0xcbc1a3853303de 0xf1434788531326 0x2fec488818911aa) (w 0x3452109c053009a 0x235410988a3020e 0x4dc434421380a6 0x129c15082d5075e)) (q (w 0xf0c004807d1046 0x305c60d422180be 0xf8c11088a3050f 0x7bc0fd820f04fa) (w 0x26541a38533018a 0x2fec488821312ae 0xcbc1a08945009a 0x29aa026c05311aa)))) (q (q (q (w 0x15244ce852503b2 0x84e35c87f90a7a 0x20840f081db093d 0x88c2fe868f108e) (w 0x28d449788d50c7e 0x281456041db83de 0x24bc0ed821310be 0x14c4138887146a)) (q (w 0x16cc130821103de 0xdc4c841db809a 0x255c2648e051416 0x7bc02688d503b6) (w 0x3d642c540379146 0x14cc42983ed07de 0x234455a8eef0d1e 0xdc45e41db9b2a))) (q (q (w 0x14c45180cb03b6 0xde00d81ef009a 0x8820edc05f1ef9 0x76c2fa853307c6) (w 0x39b20f0c8d5009a 0x8d458f8af30162 0xbc55f84a70cbe 0x84e1e1846900fa)) (q (w 0x17c0f082c38012 0x13446a842d006e 0x3b7a01bc1ef018a 0xdc4888bfb0bea) (w 0xde02688d503de 0xd22026c053165d 0x14c197804d006e 0x17d44fd85ca806f)))))) (q (q (q (q (q (w 0xc5c1878708809b 0x7860fe8ef280a7 0x3c3c33c84631271 0x29f42e18ab9094e) (w 0x300427c863f08a6 0x139404a42c9928a 0x129c2b1859685ab 0x251451788bc85ef)) (q (w 0x100454b8bf3010a 0x15f44b542fb806e 0x18fc35c89530a7a 0xcb63078ab5149a) (w 0xc00c8297057d 0x1eec22d878506f6 0x2b543e387e70f16 0x1fe42a5879b130e))) (q (q (w 0x2dd454689cd0416 0xcc488832d128a 0xf84197847905f6 0x10b43568341055e) (w 0xdc6bf88a31aa2 0x135c5bf88bc85f7 0xdc17d88650f3e 0x50c34b8f5885f7)) (q (w 0x32140fe8e971b2a 0x264c45e848317b2 0xde40a1c78d0f3e 0x28a1cac865065b) (w 0x1a3c1ca88d506f2 0x23fc451885f140a 0x231c34740a385f6 0x22f43458945060e)))) (q (q (q (w 0xff666f8ab4872b 0x86c6d38ceb1aa9 0x1fe431f85cf03de 0x214c3cf84639b2a) (w 0xe5423083fd1b16 0x28c4518525117a 0x83c0fd828689af 0x1a3c429879f1a62)) (q (w 0x23541bc84d6850f 0x2226bc2fb11fe 0x10842be8a950232 0x1ae448889590a7a) (w 0x172431f8985156e 0x11843478d8b0bea 0x22f40a1839510a6 0x23fc05184d706f2))) (q (q (w 0x28e29288a305f6 0x22f41838a7501e9 0x2b5208cc9450d16 0x23fc01b8b750416) (w 0x114c4a2811906f2 0x155406e8dd5152a 0x3b02051c5250146 0x25f42aa81c301ba)) (q (w 0x21244d882871146 0x3c3c49d868f11aa 0xa1e051892f128a 0x2bc448885fd027d) (w 0x25217dc2171976 0x92c13f81cb0376 0xde447f832f05f6 0x144c3488847134e))))) (q (q (q (q (w 0x13e40048edd08e6 0x28c497852517de 0x17f401941bb850e 0x35444c64033827e) (w 0x7dc06589b10c9a 0x33144248b610412 0x72e197868f0606 0xa9c0e585f51ef9)) (q (w 0xabc1f080331222 0x1ab42168341006e 0x23fa019c6291146 0x129c01981cb86f2) (w 0x28c49785510aaa 0x8244c64033850e 0x26c4467834d1afe 0x150c34288210f3e))) (q (q (w 0x211c42988490a96 0x3d2c56d85fd08de 0x144c59a869116da 0x7642d9892f08e6) (w 0x92c28987f28497 0x2406280dd1146 0x1a2c0198bef0376 0xa1c051892f0a4a)) (q (w 0x6ee5bf80368067 0x22f424181430b41 0x23b431282568497 0x2476e821b0eae) (w 0x155406e8bef09f2 0x12bc240427f8a4a 0x303c23787e1096a 0x214439c892f0a26)))) (q (q (q (w 0x95c3ab42a78d1e 0x13c40048f850436 0x1fe4153846308d2 0x9fc4518d951aa2) (w 0x6ec47f824b11aa 0x214c424879f1362 0xcc45e8eef0d1e 0x40c29280a3050e)) (q (w 0xc4420440338d16 0x26940ba83f30632 0x3bbc3da851f1622 0xd340f78ab5125e) (w 0xdc1308395197e 0x1ff4067819d182a 0x1942051c033110e 0xd3410182631362))) (q (q (w 0x331453488210f3e 0x17fc42388531092 0xe542d980a31b16 0x6740678261182a) (w 0x4d2051c033110e 0x9140ba876f0eaa 0x5c2ef810f028e 0x2c346a880050022)) (q (w 0x26c473882111b32 0x20844c987190eca 0x211c4298849056e 0x6743478a691306) (w 0x32fc4b188270506 0x1a1c342834d03be 0x1e0200bc0cf0692 0xd340f780170bfa))))))) (q (q (q (q (q (q (w 0x251405188bd019e 0x1ff401988870506 0x84200bc033110e 0x299415b810f0022) (w 0x1a145a086b301da 0xd241f188ff03be 0x10ec4138963069a 0x1e7c38c89b1161a)) (q (w 0x368c42988491326 0x67405188bd002e 0x460198887019e 0x19a200bcabd0011) (w 0x12a455a81db087e 0x24441a3854d03de 0x2564342869f0d3a 0x2adc35c86b3130a))) (q (q (w 0x184456180170c7e 0x38a2051c8a30d5a 0x1f641a481c7018a 0x10520a3c6b30d0a) (w 0x383c1e18e290372 0x23fc0a3863f03b7 0x244446a80370856 0x28c4a288551b76)) (q (w 0x214c424879f1362 0x155401988871b46 0xd041cd80111146 0x28e216868b0066) (w 0x3d400f8b8516cd 0x21241d088470fe2 0x1a3c429879f12c6 0x3d40ed88bc81eb)))) (q (q (q (w 0x1ad429b88430666 0x18fc32387e10d3e 0x26cc6e3805f028e 0x1e7c4d8891112c6) (w 0x214c424885511fe 0x169c34788d5006e 0x221c4a2895f152e 0x4445185550066)) (q (w 0x3d442e740f58146 0x8a45054147849a 0x2410b814683b7 0xcc447f891103b6) (w 0x14320a3c63f065e 0x10ec35a810b020a 0x84426f82b70d3e 0xd1c4c985b31d5a))) (q (q (w 0x258c0a38cc501a2 0x214c3cf88491362 0x22f434788470fe2 0x3b94019888701ea) (w 0x18fc45e80f503b6 0x17f4526892e820b 0x28c31f81050bea 0x85c51a410581ea)) (q (w 0x2b0c49780090217 0x12020a3c5f50bfa 0x28d4497851f08de 0x7bc2a684ad0966) (w 0x26c439c83470d72 0x1a1434f869d0f3e 0x260c429884910a2 0x22f408281470d1e))))) (q (q (q (q (w 0x28c0088033110e 0x3c8446a401181ea 0x44130839a8147 0x10b41a0868b0066) (w 0xd046ea839a8023 0x3682019c261085a 0x312c44781a51b2a 0x203c01988a30a92)) (q (w 0x214c42889930f3e 0x44345850f13ae 0x26c4231403388c2 0x362c42988490f3e) (w 0x6c4443852907fa 0x173a07ac4610022 0x129c32b810599be 0xcc07a88a30abe))) (q (q (w 0x2312019c8d508c2 0x26c41a3801f102a 0x214c42486410f3e 0x4643478927096a) (w 0x1a2c4a2830704fa 0x92207ac0110682 0x9e413882eb0bfe 0x66400a800f0572)) (q (w 0x350c6428bd90e7a 0x1e343bf81431ce6 0x98424180111326 0xcd4199834d0376) (w 0x2ab20a3c1fd068e 0x219434786b30bea 0xd1c342814710a6 0x3d401981fd08c2)))) (q (q (q (w 0xce008880104c2 0x2ac25382350011 0x17c3ec8629016a 0x18fc4518e290946) (w 0x126429e853f0a8a 0x293c48880c50d66 0x2c8c4cb834d0d0a 0x3bbc13080f50b66)) (q (w 0x23fc42489b10a32 0x1e7c0a388d50376 0xcc4978f2910a6 0x37416141df8022) (w 0x27f4451888700be 0xcc41a184991222 0x98407a842d0d0a 0x1c644c985191dde))) (q (q (w 0x214c3cf814711aa 0x44019892f1e52 0xb0a114c1df03de 0x2f4488823580be) (w 0x126425c853f1146 0x3d421686b30d6a 0x211c3d6851904c2 0x51c46a88491362)) (q (w 0x24bc79488530f3e 0x3140ef81ef0022 0xcc7778229198a 0x228c0d289d08497) (w 0x108436d8565046a 0x1a6c35089591222 0x8a466280c50496 0x23fc46a81df03de)))))) (q (q (q (q (q (w 0x1e7c40781bb028e 0x3ca428c885310a2 0x3d4019892f1dde 0x1ab400886f304c2) (w 0x2742019c42d0d16 0x1a8415a880f02f2 0x28e438288511896 0x24bc28c86910e26)) (q (w 0x442a481a5146a 0x140a07ac033117a 0x23542bf817502f2 0x10d45be83e30442) (w 0xcc45e80110e0a 0x1a1456d80c50d3e 0x214c4c988470fe2 0x214440788491362))) (q (q (w 0x38e42bf41478d22 0x2f5c28141bb856e 0x1cf421980bb07c6 0x14446a81f70376) (w 0x51c0d58199110e 0x1a2c35680110de6 0x228c01988bd085a 0x256434f81ef01ea)) (q (w 0x1a1456d801b0d36 0x214c4c988470fe2 0x14634888491362 0x3d60198a351179) (w 0x3d4497851900a1 0x331a028c1ef0022 0x34400282111666 0xcc2f489fd12c6)))) (q (q (q (w 0x4451c85450a7e 0x1e7c4c988471042 0x26c435988530e32 0x266a07ac6911092) (w 0x1f1c38f820908ba 0x304c2378d4f0946 0x18fc4a685fd01ea 0x15144d887390d66)) (q (w 0x28e442488510a7e 0x22f400885190d22 0x1e040f785b30066 0x3d60f78033117a) (w 0x3d435080511221 0x44400834680a3 0x2ab435940f580a2 0x147434888491362))) (q (q (w 0x18742308379110e 0x1a1401988bd0022 0x51e07a832f11fe 0xb940028f610bbd) (w 0x6ac6e987350bd2 0xcbc34385b313e6 0x208429f83350666 0x17f438c8993108e)) (q (w 0x1acc31f81db002e 0x1a1451c88491362 0x1a44429879f01ea 0xcc45e80110a32) (w 0x386a0ddc147125e 0x6ec39e801d001e 0x18fc0ed80170bfa 0x26c439c834d0d66))))) (q (q (q (q (w 0x212442885490f3e 0x14643488a3910a6 0xccc19a8147125e 0x4402880f50d0a) (w 0x353a00bc033117a 0x19044d88b090b6a 0x1a3c4c188471092 0x1465cb86030a8a)) (q (w 0x3d0a07ac01f08b5 0x1a3c42388490b6a 0xde469e8886828f 0x23fc07a81470b6e) (w 0x1acc01b87c70a8a 0x22f46dd8e010d6a 0x5c4a280510066 0x275c00840f58022))) (q (q (w 0x152460b86b8828f 0x31421082211146 0x256448888ff03de 0x235401b83470692) (w 0x36ec342869b0d42 0x21243cf89b101ea 0x5c4a2814710a6 0x460088033117a)) (q (w 0xf6c00bca8513ed 0x235400889571146 0x3d61bc88bc8067 0x1e7c65f87ff110e) (w 0x2514019803711fe 0x26443e8414790a6 0x51c48883c51752 0x23540198c4b07c6)))) (q (q (q (w 0x214c4c9801112ae 0x33c1bc88868067 0x224447f8e8d0286 0x2514429879f0066) (w 0x199c2548b66828f 0x17047218603003e 0x1bdc31f84210eda 0x228c1e38a7b1156)) (q (w 0xccc19a88ff028e 0x273444889110d0e 0xcc157820b113e 0x214c424879f0742) (w 0x444ab842d0d16 0x132019c9d7128a 0x2cd447f8b2f03de 0x18242fe8473117a))) (q (q (w 0xcc008895708f2 0x1364eb88530f3e 0x444ab87690b91 0x24bc23085f50b66) (w 0x23fa026c033009a 0x337c18188d5065a 0x214c01989b703de 0x72a0a3c04d13ae)) (q (w 0x72a0ddc04d0606 0x8244ce805319aa 0x214c4c9888f03ee 0x6ec28c8f4b13ae) (w 0x23520ddc147125e 0x444ab81bb14fe 0x381448841bb8066 0x23546d08b9f0a7a)))))))) (q (q (q (q (q (q (w 0x22f40a18d950b16 0x51c49785190376 0x6944478c4b05ca 0x264c019801112ae) (w 0x214440788530f3e 0xbbc4cf414393ae 0x6641998335001e 0x7f474b827904e6)) (q (w 0x350c64289cf17b2 0x2cd20a3c8bd0906 0x265c47f8d211a22 0x143c3cf80330606) (w 0x275c42989930866 0x6ee0268a69035a 0x122405d85830a05 0x20542b780470692))) (q (q (w 0x7bc0fb8209133a 0x2cd2023c71f0f8e 0x23fc34382ef093e 0xcc18183470376) (w 0x1343cf88471042 0x275c42989930866 0x72e40589108377 0x6b40dd80471c4e)) (q (w 0x1fc42d98a690332 0x40c4288739108e 0x143c4f0892f08e6 0x3bc446a814704c2) (w 0x444ab80330ac2 0x264c3cf877f009a 0x72a023c9d710a6 0x2d2c47f41ad973e)))) (q (q (q (w 0x2ec2378b35048e 0x20542b783491336 0x7bc0fb8209133a 0x1c7c3e382610b66) (w 0x265c0e540bb8ee2 0x6b402981bb8176 0x143c0a38047061e 0x3bc4239892f11aa)) (q (w 0x50c451856113c2 0x444ab80330206 0x1e7c4c98847134e 0x214439c88530efe) (w 0x14a0a1c04d13ae 0x6b477888d513ea 0xb9406788a30ac2 0x6ac21a89fd0e0a))) (q (q (w 0x444ab80330a3a 0x214c38c879f1326 0x5e46b641ad93ae 0x5e60cc843502ea) (w 0x320420480bb132d 0x269c008895706aa 0xc3c23a88510e72 0x14640bc8053062e)) (q (w 0x50c308861d125e 0x1dfc02681470066 0x264c0d688870f3e 0x275c42387f110a6) (w 0x23fc05d83028397 0x1ce44d3801112ae 0x14c187847510a2 0x1874497851902f2))))) (q (q (q (q (w 0x51c01981430c22 0x221c3cf877f009a 0x1fc44298993035a 0x228a05dc9d7108e) (w 0x2ec0e58c4b0376 0x444ab830f00a6 0x11d44288739134e 0x1874497851902f2)) (q (w 0x51c01981430c22 0x221c3cf877f009a 0x1fc44298993035a 0x228a029c9d7108e) (w 0x24bc0298cdd008e 0x264c01981470c3a 0x275c429877f0f3e 0x6b44438143009a))) (q (q (w 0x11bc7328974808f 0x1844497851902f2 0x3812029c2610c3a 0x2e7c48883c5165a) (w 0xb9402988bd0b16 0x6944478c4b07c6 0x23542648d151146 0x6b44438143008e)) (q (w 0x1fc44c98739009a 0x275c423885310a2 0xce00889570066 0x1e7c3a28211132d) (w 0x331442980d30196 0x86c2e585f50d1e 0x14945f7800903b2 0x310c198873b110e)))) (q (q (q (w 0x381460088a31222 0x154c2d984c91de2 0x235400889570066 0x30045308c42808f) (w 0xcc44cb89bb150a 0x1eb400889570066 0x214c3cf88471412 0x1345b48910809b)) (q (w 0x444ab85530d1e 0xc1a029c03311aa 0x1a2c02980bb86f2 0xde023803711fe) (w 0x2354008841f12ad 0x1346d140478066 0xdc44380471222 0x11e2a986c6806f))) (q (q (w 0x1360ce80cf1421 0x14e429883d1091 0x17d418382530bd9 0x154c34580530d1e) (w 0x2dc00889570066 0x37120a1c0370416 0x51e28582d11e1e 0x51c5e481d70285)) (q (w 0x18fc3b489fb0416 0x444ab83c713ee 0x23fa0a1c033006e 0x29ec62181430802) (w 0x444ab80370066 0x127427086668287 0x2459b84f50c6e 0x310c2be805b0592)))))) (q (q (w 0x145c200888712b2 0xabc448879b1332 0xc1c2fa8691016e 0x14c3478f0f0d16) (w 0x154c01b863f0416 0x16cc00889570066 0x5e631b8616828f 0x127402a805b01d5)) (q (w 0x199c270845f09f2 0x51c47f825302f2 0x1a3c2fa83071e1e 0x16cc10580b700a6) (w 0xcc2a983410d16 0x444ab8037055e 0x255c3b4863f0286 0x538022))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523808833),(2,4095668131704727093292),(8,68727597441077),(11,139100838666284),(15,169329421623301),(16,1139540462862295221),(17,62870636617056572025176197),(20,125357748953229),(24,1121466134257213464),(25,66526963572789),(26,1396185707433091094),(27,66524815990828),(28,572010483151200281),(29,102816485286045),(30,487341180581001594229030419938518910820393),(32,3542139695506580029456),(35,139104060145760),(37,12987079838376688615449),(38,2398342471100536168473),(39,11364347410012675956789),(40,37783433413502233599352885),(41,8744729571270297395253),(43,4686036000204541804589),(46,70126147119322284827148440),(47,102815948365981),(49,1148483880039546905),(52,90673421170501635002310673),(57,38388006895661207014055961),(61,66498484090639526938181777),(64,292766415063326745),(66,1630311),(68,1693419986250965033),(69,136905037226185),(70,222654191878160),(77,9334624524976672661545),(80,12986944728738331500553),(81,125907236061228),(82,12986944728738600517649),(83,58492035665299827319294999847390879761),(84,69827109330999),(87,20937125944132914095489913823607103513),(91,544994935452770340),(92,5608481266640972120088),(93,1117018064195625065),(94,3501383072076922298809804897063937810307973141),(96,9187509983536232071320),(97,15237235799160585879571),(107,544996034964373577),(108,139100906020908),(109,196266382737444),(111,130304744882234),(113,631404130275322658181872099353),(119,1396146123604959251),(121,842269348928454819),(122,12282175528),(126,1441221706257014815),(130,129757741613229),(131,1387247789356277813),(132,140754467684396),(133,125907571646627),(140,1026913082137935925),(142,70124191552762045392953493),(143,309515537891821253384846254088),(144,3457018417376734261557510067379293882989871108),(151,17946687563778679215095556950907494428),(152,3800484180133618819113),(153,206716307021897),(159,4612231011161266937911),(160,115466435870718984442069041),(161,842259450101768245),(162,693274532771876569179268227080),(168,1139541010469617722),(170,1391648022005620768),(171,6973679997415737983125),(172,309515538777264968922904731673),(173,11437445232199628939305),(179,4612231009513542885417),(182,945892580172179104599559045151),(185,114861087508177387602157604),(190,77078318979195461024882713),(193,10403119255),(196,140754468429868),(201,4464575970687882534953),(203,125907840114851),(205,381130873575051144230966258209465569443844),(208,1441187617638162449),(209,13909417057456000344119),(211,36573252963065920345186329),(215,7139648369266013065187985455300624),(216,4612231007312975994905),(217,29016581061176261829951504),(220,88521357631584),(222,106113677910112),(225,88521223381088),(227,88521223315552),(228,106113677893728),(230,12953264180),(231,106114550341728),(233,864779649611399265),(234,7084274890716094791777),(240,36573252999091418627940393),(242,124825206662251983023669283),(245,57430913249740347497693287),(250,136904567234724),(259,89464348029135995418124293),(265,4645147224734983510237807119597701),(266,846776247090700445),(268,8707705475438841536675),(271,842272647731814502),(273,1062975417752035430),(274,99517145063586),(281,2576175541247500696895485374701597),(284,11363442076524398977029),(292,30829600855720030204313616),(295,92919941062758),(296,15301664867),(299,100616522457190),(300,100617059360870),(302,783718705347706983),(303,819750800968704103),(306,15200513451097743081492),(308,14648101932350692278276),(318,125356406538277),(320,16711884896),(322,4649079464410648657936),(327,27203635112165480195145744),(330,562195986046418829164042496053483441258531),(338,1058452027922145455),(342,584378427639960483573290868876),(350,139102986403940),(354,8117436684470956949532),(355,6641512482406396600349),(358,71636086715060426458071173),(359,3283813213184631152665),(360,14564270176),(361,684616970469646391),(362,941362834717261920),(368,933444570951395669633736704016),(372,13134969048988400787492),(378,572025880273846297),(379,9335106446974669529236),(380,10330573032681254363156),(382,100067035119783),(383,16711688216),(384,4464566965137224048672),(386,584378729834503880285938278503),(387,136354744041577),(388,19345137664825822487494672),(397,10330573032681254363144),(398,544969643463712793),(399,89464348029142593159110664),(400,4237577169921814805386452057452831043553001488),(401,7121289991998049427613),(403,1121522214451314790),(405,13873109107630494654489),(406,130872972170701066530562077),(412,14500536991908744052740),(418,4612140924325849374761),(424,2039977),(427,12617996333165046063155),(428,108202698242185890940477463),(433,1387137825308352517),(435,563003833450930196),(445,1441187618577834029),(463,156683964022804),(464,3416421),(467,11585104749883287748634),(468,584365431650461100515561529484),(472,1067482316921069722),(505,38387859281182818901925913),(506,15385147564608570368041),(507,1783460091014864912),(511,15369281580),(512,4686017966014957264941),(514,1788098380413870105),(515,38083524784860919274651664),(516,38083487868852574695440400),(518,1720444885033402430),(519,106115691405456),(521,106115691372688),(526,1139531664620781626),(532,1153061704621613152),(533,842268249416818790),(539,11806208975237772714001),(540,140754468773984),(544,11585127269531094720547),(546,1711436583045275677),(549,1860056469052252185),(550,1153058407294640230),(565,4464548944141980303385),(568,6267799402360057175853638575628333),(571,36573732614434585961635865),(573,1540282755513245715),(575,36573843294901777333518361),(577,92363339210797),(582,940928126220059082455077281833),(585,309521583554027071049585500185),(586,3246874684091592286228),(588,37783433413503882866917405),(589,572025880273846360),(591,13208413748962376884262),(592,1031428780823322797),(593,4021867644610805334060),(603,881503981245039526144649830436),(606,128452353245149422426816524),(618,15237474508084322050083),(620,16040419431),(621,4612231007314519744541),(623,1837537374759501869),(624,114912724066400),(625,114912723607648),(626,114912455172192),(627,103914385932340),(628,16040960204),(630,12282404984),(631,1153058409173778534),(656,141304224751712),(657,77380439924791254722256992),(658,14563876960),(662,136903761928288),(663,119310501748832),(664,136903761535072),(666,1117012018022514785),(668,15054241089929949388845),(678,3911142140323983622172),(680,14832738400),(681,16980353120),(682,14832345184),(683,139103053652064),(684,9297978736455878959163),(685,139103053258848),(696,15054254600733059719213),(697,93089243672388583548985360),(699,140202699120736),(700,14966571105),(702,120959769190533),(703,940872212109508208661860032542),(706,309516143387771241327747211289),(709,1072075721021270115724938166301),(712,122610378874976),(713,107599010086637867270250537),(714,12952993816),(717,9445732885817342951520),(718,8191345279406278180960),(719,9445732885817342558304),(721,77379443782593027605930080),(722,9445723876418527690848),(730,124836238139504072373739557),(732,4612231013362907783204),(739,15906676909),(745,131407344443495),(754,131407277252710),(755,128106528039079),(756,940927521757234846281584975897),(757,130857454583910),(758,130857454321766),(760,127556637737062),(761,130855172620390),(764,84628054184644544429211665),(774,136904835899494),(775,128108474212454),(776,128108473950310),(777,94905178264187172429381674),(778,255037713276658311368978759705),(783,563000534916046868),(784,9335174027359237701696),(785,1049464070926041191),(786,1117020814115668071),(791,4612231011163414421533),(807,140754468479133),(814,1148557008569901229),(817,1153060605781303405),(818,869298094726135952),(821,1067482317055287450),(825,16711589942),(828,140203773485158),(829,1153060608667033757),(830,140203772993638),(831,131407344418919),(861,4612235516959917588512),(862,4464508418343209115689),(870,13872496534516341743641),(874,4612235524109629186089),(883,8707894637614615404564),(885,141304358510688),(886,141303955857504),(888,1157564200911634496),(891,1157564758855516257),(892,9335043399328464052364),(893,4686036011203349413976),(894,213862125879372),(895,216056316706820),(896,7564011834922329342092),(897,77378373754335464418156640),(898,544983937785921568),(899,71946574880161485753076496610791489560),(900,217706389553168),(901,11342651444),(902,224852409729028),(903,224853215133712),(904,4807512974381951388001302459089029),(905,21542936664),(906,3481897),(907,3514653),(908,3547417),(909,851283137400242204),(910,12953395224),(911,3252489),(913,3219725),(915,3350797),(917,215507366297616),(918,1441187618846138397),(919,220455168622608),(920,15827531609519291531283),(921,208922041360492),(922,1441205211434975257),(923,3481959),(924,3514697),(926,1254504710997364850692),(927,1139514070354870336),(928,3350805),(929,562166742929010381615983158689588224147472),(934,206716307046425),(935,2048741269480400219812491260272662),(936,3514649),(937,84628386370159656615223316),(938,3219739),(939,1058441031329284259),(941,12953264182),(943,1148521271623278762),(945,139101174464608),(946,3547421),(947,36573991003988746660323369),(948,16980484196),(949,3416379),(950,107605761626497342771732516),(953,1693419987123118105),(957,3449129),(958,30528070435645666550423577),(959,3547433),(963,3416365),(965,3481901),(966,3547437),(968,14610042008051426533401),(969,14905257468874591666192),(972,38388006895661207953637405),(975,3547445),(976,1153060607593242781),(980,140754200338633),(981,3547447),(982,3383611),(983,250090486259217874363533697032),(985,1540282755513245721),(990,1139536613564973213),(992,21542936680),(993,115460828326234054130933825),(994,238056481660964),(995,3252549),(1000,139102986403884),(1001,544965795038601241),(1002,216061149134924),(1003,3252585),(1004,842273747243344016),(1005,138554371768365),(1006,1153061705292832870),(1008,217710416576588),(1009,36573843403010711197777952),(1010,1396149973036736550),(1011,224307486343244),(1012,1396149973036736534),(1016,3383639),(1017,1116992769052024852),(1018,1693419987123380249),(1019,463910897484898329),(1020,1783634368037486621),(1021,102266795630643),(1023,1387164214527172649),(1024,20737630305),(1025,4686035998007867187225),(1027,1139536614571737276),(1030,1693419987324903449),(1031,3514721),(1032,562167574122539872643765533257642019012612),(1034,218256615301124),(1036,37783433354926297895436300),(1037,3449189),(1038,4464580469338432282644),(1040,3383655),(1042,15906717917),(1043,1387138925356883993),(1045,109961364316249),(1046,11363649243207575085076),(1047,130872271239496351332393015),(1048,1058450378654703779),(1051,128108473401384),(1052,208915733127260),(1055,31132238197548901632122916),(1056,544992186539212836),(1061,11585127269531094761514),(1062,77075920906967278381351015),(1067,3984960646211776692265),(1069,127556771954790),(1070,103366643785891),(1075,15705120965),(1077,1787984580960362514),(1079,10330573028283274960916),(1089,1148547663123529830),(1095,1441205211434975261),(1096,1387164214258737197),(1098,6368991071057130144741433542836228),(1099,11437481259347111985199),(1101,140754200363104),(1102,292766415063351321),(1103,1387164214527172653),(1104,238047958835236),(1106,119697676230353641114648621),(1108,94019519832167),(1115,436884901942714393),(1117,36573843362455771744149545),(1121,22064925534484117701410825),(1122,14611532742962956738636),(1123,13909408037059317538845),(1124,31435871586986662495068196),(1126,31435871586986662495100969),(1127,63145591211943497157172616468714012716),(1129,1135037413930541228),(1132,15369576617),(1133,6862481559635523510297),(1138,10330613560681330614297),(1139,990910678767517844),(1142,1058473471150235812),(1148,129757741654118),(1150,13909417057456000344123),(1154,4612172460517820334109),(1157,9445881487010913771623),(1159,1711436585059000412),(1161,11584965139944509423645),(1163,71333560112250490903896128),(1164,13208364209366676987945),(1165,89464311009550906924777497),(1171,4612172464368526991396),(1172,1693419985244069913),(1174,139104932602013),(1179,1139541010738053164),(1181,563007134804385837),(1182,279253417023741977),(1183,1387210952025743396),(1184,38388006873146508687351852),(1185,4538385488073688784932),(1187,77078208510414495778406502),(1190,1062975417483559014),(1191,12987079851571164184608),(1192,14020570457040380485757),(1199,125352446599271),(1200,125907571744870),(1201,169328347652115),(1202,4464580475937247043625),(1203,1396170314471628838),(1204,886458763938104537795170590761),(1206,208923115102267),(1207,112713432015001),(1208,12148088997),(1209,207266331328604),(1211,3416373),(1212,3088693),(1213,14966800539),(1215,3121529),(1216,25569468520),(1217,563017031751663720),(1218,208915598770235),(1219,3449141),(1220,1153060608667033781),(1221,126035128867289459990429732),(1222,3911115109376611991556),(1223,103366241058837),(1224,16980459741),(1225,3547457),(1226,169328482099220),(1227,169328750534692),(1228,3481957),(1230,218255339962372),(1232,97020097382142339266691097),(1233,262470491963639807555462742032),(1234,544992733879058464),(1235,3383607),(1236,3800322045599231090729),(1237,31132238197548901095252000),(1238,3088695),(1239,12148056108),(1240,3416445),(1241,14648101958739508273170),(1242,2398342472200047796249),(1245,169328750534676),(1246,3121461),(1247,1441205211435089945),(1248,1387164214124494889),(1250,169882667515992),(1251,24093073512),(1252,20871848040),(1253,125907437527142),(1255,1387137825644060713),(1256,106390084249006641569333277),(1257,27918278760),(1258,4686036011203081052205),(1259,25233924193),(1260,886458763938104537794700689430),(1261,102816485245085),(1262,103366241058973),(1263,227057339220018),(1265,208923115102330),(1266,11400632832487955669028),(1267,2048741264040418498981349084528648),(1268,15369412773),(1269,15369543787),(1270,108202919607636519910039593),(1271,5608373214888088477725),(1272,8117414164280642871429),(1275,139104060145821),(1276,1139536612423999645),(1277,16980484325),(1278,53175367506837555215563857445200797716),(1279,762587084274892252172089761808),(1280,127558718529717),(1281,13909340484717530103846),(1282,3449209),(1283,240182432473111279504160170009),(1284,3383679),(1286,574473396463384167037719191588),(1287,129757741351061),(1289,127556637212711),(1290,1135037413930344620),(1291,4612172457769041264672),(1292,3246874684091592319001),(1293,127558718529700),(1295,3911115109377417396240),(1296,792313665255936879660489957421),(1297,269902968419188923580549472274),(1298,1139536614571647149),(1299,14966554779),(1300,4612231010613926928420),(1301,125906699329684),(1302,544991083940454441),(1304,9371810715761507786807),(1305,31435871762646291563749444),(1306,125907571646628),(1307,99516070953000),(1308,563017031751532632),(1310,940872212699898594613680103440),(1311,990910678432129177),(1312,3219755),(1313,103366643687583),(1315,106113677860960),(1316,11342651456),(1318,129757943210185),(1319,208915598639155),(1320,1153060608599924909),(1321,11476983940),(1322,1153060608197222573),(1323,106389051208817216625811481),(1324,63477006242906489484341967647020458005),(1326,1387138925356941332),(1327,4464580470439084851220),(1329,1697925785169862676),(1331,208915598639163),(1332,544992733878943776),(1335,4464580488581832114208),(1336,126041880452183827153264681),(1337,9445881488110492541084),(1339,2398315446753187594260),(1341,140754468429981),(1344,846776247359135892),(1345,1139510223138218132),(1346,16980484140),(1347,15385134056558467366949),(1348,900819992307761255),(1349,1148557009912398040),(1351,544992733207896084),(1354,1031445275444060308),(1355,4612231010613926993965),(1356,6085460710890110692861538700902412),(1357,1058471819668267181),(1358,544971292261195801),(1359,77379369959587935748825184),(1360,103366241099924),(1362,103366241099933),(1363,309521886523423810642461958185),(1364,106115020128413),(1365,84628386370159656816549908),(1367,36573806468968724038000681),(1368,36573991003988744445796397),(1369,12215083159),(1370,125907571605606),(1371,208915733127276),(1373,37782732306603249683062825),(1374,1062975417483550822),(1376,25233924169),(1377,127558718136453),(1378,900812292571865191),(1379,97318457319579),(1380,108202919607636519910105135),(1381,869298094726373530),(1382,1148547113166618726),(1383,1121526064956604518),(1384,140754200109158),(1385,89464311135655545251635236),(1386,37782916814578032423903268),(1387,114861087508179586827198500),(1388,4612172442925231693872),(1389,544983936980631572),(1390,881488572200419183259267137589),(1391,1693419987324903497),(1392,11437445230550093021225),(1393,1693419987324706841),(1394,1387141124380270633),(1395,1720444883154198590),(1396,855784545454309478),(1397,102816485318789),(1398,85838345315541998721253396),(1399,36573843362444225194147860),(1400,1031433177661751398),(1401,71334187369106840803901597),(1402,89464347790447414392070149),(1403,11437229051169768382483),(1404,16979959965),(1405,125355600715879),(1406,206716307038281),(1407,940927521831035333375305293849),(1408,9335174027361385980077),(1409,84628054328766330044620820),(1410,1153058409174204617),(1411,106114751766686),(1413,139103590490214),(1414,1441187619047448601),(1415,1148547110884655206),(1417,125907840041101),(1418,1153061708111528038),(1419,36573991008493446672089124),(1420,36573843403007410850627613),(1421,170982179143768),(1422,842273747377504358),(1424,1153058408301666406),(1425,4464580488581026824228),(1426,8560181062994285076582),(1427,1139536611417333862),(1428,1612345298226061350),(1429,1396149973036711961),(1431,169328482099236),(1432,38387859321714665792446489),(1433,3800475185030400983044),(1434,1031433178601300070),(1436,10330847766002486419464),(1437,36573843362462368478339104),(1438,544983937786036256),(1439,563016481123270715),(1441,812120101421584147896101838865),(1442,1022608597452744421979722276889),(1443,235303609368664),(1444,1396151622572630041),(1445,1396146124611698710),(1446,26598323611591230288461832),(1447,32644797613767974040444964),(1448,70729171052472615723876506),(1449,124830150736484893251297335),(1450,1153060607593242805),(1451,2398355982999265525792),(1452,84628386437720248095547414),(1453,1711437685778554909),(1454,1711436584387567645),(1455,36572699533718812222627865),(1457,11474271148208413655048),(1458,10330573028282805157896),(1459,2804229396312455528452),(1462,4612231004565740625940),(1463,63473212966835178397161359391099961360),(1464,262470491963585756112791707652),(1465,17047224440),(1466,125352715067437),(1467,572025880273715288),(1468,66527366463561),(1469,12953509940),(1470,106390084249003342296588320),(1471,1387138925357015081),(1472,4612172463818771177513),(1473,140754200092774),(1474,1540297599927173193),(1475,12483272827),(1476,4464566977782278955049),(1477,4058747622506749141033),(1478,140754468438112),(1479,11437445230550093045801),(1480,1026915276597567525),(1481,1139531665762648237),(1482,12617969301671677190183),(1484,139101174407264),(1486,9445732885817342435424),(1487,1441205211435065375),(1488,810731505810702365),(1489,783718705347731559),(1490,89464348029142592689324040),(1491,8412471985915394564120),(1492,1058450378654703789),(1493,1058450378587480221),(1494,1153058409174081632),(1495,9887819639268466335753),(1496,855787295844180131),(1497,65304694271634111474427761275846230034),(1498,13909394504820361412634),(1499,8671001142324062691491),(1500,125352446599209),(1501,3911115109379162546180),(1502,1693419987257720873),(1503,1148548761762881719),(1504,206716307046497),(1505,299614134341569305737127297049),(1506,11437260579116744564777),(1507,1396148323769245737),(1508,140204712624224),(1510,16710631476),(1511,170979964272662),(1512,732891939128577146498091982856),(1513,130857454600294),(1514,32039338390617948640468996),(1516,1441187619047579689),(1517,14966546529),(1518,33549388792942766262992900),(1520,2398355981899552628777),(1521,517288355302532499253172780294569810305058),(1522,869298094726267024),(1523,732891939054826204498636382225),(1524,124825391170226766032961571),(1525,84628386437713650757304337),(1526,89464237222583958203867144),(1527,1031445275443667077),(1529,311998673296354758773438783529),(1530,13221798050),(1531,123324453689191480854945837),(1532,783714856452989024),(1533,4464580475937045798965),(1534,1697912588815736877),(1535,14611262511589399912489),(1536,140754468831328),(1537,4464508418343007871024),(1538,103366241099797),(1539,107598382910851810972770345),(1540,125907571646566),(1541,139104127590604),(1542,1842025578270933025),(1543,544995485477036105),(1544,990910676351598740),(1546,2398315445104255696916),(1548,13909408037059317497885),(1550,1540282205959028806),(1551,693303852728149318016837033992),(1552,147891428212812),(1555,2398315447853504561184),(1558,9150485846458861035529),(1562,141304224292990),(1563,141304223744064),(1564,1441187618846269481),(1565,1441187618846138393),(1566,141304224292960),(1568,141304359002208),(1569,141304223744096),(1570,89464347903035205851840537),(1571,11806488200064876781609),(1572,10920940892388331929605),(1573,1441205211435089949),(1574,84628054292737532555853841),(1575,13134568226422339739683),(1576,1765480877145907216),(1577,140754603065407),(1579,84628054184644544429195281),(1582,1396148323769114649),(1583,10920940892388331905032),(1586,89464348029139843910148101),(1587,1783461189653897241),(1588,767541564736506847820750389252),(1590,227055057289238),(1593,52174673558427725714604732584797896727),(1595,103915996815404),(1596,103915995889692),(1597,1441187617638129681),(1600,572023680042541129),(1602,1441187617906696224),(1603,1441221704109383721),(1605,13134568228071808999492),(1608,1067422939064770664),(1610,12986944727638819987479),(1611,13134563722822712401961),(1612,309521885785522502704942096409),(1613,1860053723763269682),(1614,206716307021865),(1618,209460522270756),(1619,1720444884832075873),(1623,1153061708111528111),(1625,842272647731773593),(1626,4464535438291236077593),(1627,32644797613773472068378665),(1628,1697253590914048327684),(1629,1058448727910678691),(1632,84628054184646193965113349),(1633,272378244514438206082985115689),(1634,544992733073653780),(1638,128654404575399),(1639,140754602549415),(1640,176480005865580),(1642,1441205211435032607),(1644,4464580493529634439197),(1650,1044961021121700003),(1652,140754468438189),(1653,10872889493),(1655,3800484176835083935785),(1656,1860043275852242969),(1660,1387164214258737193),(1663,106389051217826614904102941),(1667,84628386370166254490329113),(1670,1720444884026638427),(1676,1787970838340345860),(1678,4686036004053637849120),(1682,176479871082532),(1684,106390084249006641569308697),(1689,940942028867007175288410570820),(1691,762587084164157736837386993668),(1692,855784545655701656),(1696,26598766346961997491544072),(1697,1441205211434917905),(1698,13134644787066249257001),(1699,792313665255936879660489957424),(1700,8449581673792694198408),(1702,15975173135896802664489),(1703,14611532742964030554209),(1704,208915598630941),(1705,208915598680155),(1707,1711436585126076507),(1708,32644797613767974376046633),(1709,11068816619138860818468),(1712,14500536988059312504836),(1715,10330573028283274960904),(1717,16624242828372074685399044),(1722,12214247475),(1723,1153060608667033787),(1725,3578961114515223289864),(1727,208915598762029),(1729,1787958191875989522),(1732,1540287703718494281),(1733,206716307038249),(1734,106114550341789),(1735,107598382910851808959569961),(1737,107605761608481292780216356),(1738,1788098380413870109),(1745,25233924121),(1747,14020912673430140526628),(1748,207266465685612),(1749,572025880273846376),(1750,4021714505177285935108),(1751,163285597749336),(1752,106389493953195183352422432),(1755,207261498900500),(1756,140754468479149),(1758,206716306989081),(1759,4612231007312170688537),(1761,36573991008492346287743012),(1762,36573991008492346287759396),(1763,208915598762085),(1764,11363649242107258019859),(1765,4464580488581161066532),(1768,7708107968794513465291524056358941),(1769,84628054328772927114387461),(1772,89464975092337560468619289),(1773,141303955857534),(1775,10404391531424638001170),(1777,1396185707433091110),(1779,141303955292224),(1780,141304224751742),(1781,125907571744937),(1782,4686036011202611183645),(1784,8818602117611753029788),(1786,12148031637),(1788,1153061708312830135),(1792,14611532742964030513249),(1797,1153060608600219836),(1801,114912388489360),(1802,107598235323386771469148165),(1806,10330613560679719968788),(1810,102263104741439),(1813,1765446791144415257),(1816,13134568225872583958569),(1819,940872817863802708718784856080),(1821,1711436584656314445),(1824,66498041368780108037496965),(1825,1067482317055295675),(1831,84628386437713650757320721),(1832,1720444884831944751),(1833,11437445230550092947478),(1834,1031427680908894356),(1835,544983937383309332),(1837,13909408013969573388314),(1838,940872213290234954960546979844),(1839,1116985073611890761),(1844,30829600855720030204215300),(1845,154484940767252),(1847,58492035665299827393081978341587976209),(1848,1878069770264682516),(1849,11806353092075116109849),(1850,140754468577468),(1853,2398315446753187569689),(1855,125357748199465),(1859,99517413482653),(1862,1387164214124453908),(1866,89464348038147043567673352),(1867,1387137825308483604),(1872,208922041376893),(1874,10604470301),(1878,1842001386934575125),(1880,1860035029313708057),(1881,1139540462862295213),(1882,1139547610761666747),(1885,544992735825428502),(1887,16980353052),(1892,756693258285949060),(1893,15089675361768039424004),(1902,15705350341),(1903,127558718169252),(1904,1026915284315185189),(1906,1081379),(1907,141304358969440),(1911,109959283810345),(1913,36573252999091418627907620),(1914,990910678767403141),(1916,972881985667440797),(1918,140204712665245),(1919,140754468774093),(1921,1026930674324283433),(1925,1148520721598955670),(1926,812120101274010199155186147398),(1927,125357748330601),(1931,837769594772398143),(1936,125907236135076),(1937,1153060608666984621),(1939,129757741424773),(1940,1693419986854944809),(1942,15385147560757058314260),(1948,309517956961089724291509600300),(1955,4464508418343208984601),(1957,544983936980459539),(1958,842272647731814548),(1970,37178933551661625973080100),(1976,140754468774108),(1977,108202698242201285109784611),(1979,299612925157436709688140177437),(1981,4649079464413601824814),(1984,257522660594051107315461201958),(1989,1153058409174204518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472014 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3c18b82f90811 0x2a747a38719092a 0x214c0ce80cf07e6 0x142c2928691110e) (w 0x50c45180370066 0xcb4443405b9222 0xdc34883f310a6 0x300462181431146)) (q (w 0x255c488805b00a6 0x3ae47f80330022 0x293405dc68b0175 0xcb4429868f0bea) (w 0x144c28b892f110e 0x50c451803701d6 0x244447f805b00a6 0x14c6008c430802))) (q (q (w 0x255c019891100b6 0x257a029c0370022 0x1dd408e8247042e 0x8dc171808d0616) (w 0xd743968433086e 0x1e544c389a70f76 0x33ac4dd88a303b2 0x2fec2fa80c501ba)) (q (w 0xdc1f28be1117a 0x13a02dc0530662 0x16c20084711886 0x255c01985530a4a) (w 0x14c1f280370022 0x221c16781a6809f 0x14c01b83e5009e 0xdc28b81a6809f)))) (q (q (q (w 0x314373405b80a6 0x14942d98a950ed2 0x2ec34740eb8aa6 0x251444f89771092) (w 0x23fc029803701d6 0xcc02d8887009e 0x3d2008c01112ae 0x44497851303c2)) (q (w 0x13c47f805b110e 0x4601b80530662 0x402027c3bb0ec5 0x23c058812306ea) (w 0x462029c4f91c26 0x13e454a84530716 0x1b7a02dc0111242 0x1bb44aa40bb8af2))) (q (q (w 0x3d62bd859c81d7 0x4660968127143d 0x304208ec1ef05d1 0x17ca0a1c5250aa6) (w 0x1444401414788e6 0x69e19b889482f3 0x70c29285550b3d 0x6ee2968b20835b)) (q (w 0x1b020e5c80f0095 0x18342e441d7950a 0x77e1208b4a83b7 0x8460fa834f1455) (w 0x2d1a110c42103d5 0x13cc3e842298ea2 0x154c16888e6846b 0x72e0e58850848f))))) (q (q (q (q (w 0xccc19a801f1b59 0x7e1a38d930eda 0x2cd40c5867f177d 0x3cc785847301fe) (w 0x85c1268cbb146a 0x60c0498b5081e7 0xbc4122418b81fe 0x34da122c5dd0bc2)) (q (w 0xe8400f424b98f6 0x93642988490f3e 0x27b2129c6091889 0xcec57b42638bfe) (w 0x3c00d827484ff 0x1a7434f87e08037 0xa1e52c89968507 0x1b12153c56516f1))) (q (q (w 0x61c05d42b5950a 0x19a42e740bb8dbe 0xb0e6208efe830f 0x66a164ccf1108d) (w 0x2f1c1b081b3019a 0x211c4d3833718ba 0x214c38c81150226 0x362c4d68b4a8337)) (q (w 0x93434741b38482 0xba631d85f2859f 0x6144b889dd0271 0x45a09cce430762) (w 0x61622d801d0026 0x290437f886b0529 0x1f940ba872b0e12 0xa564d3832f1696)))) (q (q (q (w 0x225a177c3ef06bd 0x18cc64d42f987da 0x1e7c543834685f7 0x1a3c6d588531092) (w 0x30f408443038d36 0x1a7c29f8a38861f 0xcee07b81b2865b 0xb521a1c63f12e5)) (q (w 0x73c2cf85a50aee 0x1fc41ab8360839f 0x295a16accb5134e 0x15542d2434f8a92) (w 0x4dc152809486af 0x724072815f1c82 0x1d8c490435f8aaa 0x255428c8e5686f3))) (q (q (w 0x5444fb4395818a 0x24b41bc839502a3 0xa9409d43959242 0x5940b181b71b1a) (w 0xec623c85610052 0x17cc72f8b2312a9 0xe2c12d87fb1dc2 0x1c4409d809306ea)) (q (w 0x13e42858637000e 0x20c2003c1c102be 0x21c047813b0886 0x7040af80070012) (w 0x13e423985350df2 0x1bbc2b086670762 0x14d2003c4790c9e 0x131c26684f90df2)))))) (q (q (q (q (q (w 0x158440340938ac2 0x1bbc049800704b7 0xe544fb84790c9e 0x23fa003c92106f2) (w 0x255445e836b0136 0x1cfc4758aa511d6 0x146c28c88888127 0xe563de825a8137)) (q (w 0x2484003809306f1 0x2482003c921125a 0x1e003809387a6 0xec64aa892d1241) (w 0x23ac2878e5702a1 0x4ec1ce80de878b 0x27dc0db84cd02c6 0xbde252856105ee))) (q (q (w 0x39c0a88e5711d5 0x1d8c28782f7018a 0x23fa0a8c3b11242 0x2a439f42f786d6) (w 0xbde1d8892105ee 0x16a1e2c0c50789 0x2ff46de405b8a52 0x23ac4a2805b110e)) (q (w 0x96c1e289f701be 0x5441d8856111aa 0x1a4202dc37905ee 0xcc435383fb176a) (w 0x1c02d892e82a3 0x2a447a405b8126 0x96e353882e8127 0x189412b82e903d9)))) (q (q (q (w 0x1184234800908e6 0x27a42e585cf1dba 0xbde0dc8bf885d3 0x9a43428209068d) (w 0x2f521bcc8a50d66 0xec635383a50882 0x2e121e2c2f31591 0x1dd4046850502ee)) (q (w 0x11bc2ee82f1048a 0x9162b48d0c82ef 0x5da178c3c11719 0x192456b81f917c6) (w 0x1fc4534831712ae 0x144c2d38b291362 0xe844c98c850c06 0x211c41088531092))) (q (q (w 0xc5c0bb41f98266 0x372c1a38a690666 0x1fc428986030416 0x211c4108b290f3e) (w 0x4cc4298993190a 0xdb445e41778b4e 0x32140bb88eb11fe 0x4ce09988531326)) (q (w 0x20320bbc0cf1d19 0xf4446a43c792f2 0x1f9c0ec870c87c3 0x1b942088a7283b3) (w 0x100679188d487fb 0x123220acc2100e1 0x1edc3dc89a71362 0x152467f441f9896))))) (q (q (q (q (w 0x10fe1db88d4886f 0x110658a8365161d 0x30e222fcdc7143d 0x118e188823f1342) (w 0x259a238c4211df1 0x178c2f0866d18a6 0x358223ac9a71042 0x12062018c511ad6)) (q (w 0x122672880a50e55 0x123619b83fb1095 0x144c3418b95093d 0x35fc190449588de) (w 0x2482190c433062e 0x18c43a449d8706 0x23940678e6a893f 0x2a646bf8a3c894b))) (q (q (w 0x1e6c4c3878b10be 0xc007800d069a 0x1a7c5fb8d468007 0x28f420484a98ae2) (w 0x10ec0cc8c0d1afe 0x3ca400044b58866 0x25dc42f8849096a 0x12440a8347130e)) (q (w 0x1c24520871f0006 0x350c21981fd0e56 0xc4c21d81990e6a 0x1bf434f85708007) (w 0x1c843938815194a 0x12ec322806f0e4a 0x1e2c15c82bb001a 0x15144c6406f83fa)))) (q (q (q (w 0xcd41998a4f0a7e 0x35fc74b8347001e 0xbac03788610f36 0x350c219888f03fa) (w 0x12a2001c0030626 0x2b4473f400f9afe 0x129a15cc6e900df 0x1eec44788a312de)) (q (w 0xe244758b2f130e 0x221a254c26b04ce 0x17b433c84a91af6 0xae4490806f1dce) (w 0x181c497826d04d6 0x8dc12085f5128a 0x1ba45c1426d92aa 0x8dc2f889551242))) (q (q (w 0x2a5215cc2410bea 0x11e430544a9904a 0x2ffc3eb84730b66 0x99c59789870f76) (w 0x9b42f882b911d6 0xae62fa8241046e 0x3b9a10dc21b11a9 0x17d42f88b830572)) (q (w 0x17c215cc241046e 0x9042fa82371396 0x2554136c26d0572 0xd42a28c728573) (w 0x1a6c1fd8a67130a 0x1e543d689a7065e 0x1e6201ac98710be 0x1a6c5a944b5865e))))))) (q (q (q (q (q (q (w 0xd225cc98510b2 0xd64cb89410a7e 0x165415cc2b916e5 0x13264b083928977) (w 0x284a01ac4b50069 0x1e5226bc2410bea 0x99c28883471d62 0x135c236832f0976)) (q (w 0x2b44376838311d6 0x99e15c89550482 0x9042fa823710b5 0x1bb444d426784ce) (w 0x30d40548c3c8573 0x12c429d8c208977 0x16242c78099175e 0x203c08b814f0296))) (q (q (w 0x2660cf87510e2e 0xa4a1fec3bb07f9 0x261c1d3834d03ba 0x52c3ae87610f5a) (w 0x1e0c2a0812d0d56 0x107a096c08d143e 0x382c4c841dd8a92 0x302423943a78d86)) (q (w 0x14dc2a6441f966a 0x135e54d88d48963 0xcdc348831705c1 0x41f586bd1806) (w 0xc5e33680d685c3 0x1692275c5450179 0x2be446a44f589c6 0x14060c181ea89f7)))) (q (q (q (w 0x2352282ca2511a9 0x282452c43d787ae 0x2ea283c9a70f5a 0x2ee1d683ab09b2) (w 0x13662ff89c71231 0x1d32286c27f0e79 0x36ba299c821108e 0x3b7c46a45358bfe)) (q (w 0x14ee04687928a6f 0x145c2998b1b13b1 0x221c12085ff01ee 0x208448c89448a67) (w 0x23522a7cbbd108e 0x14ca1e8c3d1139e 0x3845154563839a 0x153c299856311c2))) (q (q (w 0x24841e688ea8acf 0xf2c475456b92ae 0x15ac24c89211146 0x98c34185ff0ace) (w 0x12665de88471042 0x25644ab865d1241 0x353c05489cf11aa 0x26541a3827f1b06)) (q (w 0x26c4429879f0932 0x1a1c12089a71092 0x208413185ad0d06 0x9fe2a78bbd108e) (w 0x9dc4ce80a10e11 0x10bc0d740a19892 0x3e427f80a10632 0x16bc13f83ed007a))))) (q (q (q (q (w 0x98c2f1896902ea 0x208439c880f13b2 0x211c42889a70fe2 0x9042ff8535177a) (w 0x98e2ff89c8835f 0x98c2ff89c712d1 0x6be28781ae84c7 0x2bf200dc01b0241)) (q (w 0x1da213fc46f1406 0x248461e8c011716 0x2e62217c1af0022 0x2a1224cc8eb035e) (w 0x1afc31f8769196e 0x310c1f8826289ff 0x1264490855309fe 0x20b20d7c1af085e))) (q (q (w 0x1e7c3d5877f0036 0x90448c82051052 0x6be0d789568037 0x372c46a81ef1e41) (w 0x412217c5ff155e 0x13f42f141058b8e 0x1e544d388211696 0x10bc08288d5139e)) (q (w 0x2514497832f08c2 0x40c120827f0036 0x40200dc5ff0a66 0x13644a2427f8aee) (w 0x126600d8562885f 0x2fcc46a822d1965 0x4fc131891107e2 0x14cc2ff88eb1242)))) (q (q (q (w 0x10bc24c801b035e 0x173c32b84a88037 0xd1c4ca81ef018a 0xf9451841af88c2) (w 0x18ac2a58f7a845b 0x1a846a886b30d6a 0x10be18a828484c7 0x12661b080f7110d)) (q (w 0x211c1208337134e 0x80c0f9850c89b3 0x23c427ec9bb132e 0x2f1c11682630702) (w 0x13f227fc1031bc6 0x211c4d388530f3e 0x2c4012806089fb 0x169427c81230922))) (q (q (w 0x96292855501ba 0x291c01283811125 0x98427e89210dd6 0x211c4d3836101da) (w 0x13fc1318103066e 0x214c3cf801b09b2 0x2f1c0ad88491362 0x269c1208ae11bc6)) (q (w 0x2492030c337108e 0x2482058c6f10dd6 0x211c4d3815b039a 0x30f41e88ce889b3) (w 0xf444ab44ff92ba 0x1b742bb8b0708a2 0xcdc52384ff0162 0x248457288d507c6)))))) (q (q (q (q (q (w 0x1e7c00d866d09b2 0x2b846f1815b10a6 0x90419b8847134e 0x3dc445406180c2) (w 0xf4607b887e8163 0x90403083370931 0x2562030c847134e 0x211c4d382411bc6)) (q (w 0x19b437286d88933 0x269c57083e30036 0x2c424c8337108e 0x211c4d3824106c2) (w 0x17fc030862f066e 0x9041b0815b07a2 0x2c619b8847134e 0x269c1e8c0f706c1))) (q (q (w 0x12661208337108e 0x7bc27e8aa910f1 0x56c43f84d990e6 0x90413a8847134e) (w 0x1264429877f0bfe 0x15c429d44ff8162 0x21fc77e888b0d42 0x21244d8809f0e1e)) (q (w 0x2c424c887300c2 0x2f1c19b8ae107f2 0x13fc42389a702b6 0x13fc26c827289ff) (w 0x214c3bf849910fe 0x90442389a702b6 0xf42058c0b10bfe 0x378c058888d066e)))) (q (q (q (w 0x2c61208847134e 0x2b84116838111e1 0x9044d38de3066e 0x6be29481ae845b) (w 0x252c287803d126a 0x265c0fe820511aa 0x214c3cf87f1045a 0x269c6f188510e72)) (q (w 0x211c4108061066e 0x2512116c0b10482 0x24ca1e8c9210cba 0xf41e88949035e) (w 0x7f410288d50a1e 0x214c3cf87f1132e 0x269c0ad88510e72 0x2c44238821066e))) (q (q (w 0x17fc030862f045a 0x23bc1c08924807b 0x17fc31789a702b6 0x28418a83f6835f) (w 0xfe40ff81f1133a 0x267400682be8143 0x10bc1fb86350c56 0x9cc13a8be91cde)) (q (w 0x159428780f90142 0x6c33686e50dba 0x203c429877f0f1a 0xd846f18bc710a2) (w 0x269c57083f907c6 0x9044238061066e 0x2354490822d0bfe 0xf40d789a702b6))))) (q (q (q (q (w 0x3642380610162 0x211c4d3815b1241 0x2843728db88143 0x211c01e81af001a) (w 0x3611680b100c2 0xe04475810309f9 0x2c400680a10482 0x1992006c5ff0d1e)) (q (w 0xf65598101011e 0x1862fb8c190d1d 0x2352050c74101a9 0x67c50340b18536) (w 0x99c1588c6481ab 0x1c546f1848d0762 0x1e6c1fd89a70f5a 0x227c44388ff0f2a))) (q (q (w 0xd4445e838f06ee 0x2444198864b0c86 0x2dcc32489571d6a 0x228c31f89550d92) (w 0x19244ab8de70cf6 0x1b245b980010c7e 0xcc475410192aa 0x7c60088920835f)) (q (w 0xe141c581ff91d6 0xb82116c35112aa 0x38c48889590a2e 0x139c1ea8c79077e) (w 0x23ac1168887027a 0xa6e1a889550022 0x89c4ac8b75156d 0x3d344ed88d501c6)))) (q (q (q (w 0x269c4d88b491222 0x39c34888471092 0x255428b801111d6 0x38e116888706a2) (w 0x89610a822513b5 0x211c57183951e1d 0x8944888b49134e 0x38c4ab8247125e)) (q (w 0x221c14d821501ce 0x255400888eb045a 0xf9459e40e386a2 0xd444aa851d1222) (w 0x221c49080e30356 0x44475803b045a 0x23fc490835112aa 0x248400888eb06da))) (q (q (w 0x129a01dc35112aa 0x18fc5118af30c52 0x3242a289b1130a 0x28e4196884903de) (w 0x1474348846b15b6 0xd444aa822d110e 0x1a841b988ff065e 0xc94157837f11d6)) (q (w 0x1142071c03b079e 0x5441f189590dd6 0x57c0928517063a 0xf3c07185550392) (w 0x221c1a88955064a 0x23ac1b988ff045a 0x368a071c03b06fe 0x25540af81251cb6)))))))) (q (q (q (q (q (q (q (w 0x23ac116888706a2 0x244407188d506fe 0x54601d81c90aaa 0x173210ac2c915f9) (w 0x2bc413d894d142a 0x251410a8b150c22 0x255c49784730926 0xd444aa851711aa)) (q (w 0x25145ba8ab0842b 0xb440e78a950fba 0x23ac1a88955042a 0x255c1b988ff06fe) (w 0xfec18e41cf91aa 0x112421e81cf12b2 0xd444aa855502a2 0xdcc47f822d110e))) (q (q (w 0x38c01d837f11d6 0x3b2a0a8c91112ae 0x395c29c81f70412 0x54428e869108d6) (w 0x8b444380e311aa 0x23fc197835112aa 0x23ac488895706e6 0x1fca071c03b06fe)) (q (w 0x8b444381518a2e 0x23ac1b9835112aa 0x3140e7c03b06fe 0x2a1433d40e381c6) (w 0x38c02d82af0976 0x23fc216835112aa 0x2202dc03b06e6 0x1ea071c05f122e)))) (q (q (q (w 0x4dc06280950abe 0x73c41882a3094e 0x113c00483ab075a 0x16c01d83b90886) (w 0x39403f870080f7 0x3ab426f837880ff 0x7dc064879f1362 0xcb456d88531092)) (q (w 0xcbc28e8dbd08d6 0x73c1af84a6839f 0x38c46a807b00fe 0x221c1a88955089e) (w 0x23fc1bf88eb045a 0x37c4fb895706e6 0xec1dc842d073a 0x37c071407b80b6))) (q (q (w 0x1fe21683b9073a 0x73c38183e30639 0x1ec191807f11aa 0xe7406f89f712ae) (w 0xdcc47f842d0772 0x221c01d837f11d6 0x16c1a88955045a 0x16e4af89a48077)) (q (w 0x23fc01d80811145 0x24441c2836d110e 0x2554490801111d6 0x145c4aa407b86a2) (w 0x244419b8adb06a2 0x24ba03fc35112aa 0x1fc38e40819582 0x33c38e407f80f6))))) (q (q (q (q (w 0x1ec01d88a300fe 0x1fc1bf88ea80ff 0xdcc47f407f80f6 0x2a1203dc07b00fe) (w 0x1b0431f87691562 0xeec1a88955187a 0x2cc403d837311fe 0x2554490837f11d6)) (q (w 0x1fe01d88a306a2 0x1b044c8865500b5 0x4447583c116aa 0x38e03d835112aa) (w 0x1bdc02389fb00b5 0xdb447f83f101c6 0x10b401d88a3033a 0x4447583c10d92))) (q (q (w 0x1ec1a8895500fe 0xec1fe892080ff 0x2f22071c95900f6 0x4447583c10176) (w 0x1fc03d80e312b2 0x16a05dc35112aa 0x444758353044e 0x16a0e7c35112aa)) (q (w 0x228c0ce80bb07c6 0x255403f80e30076 0x13cc15e405b86a2 0xf8c0e7805b0b66) (w 0x67447583c10176 0x255403f80e30022 0x1ec01d88a306a2 0x3cc250817c80b7)))) (q (q (q (w 0xdb447f407f8206 0x1fc4ac83f10177 0x235203fc3e300f6 0x1fc4d240e38432) (w 0x255451a892f0bfa 0x1fe02d822706a2 0x17f42e88461125d 0xfc431f89a50bea)) (q (w 0x23fc0be89591a3a 0x1fc6fa8f4d06da 0x255402d895700f6 0x248203fc22706a2) (w 0x1fe03f80f386fe 0x228c067837302a1 0x255400889210076 0x3ca0a8c8eb06a2))) (q (q (w 0x228c0a8807f033a 0x269c5a5407f8076 0x3dc05781518f2a 0xe7447f8995127a) (w 0xec45180cf00f6 0x2be1a889550a2e 0x5f45d88df51e99 0xdb447f83f112b2)) (q (w 0x34620e7c3e300f6 0x16ec3fc86b90966 0x28a40fc8b75041a 0x26c40e783bd11aa) (w 0x1a3c4d288490742 0x228c1bf8921033a 0x16c4ab807b0076 0x169c1a8895512be)))))) (q (q (q (q (q (w 0x27920e7c07f128a 0x7de1058e8d16ea 0x2564375890b015d 0x7dc46a83b71b7e) (w 0x255c03f8945019e 0x248401d88a300b6 0x25540e788eb0022 0x39c2057c07b06a2)) (q (w 0x19044248a230a86 0x1a3c03083350c8e 0x7dc05783031b56 0x257c0e788eb019e) (w 0x16c4ab807f128a 0xd444aa803b1146 0x1934134828280b7 0x25540088a4880c3))) (q (q (w 0x1c2c02d888706a2 0x1a3a02dc05b110e 0x1bac4ac407f92e6 0x1b0409c8990815f) (w 0x4447583c116aa 0x4e603d835112aa 0x228c4b8898f1c39 0x1c6411688870076)) (q (w 0x1bdc364832b10a6 0x23fc03d83c1085a 0x23ac116888706da 0x4e41a889550022) (w 0x3ac42368b44839f 0x44457787490bea 0xfc460280f70a2e 0x23fc09c81cf1886)))) (q (q (q (w 0x674475836d0782 0x228c1a889550022 0x8b4443805b0076 0x13c490413980f6) (w 0x3ca0e7c07b0272 0x33c3f941f78272 0x8b444381cf0a3a 0x24841b9835112aa)) (q (w 0x228c0fb88eb0272 0x87c0be41398076 0x25640d18da282fb 0x16c03d835502fa) (w 0x44475813912ae 0x8b4443835112aa 0x255400888eb0176 0x1ee079805b86a2))) (q (q (w 0x228c03d87d311d5 0x24841b988ff0076 0x2554116888700b6 0xadc359403b86a2) (w 0x16e022825304ee 0x2ee1598985052d 0x2b8417c83ef0509 0xf2446a40f38036)) (q (w 0x5f61e188d48273 0x23520e7c3cf11a9 0x8bc46a41f78652 0x82611588d483f3) (w 0xf7a106c3bd11a9 0xea446a4215855e 0x87e16f88d48433 0x2352112c2d711a9))))) (q (q (q (q (w 0x197c46a422b8cc2 0x20e04188d4845b 0x2352117c2db11a9 0xb7446a427b85b2) (w 0xa6e15688d4852f 0xaa2155c2af0555 0xabc04342a9855e 0xab61ed88d4810f)) (q (w 0x235214ec29d11a9 0xabc333407d80fa 0xace16588d48563 0x235215bc65711a9) (w 0xabc33442bd8cb2 0xa7e14f88d4857f 0x2352150c2a111a9 0x1dc46a42998532))) (q (q (w 0x1e603c88d480ef 0x2352164c7d911a9 0x2c0446a42cb9506 0xb661578adc85af) (w 0x235216dcbab11a9 0x2c1c46a42dd9752 0xb3616688d485bf 0x2352170c2af1721)) (q (w 0xabc66642f99966 0x65e0cb88d4863b 0x2352191cbb111a9 0x3a1c46a4325976e) (w 0xcae2e388d48653 0x235202fc05f11a9 0x3acc46a4351964e 0xd8652a88d486bf)))) (q (q (q (w 0x23521b9c8ed11a9 0x1d5c46a437f9502 0xe5615788d28717 0x23521d4c9f111a9) (w 0x294446a43b193f2 0xef621588d4876f 0x2352111c22311a9 0x2bac46a43c390ba)) (q (w 0x84e10988d48793 0x23521e7cf2711a9 0x3d3446a43d19726 0x61e157818687ab) (w 0x62a003c2af000d 0x11c446a418b855e 0xf6e6dc88d4855f 0xd4a082c10511a9))) (q (q (w 0x39c19484f917ea 0xf7e1408c770aaa 0xf241fbc3c30011 0x2e321fec91107f3) (w 0xe0c5b9442b87ae 0x824004442f8d16 0xdfe1bf83530887 0xa12227cb051511)) (q (w 0x246418c83110c6a 0x228c4a28127136a 0xe94443844f0d92 0x1e9c3b587370746) (w 0xcdc1f2815b0f46 0x23fc350868b093e 0xe1c14083df024f 0xe241b8842f1dce))))))) (q (q (q (q (q (q (w 0x6745b1444f893a 0x11428a80f71656 0x24bc44388a308d7 0x2b4447f833707ca) (w 0x3b9c1ef8371089e 0xe1c1c4849d093e 0xf7e1fe868b085e 0x255a1fec7f71265)) (q (w 0x10bc7738b8d07be 0xa041b8812687bf 0x31dc10689111242 0xe1c1c4838307be) (w 0xf5c4ab842f1dce 0x11ac497412787be 0x23fc19b83e5110e 0x127c0938ad118f2))) (q (q (w 0xe241b883871242 0xe0c1ef820d1222 0x49e345842f1dce 0xfe21c3c3d703ad) (w 0x37d477a43df841a 0x31e41a943f98012 0x10be0048df50412 0x23fa227c89d11ed)) (q (w 0xca4217446b916e 0x11ac44343299146 0xff4445442f9222 0x39c1bf43fd9206) (w 0xf7c1b8842e88d7 0xd4a093c1270712 0x22104c0e90412 0x8261eb82090596)))) (q (q (q (w 0x10be1eb8235846a 0x18f2093c1270939 0xec45e429f853e 0x2c843d4825088e3) (w 0x22a45d1827a84a3 0x46e08d85a484f7 0x8861d681830441 0x882246c0cf1e59)) (q (w 0x265a110c42102fa 0xcc43dc8977017a 0xc13c40bd819e 0x1e6c4c387150f76) (w 0x124e0fe8313068e 0x14fc3f385ad13bd 0x350c533870f0a8a 0x1eec42f8b9f1872))) (q (q (w 0x1a841988795130e 0x12760fe883e8933 0xbba007cc0d001d 0x27439542ef81f6) (w 0x10c4133823d063e 0x1c543ca89a70fca 0x33e44c387bb0f36 0xa443548bb284cf)) (q (w 0x32e450f872b0812 0x354c40a80c901ee 0x2aac08a831b16fa 0x203c42f8d071ba6) (w 0x1e744c387ad0ea2 0x11463d84050f2a 0x26fc39a82e50356 0x380471d82828523))))) (q (q (q (q (w 0x3560fe80d4880b 0x2bfa1fec3fd1181 0x279a24fc79f1362 0x128606780f7008a) (w 0xd1a259c3fb19dd 0x26cc202415182a2 0x324202c9771362 0x6ac39a8a770f72)) (q (w 0xb6e16d84a68193 0x10164bb89630809 0x43c576826f073d 0x265a087c17502e2) (w 0x26143508a6709d6 0x1846a7439f8662 0x1861bc8d7f04d2 0x192430282010b71))) (q (q (w 0x3c4063811084d3 0x28e10d80a281e3 0x44610086491315 0xde6573856916dd) (w 0x5b43ea88110911 0x214440788471412 0x1f8440a851d1b7a 0xa54121867489b3)) (q (w 0x23437f83091076 0x9141798489014a 0x5b426c8ae70ad2 0x13ba052ca090a3a) (w 0x90e3068b83164a 0x2c8a122c4731649 0x3a52184c1f30666 0xfbc50f44d98622)))) (q (q (q (w 0x13ae070837e89cf 0xef61ea83bd1be9 0x14da277c20d06fd 0x310460044f38c22) (w 0x15342568f0c89fb 0xc8c00444ad983a 0x30e461d824a89ff 0x92e4cb820303e6)) (q (w 0x37d2286c5b5003d 0xd8c030453381c6 0x1184082406192c6 0x2f940fb822486c7) (w 0x3002112c43f053a 0x16dc1814535987a 0xc0e1988997130a 0x114229cc43f0759))) (q (q (w 0x1ffc488454f85be 0x82607082088ac7 0x228a17cc9af05f1 0x11ac45141c98392) (w 0x159e062837e88d7 0x22073c0e71145 0x69460a429f853e 0x12b623784ac8ad7)) (q (w 0x95612a829903d9 0xec214cc05f0011 0x155445143b1855a 0xf8461a81d68adf) (w 0x15c653d88a283af 0x7822bdc05f1145 0x5c45145838a26 0x161e0098ba4802f)))))) (q (q (q (q (q (w 0x228a0e7c1cf1145 0x152427c858981ba 0xe3c490458d8a7a 0x166600089208b2f) (w 0x6ea2d0c1c31145 0x64419045218a42 0x26c41bd8435161a 0xc8642988491326)) (q (w 0x15fa2d6c4610145 0xfbc21d8d51088a 0x212419089931362 0x4491432190a6) (w 0x5560aa89ce888b 0x23fa2bfc3131241 0x1a1466844bb8976 0x2c5a2d8c1550876))) (q (q (w 0x1fec59145b58bee 0xa2c08c42e185c2 0x16f208cc3a3074a 0x2ba2145c5a90c86) (w 0x3dc0ef45a981fe 0x3a5c3ca89a703bf 0xa041ab45b7819e 0x16e62138cae86af)) (q (w 0x129a2d7c5af1ee5 0x298c34745bb89c2 0x40c41545bd819e 0xcbc14389ba8b8f) (w 0x17460548902850f 0x255a2eacda913ad 0x180449745d78ed2 0xaec036828e8bb3)))) (q (q (q (w 0xbf431e428f8582 0x176e15b83ce85fb 0x390a2eec3ff1569 0x1a414745e1876a) (w 0x17be4d18d46851f 0x48a0b2c1651145 0x9ac15d46019566 0xa3419e8c4f03ca)) (q (w 0x10d20f2c2010b56 0x1eec6e38d43147a 0x9ae3ff898710be 0x3a5a07acc4101e9) (w 0x1c451428d819e 0x14640f04007819e 0xcf627d88a283c3 0x27fa2d5c42d03fd))) (q (q (w 0x2ce41a945738ae6 0x18f2137c1ef04de 0x160425846078542 0x160621082dc8963) (w 0x35446e38e3b0829 0x1826058875e882b 0x4bc2a987a11221 0x12c4281412f9146)) (q (w 0xefe1df88a28a07 0x29a2305c17d1145 0x186e2ff86178626 0x2f5230ec3e506b9) (w 0x1ae0a5814f00d6 0x17ba0a7c0d316e1 0x2f122f7ce3b1aa6 0x7e4109462b87da))))) (q (q (q (q (w 0x84e1d4800883f3 0x25521e8c55d07a1 0x18ce4ac86318dc2 0x100401b86358002) (w 0x3641e884a7057a 0x1e7c38c89fc806f 0x1474348871310a6 0xcc27e40d9819e)) (q (w 0x145c1f94033857a 0xcc4ac888707a3 0x4b2019c4fb1146 0x144406780990a8e) (w 0x1e744c387bb0e5a 0x1344dd83190622 0x18c06781a50c52 0x256427e800112b2))) (q (q (w 0x228c44382bd0002 0xdc27d80331222 0xde06c86348067 0x13f44ac83d10001) (w 0x221c35f88a3006e 0xcc253822b0aba 0xde081803389f6 0x33c45182f706ad)) (q (w 0x16fc40f879f069a 0x219c24785a70b72 0xa0434c820515a2 0x256403182610726) (w 0x40c1a080110002 0xa6204cc453085a 0x255206cc8a301ca 0x12ac020412d8022)))) (q (q (q (w 0x121424381950083 0x14542378117189a 0x1e7439c875109b2 0xaf6022879b0e2a) (w 0x228c12480e51dc9 0x31408b8d41032a 0x2f9c13a83110a2a 0x3e2c4a2827d0efa)) (q (w 0x1a642fa8045057a 0x3b9c1c983550502 0x44ac806304c2 0x10b408183410022) (w 0x1e6c38a879d0ea2 0xd9a08bc0c51376 0x31408b892f04a2 0x25640968ee70502))) (q (q (w 0x213208bc0110002 0x179412e890b02ae 0x10a407f8f0b199e 0xe4c08b89111bf2) (w 0x10b41408ee70d32 0x18c13081030682 0x44000812d12b2 0x25640878062822f)) (q (w 0x1d2c0d580110002 0x12343dc89bf0e6a 0x3bc09a8aec821f 0x9043ac8d530e2e) (w 0x102439788650f3a 0xc44087858b0ae6 0x1e8c39a89bf18f6 0x2564031848d0f72))))))))) (q (q (q (q (q (q (q (q (w 0x4d60d580110002 0x18c60a891101b2 0x6ac008800112b2 0x12644dd40d9818a) (w 0x44ac806301b2 0x76a06cc011018a 0x261c4a2885f12da 0x256403189bb04d6)) (q (w 0x6ac06280110002 0x55e096811701b2 0xabc50f810f1145 0x25141c98dc71c76) (w 0x24bc18885270bba 0x2aac39a8c7b1aa6 0x261c3a887bb10be 0x40c1a0842d0f3a))) (q (q (w 0x6ac0318c1504c2 0x926008800112b2 0xd340f7832704f9 0x55c488825d8492) (w 0x314096811701b2 0x256403182610682 0x255206cc0110002 0x18c130834104ba)) (q (w 0x45e008800112b2 0x371c0778c7b0529 0x269c3dd885f07da 0x1e544c38b57128a) (w 0x2654120800b03f2 0x88402f88ff0012 0x10b408b81351146 0x305406c82610206)))) (q (q (q (w 0x6ac000895900c6 0x17ba005c0111222 0x45e6e380ef99aa 0x10a46fc8df1094d) (w 0xe4c2aa85510842 0x10b41408ee709f2 0x2c0abc95512b2 0x18c13081030682)) (q (w 0x244406c800112b2 0xd040ab400b8022 0x256403182610206 0x4448880d90002) (w 0x8864d88e5c82af 0x16c43dc86850c8a 0x18c1898e7302aa 0x6ac008800112b2))) (q (q (w 0x86426782da84bb 0x26fc69286ba8433 0x18fc16683ab07c6 0x2d401781ef0432) (w 0x2b1c52181d5015a 0x2403e83a902c6 0x17c0d58103085a 0x33c451817d0c12)) (q (w 0x4400089591222 0x3440ab80d904ba 0x9f445040b58016 0xcac35c886511fe) (w 0x18c13083410c7e 0x58e008800112b2 0x8663dc89b1149d 0xc2c0f78735184e))))) (q (q (q (q (w 0x1f40b1822f052e 0x17c15085810012 0x44000895902fa 0x157c253853d0356) (w 0x39cc10c815482c7 0x6ac05a853d02c6 0x2c06788a302ae 0x44ac80631222)) (q (w 0x1e7c125400b8022 0x256403188651326 0xe6a05ac0110002 0x9840818341085a) (w 0x44000895900c6 0x24bc148870882af 0x30ec61c81570a4e 0x44ac806318f6))) (q (q (w 0x14f427c850b0022 0x36400580b514ce 0x25dc05e89ba82af 0x18c3db87b90f5a) (w 0x1a84008800112b2 0x299c2a289851aa6 0x2c0ab80bd816a 0x13e4140839a82af)) (q (w 0xd0421688a30aaa 0x55c06c82610206 0x44000895900c6 0xb446168b4c8433) (w 0x14f427c850b0502 0x18c067819d0c3e 0x364008800112b2 0x8640ab800b0662)))) (q (q (q (w 0xc441f384308017 0x1454519844081b3 0x123c2b2892f08e6 0xbdc2d2859f09a2) (w 0x17d422989590b72 0x55e2aa82810d32 0x2b342e28a531105 0xe4a10cc469161e)) (q (w 0x9847738edd02ae 0x10b41a0810300c6 0x44000812d12b2 0xc2c19241578016) (w 0x305448883dd009a 0x289c067819d109a 0x2e7407f81571146 0x10a404a84f10012))) (q (q (w 0x3e2c2348edd0b72 0x3b9c1c982810016 0x18c1308957025a 0xd04008800112b2) (w 0x1102026c42d0206 0x251207fc62308e6 0x17d400580ff0132 0x9841c982810d32)) (q (w 0x10b4081834100c6 0x44ac812d1dce 0x16a400440998022 0xf7414d40ff8842) (w 0x33c04880b3182a 0x131c01488a303a2 0x16940c080ff031a 0x119c26284bf0b36)))))) (q (q (q (q (q (w 0x2644338623094e 0x9841c9804d0016 0x1a64216834100c6 0x255c0968ee70502) (w 0x40c008800112b2 0xbdc21385a881ff 0x166c0c080ff0012 0x131423384bf0b4a)) (q (w 0x26443384a70c46 0x3b9c34c8393009a 0xd04216812d0502 0x256403182610206) (w 0x255c00580110002 0x26fc05e8910809b 0x44ac83e30842 0x2664ab804d0022))) (q (q (w 0x17c16d84670011 0x18c0ac8944817b 0x114c008800112b2 0x3fe02689570016) (w 0x2f4488826b1289 0x2564031809901fe 0x255c00580110002 0x10b408181d30356)) (q (w 0x217c07740ff809a 0x2b543dc89870c82 0x114c47f840519f2 0x255c02682050016) (w 0x44000895900c6 0x25c07f894501df 0x134216810303aa 0x3fe4ab800b1dba)))) (q (q (q (w 0xcac13d83ff0715 0x25dc4d885e8825b 0x39cc0aa87b90d0a 0x11cc10c812d02af) (w 0x6ac03182610012 0x440008959009a 0x255c005846108d2 0x75405580b30122)) (q (w 0x3fc026842d0206 0x2f413589108123 0x25140ac80ef0132 0x18c0ea80970122) (w 0x114c008800112b2 0x74c0d589570016 0x246026842d0206 0x244418c82c901dd))) (q (q (w 0x8140ac826b0192 0x44000895900c6 0x6ac4ab800b08a6 0x134216810303a6) (w 0xeba04cc091011e 0x882055c17d0542 0x5543dc80d10d0a 0x6ac0318e73182a)) (q (w 0x25640268edd0c52 0x2c04c89450002 0x2612059c01112ae 0x2d46a98a671e72) (w 0x18a405980ab1222 0x5ec04c89451dba 0x10b40e9809102fe 0x255c026800b0206))))) (q (q (q (q (w 0x354c2d984a28123 0x2d45338545130a 0x18a04cc04d12ae 0x44000895904d6) (w 0x2ae02681ab12ae 0x2ac4a289eb0131 0x84a005c9570016 0x24440be805f02c6)) (q (w 0x24402689570016 0x25640ab80628017 0x6ac4ab80110002 0x9244aa405f809a) (w 0x24441888573026a 0x1ee430f873518f6 0x33c2468549021e 0x13402f800b1146))) (q (q (w 0x44ac806312ae 0x33c2b5400b8022 0x18c00580371146 0x136008800112b2) (w 0x2c02685611ee1 0x44ac800b0c62 0x158c4a2405f8022 0x1342b086e10f42)) (q (w 0x18c64287b912ee 0x44ac800b006e 0x255402f81ab0022 0x39ec097404d8022) (w 0x25541408a8b0bea 0xdc18981fd128a 0x13f431f8c4100c6 0x44ac800b009a)))) (q (q (q (w 0x4ac39840378022 0xdc1618c0a80bf 0x2564005804d09fa 0x10e2005c0110002) (w 0x2c44340118dc2 0x17d446488fe806f 0x14ac1be8a8b1f16 0x1b840fe8313006e)) (q (w 0x2c345803112b2 0x9045ab404d88e2 0x69423888ff07ca 0xdf41c882431222) (w 0xec401983611146 0x25643708011009a 0x46005868b0062 0x92026c2ed17b9))) (q (q (w 0x960e181ad04fe 0xd241d180cb0099 0x330c3d189770ed6 0x56c237820303e6) (w 0x1a8424e883f07ca 0x24444ab892f11fe 0x17d401288a30ff6 0x445d68f8b0d32)) (q (w 0x3b9c298837d0722 0x1a2c0188959006e 0x228a026c4710016 0xbbc3844025804a) (w 0x10c5e840638c56 0x4143038edc8087 0x1e9c39b85e30cda 0x3654195804300c6))))))) (q (q (q (q (q (q (w 0x3e0423a87770f2a 0x13434c85f508de 0x9041978bad125e 0x14c47c5837d11fe) (w 0xc44ac8ee7006e 0x94238800b0d16 0x2564773837d0722 0xdc005868b0062)) (q (w 0x128c31689ec804b 0x1ad43598545000a 0x251c1b184728087 0x256401d803706fa) (w 0x136005868b0062 0x1c543dd800304e1 0x273c136879b130e 0x13424181fd0926))) (q (q (w 0x25641be88ff065e 0xdc005868b0062 0x255c238803b004a 0xdf401b40038022) (w 0x1eec42f800e809b 0x2f840aa898707da 0x3e197848316fe 0xec06e81f90531)) (q (w 0x27b404585d880c7 0x10dc2b286df0cda 0x1a0c34e84a3095e 0x354c35c86b50c7e) (w 0x162c409882910ca 0x7741f183ed07de 0x18c45181a50a92 0xc44ac85b3085a)))) (q (q (q (w 0x3c00180370016 0x11c44ab804d11fe 0x94008803b0d16 0x21942ec80428063) (w 0x353429f81f51052 0x20fc1f28abb03de 0x3c01889110d42 0x255c001804d11fe)) (q (w 0x942d9803b08e2 0x149451f40038022 0x145c07b82d4801f 0x964b081468023) (w 0x9f2018c12712a9 0xec18340438076 0x18e2d985d6809b 0x2a22045c21b04a9))) (q (q (w 0x147c58140918076 0x2ae10d85368133 0x892059c60508e1 0xcdc30e40b58436) (w 0x32628a84a0817b 0x2cc206ec7050001 0x3d42d240ef8016 0x2ee05d829281eb)) (q (w 0x207fc1270731 0x814090410f8466 0x4b60b684888243 0x2562097c42112b1) (w 0x10444ac4135882e 0x55e33e895882ab 0x25620b1c41912b1 0x10944ac417b8836))))) (q (q (q (q (w 0x5fe211895882fb 0x25620c0c67912b1 0x15dc4ac41ad9dce 0x74636e89588387) (w 0x25620e9c6d912b1 0x1b5c4ac41d58db6 0x7ce36f895883bb 0x1bda0fac6c90d01)) (q (w 0x54c45141f98d92 0x4de09b88a282a7 0x228a101c55f1145 0xf2c45140838106) (w 0x8661e988a28427 0x228a110c3d91145 0x70445142258772 0x6fe0df88a28383))) (q (q (w 0x228a0e2c1c51145 0x1d445140e581ca 0x1f603e88a280eb 0x228a03cc0791145) (w 0x6d445141b7836e 0x8ce2ad88a2836b 0x228a0e3c1c71145 0xab445141b98372)) (q (w 0x57e0af88a28487 0x228a0aec15d1145 0x4f410a416182c2 0x1e7c4d88302827b) (w 0x51a10ac8531092 0x15e40ee41478302 0x92e75f86c28493 0x7ca12ac93706bd)))) (q (q (q (w 0x19b41d6825d97b6 0x9b609781f284d7 0x13e2138c51516c9 0x74a13dc5890ade) (w 0x1454242427d825e 0x18dc5e9427f88de 0x81406d8d8e8523 0xa56072800881b7)) (q (w 0x92a0b0c07902c1 0x115425e42978432 0x1b6325854700da 0x21d443c8ae510f9) (w 0xa6e09a81d28533 0x1a32156c13503a9 0x58c04a42af92e6 0x5542f042bd82f6))) (q (q (w 0x8de11b81468587 0xb264c3881b0ed9 0xfec0d384590231 0x136345804c8233) (w 0xdfa0d3c02902c9 0x67404c42cd98f2 0x194a16ac0c501ce 0x6142e185bf0c5a)) (q (w 0xb6e1918df4830b 0x79c2f9848b0bd9 0x91c02383530c6e 0x11c45dc87c083cf) (w 0x41f884830866 0x1f0400042478412 0x11c45dc8911188e 0xbb610480010782)))))) (q (q (q (q (q (w 0x79c47d81ef1081 0x219c176836f06a6 0x42a9800f08a6 0x1b0a0f3c24701c2) (w 0xbde75f82ed83f2 0x1a3c4298993111e 0x22bc47d83130c0a 0x4345842d06de)) (q (w 0x91e0f382470412 0x28245028c9d0f85 0x69464287b70f76 0x91c1e0822108e2) (w 0x79e000820903ce 0xc4c5dc851714dd 0xf5c1108471033a 0x8260f388870002))) (q (q (w 0x203c025853d05d9 0x10b46de81ab10a2 0x8240f388870d16 0x472123c00112ae) (w 0x39c1a984f90166 0x6746428470823b 0xe8408e823505db 0x221c42988491326)) (q (w 0xb44000894503ce 0x824023863f0aa6 0x11c64e8470808f 0x255c0008945048e) (w 0xb6c1ea40478076 0x7a40fc8142823b 0xeac5aa83530732 0x4345842d1e2e)))) (q (q (q (w 0x39c1108ebf07c6 0xc740c5836883cf 0x8415981e91c86 0xd4c1b78ebf0756) (w 0x26ba010c22101ce 0x114429877f17da 0x2424458890d0fea 0xdbc1a988870042)) (q (w 0x411080e703ce 0x94a010c3eb07c6 0x221a0f3c045183e 0x82600080e105aa) (w 0xf041d581e90885 0x91e4c982ec846b 0x214c3fa89291171 0x372123c001048e))) (q (q (w 0x8d412388b50626 0x42e383c106a6 0x38941b78887033a 0x2cea06ec02107c6) (w 0x3b457442359e06 0x22e4301813315de 0x37d41918235116a 0x171c0ce80dd018a)) (q (w 0x38941e0836f110e 0x841f883e30002 0x694642844281bb 0xd4c1cc81e90286) (w 0x214c4c987190412 0x23ec1e083ab193a 0x37447b88af1e2e 0xf8c1f8803b0042))))) (q (q (q (q (w 0x255c000868b085a 0xa842534021808e 0x144c49540dd8756 0x1eec5028c9d0d2a) (w 0x4ce0008f0317b2 0x171c0a1c4eb110d 0x11c409983d70002 0x24bc104837e846b)) (q (w 0x8d434a88530e32 0x11c4781813307ae 0x8402389570002 0x11e2558bba8043) (w 0x8600080210b55 0x3a92099c1a704f5 0xeaa0d3c3b3011e 0x25e464e42098162))) (q (q (w 0x200457242358ac6 0x1304011821e848f 0x17ca011c0770996 0x359a03bc18105fa) (w 0x371c71d8a1f013e 0x87e00588ea813f 0x4fe47f813f12a9 0x2442150c5591229)) (q (w 0x134c036413f827e 0x8a61148cc080db 0x11bc11d85af04e9 0x83408e42b3933a) (w 0xb560d2861a823b 0x26a448a8353077e 0xdbc1c289031182 0x67c0e5869485b7)))) (q (q (q (w 0x67c3f141cb8a1e 0xc0e1f181d285fb 0xeb2183c0790129 0x2218ec60b026e) (w 0x5fc104432580fa 0x5f60be831c8413 0x1a4218ecde90d81 0x5ec2bc43218642)) (q (w 0x2520eec1dd03a6 0x59209bc665026e 0x74a041c2030106 0xd8604a835782ae) (w 0x1eca1b1c181094d 0xaf422843678a2e 0xe460aa81d286d3 0x131c261811b09f1))) (q (q (w 0x11440e182de8237 0xe6e0aa839383aa 0xc921d4c0e507ed 0x1624192c1650786) (w 0xec62d0860b0ade 0x5862b7813b02c1 0x15bc29285890265 0xece10480948267)) (q (w 0xb721dcc1c5036e 0x182c10443c3825e 0x6d60df81b5012a 0x36f4429849f1091) (w 0x77e0ef8ad0837f 0x171c4bb88490111 0x70c15643cb904e 0x123c014815c87a3)))))))) (q (q (q (q (q (q (w 0x1a640e183b10276 0x162413d859f0b4a 0x14c40d685a10ade 0xec673f84708053) (w 0x1a621e9c9451276 0x15bc13d85a5091e 0x6b4298802907a6 0x10ea014c9550b42)) (q (w 0x25521e9c9930e0e 0xf7647583d98712 0xc1c0b240298052 0x572104c17d0412) (w 0xca40ff413b8276 0x21940b9415d8052 0x80418983d3103e 0x574059847102e7))) (q (q (w 0x40c4a280291242 0x2ce11086c28053 0x256c0aecc430466 0x2552183c8eb0712) (w 0x2bec73f89570a42 0x244419880da87a7 0x310c60085710c7e 0x149413d845312ae)) (q (w 0xa4183894507a6 0xa44ab430788e2 0x8cc05981fe8053 0xa618380291886) (w 0xca4183c03711d5 0x2cc10f43e79242 0x8ce6218233110e 0xf9a1f9c32911d5)))) (q (q (q (w 0xf8c5ec43e78052 0x7a43dc89110756 0x206400487870d42 0xd4c03380270582) (w 0x1924189820102ca 0x19cc4aa4027928a 0x19241898ad900cf 0x1e1c6ad83aa87ef)) (q (w 0x10ec04a87b902fe 0x9c0c681b9038e 0x8041fb8911077e 0x15bc4a286490626) (w 0xdc47583e701ce 0x8cc4ab80291242 0x9e2013c0291242 0x1ee43bc8c85021a))) (q (q (w 0x8040b3817307ea 0x11da014c3130c0a 0x5744ab410d8626 0xf9c013802903fe) (w 0x9e2388921128a 0xd344bb88490ee5 0x4bc1914029819e 0x5ce0d6895482bb)) (q (w 0x269c3c682ef051d 0xcdc1898817103e 0xfb4188826682ff 0x371c1a28a1f0faa) (w 0x2cbc4c3885f1aa2 0x11f428441ad840a 0x30c095857508f6 0x1c3c06580f9100a))))) (q (q (q (q (w 0xc7c139823d1186 0x30e3f8832f040a 0x1e6c38a8be70359 0x1e544d3832f05de) (w 0x4c207cc205165e 0x2b4409082410b0e 0x269c4aa80f9125e 0x2cbc3cd87150f2a)) (q (w 0x1a6447f85f5040a 0x5cc475895506fa 0x25141ec85250206 0x237207cc921004e) (w 0x7fc07c4121918e 0x152c323807e8257 0xfd417c813e8263 0x1a2c1aa868f1092))) (q (q (w 0xfd44e941ad8c0a 0x71e1b788fe8373 0x251407c812b035a 0xbbc06140f99242) (w 0x1a44d38715125e 0x1e243ca879b0376 0xb24083832f1ab2 0xdf431f831311fe)) (q (w 0x25546218c010212 0x251410283d312ae 0xf7407c8921004e 0x255a083c1ff0187) (w 0x1eb448940f981f2 0x8042e1881702fe 0x2a1422983e5066e 0x300400789110c7e)))) (q (q (q (w 0x3e4621855305e2 0x248406181070c0a 0x41c0e38945004e 0x30c01883068187) (w 0xbac27340f99242 0xaec64b85430862 0xe8408887bb00d2 0x1de43bd84550f0e)) (q (w 0x24bc0228bed023e 0xa0434c81bb0bea 0xc4c1008b4f033a 0x221c07c89550c92) (w 0x9c49080c3128a 0x30c183817300ce 0x354422f40f99242 0x26c40d0872d1872))) (q (q (w 0x21f442988491326 0x18141ef868f0262 0x354450f4107928a 0x21241f486411362) (w 0x1a3c09889a51306 0x2a7418883190d42 0x251430283df1222 0x3e41838107033a)) (q (w 0x6e449080c3004e 0x3e64a280f90c0a 0x19c4ab82f111b5 0x3e444380ff0626) (w 0x24840618027060e 0x30c18384ed02e6 0x310c4ab40679242 0xc1c2158956820f)))))) (q (q (q (q (q (w 0x42606180f91242 0x44610683c909fd 0x42607c81070211 0x12dc2e181e516cd) (w 0x1e341d08cc101e2 0x211c42988490e32 0x67408685170d26 0x18fc18982010c0a)) (q (w 0x255c1788c011222 0x4240838945110e 0x30c18380f900ce 0x53a013c0271242) (w 0x9c23840679aa2 0x53c19a8cc4804f 0x83c6a88dc7131a 0x212460c89b103f6))) (q (q (w 0x9a061c68f0262 0x190464540278076 0x182c0be83b281f3 0xde01b8920820f) (w 0x11bc0628eb104c9 0x145407b83bd07aa 0x43601888ea8213 0x10c208fc3bf1541)) (q (w 0x2bc1cd412b8606 0xb7c0b0836882e7 0xa040b9859f0386 0x7240e7856f015e) (w 0x12443004161804e 0x4cc13d85a502be 0x72405785250b12 0x5841cb856f004e)))) (q (q (q (w 0x4ce01381cf0652 0x4d422883d105bd 0x72405781cf0266 0xaf41b04161804e) (w 0x11cc03b84a709c6 0xddc324885715a2 0xa042cf81c30b4a 0x255c05781c90ade)) (q (w 0x1f6c4a28471065e 0xddc47f802702c2 0x5ce4758955004e 0x189c2398b2506a5) (w 0xd4c016808682fb 0x169427c84e509c2 0x16140be408785a2 0x240444480871262))) (q (q (w 0x5941c188bf12b6 0x84c073836b0702 0x7240b0856f02e6 0x21e01380af128a) (w 0x24ba0b0c2ff004d 0xe0c47581610192 0x269c0ef8945004e 0x2514102834d0f2a)) (q (w 0x23ac0b080cf015e 0xddc47f80270706 0x25540438471004e 0x9c428a8144810f) (w 0x70c752414581ee 0xed40ea83ad02c3 0xd540994173815e 0x5fe2728a9e8267))))) (q (q (q (w 0xc7c149801301f1 0x2346b5853b0f06 0x2f1c094816f03c6 0xe941d187e50fd2) (w 0x269c3d687151332 0x24443ca879b0d42 0x25c475832f0ac6 0x10b41f18155057a)) (q (w 0x6c1b140138c0a 0x7442cf866d0aa2 0x114421f8234811b 0x3e600988eb015e) (w 0x21c07c8a47110d 0x3e64a28133004e 0xb7c0de81c30119 0x23ac5c4850b01f2))) (q (q (w 0x9c05789450026 0x4e23880870266 0x4c046c381110d 0x6040e94013804e) (w 0x255a099c4a701f3 0x24ec0e640138026 0x25140438605004e 0x255c2388013110e)) (w 0x27 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523808833),(1,136904566120501),(2,4095668131704727093292),(3,76467251603519573124653077),(5,4362510361),(6,544992183720534057),(7,990899682308989024),(8,15237555592119739269145),(9,76170739107693262635720728),(11,139100837740572),(13,544996034964021289),(15,107605761608481293048651812),(16,125352849408065),(17,547231461749161824470487310380),(18,1071982617543622758),(19,125357211500640),(20,36573732524358744519450649),(24,12147687468),(25,1139494272970956844),(26,314474552489283639903881887780),(27,12886147125),(28,572010483151200281),(29,169),(30,869298094726365335),(32,3542139691658289332240),(33,15302295589),(35,3911115112127941615620),(37,12987079838376688615449),(38,15301812329),(39,139101174456416),(40,37783433413502233599352885),(41,544758906991466359780726218900),(43,4686036000204541804589),(45,517278381691273800751514574835378534268953),(46,70126147119322284827148440),(47,129660651686286319889317907),(48,940927521757122252442610016281),(49,15906676860),(51,940872212699804012422489153557),(52,90673421170501635002310673),(53,47189744013586439561151218959150981140),(54,128452095013248739093880861),(55,9445854487397878513705),(57,38388006895661207014055961),(58,79724056453148),(59,71335294218790557849731174),(60,79724055724060),(61,1482921),(62,77524495597596),(63,563016481123401820),(64,25234571385),(65,7564011834921724510236),(66,1630311),(67,9298185926232087920736),(68,1693419986250965033),(69,1031424931727171628),(70,12953493528),(72,109963377836135),(73,7084369449263758581824),(76,84629271813875194875027476),(77,1116976276981882953),(79,34713786161094705526109933431833400411447147872281),(80,15089562766279528562692),(81,125907236053036),(82,169916022640500409797465516548655590809612129066330422719702777860),(83,58492035665299827319294999847390879761),(84,69827109330999),(85,127558718087212),(87,141300197212256),(88,102816082649132),(89,1153060607593193500),(90,8707894633220998979628),(91,544994935452770340),(92,5608481266640972120088),(93,940924499442613724076392620066),(94,1396151622572630054),(96,9187509983536232071320),(97,4612231011163682807837),(100,30528070417631267571081241),(106,29319144589005041095122969),(107,544996034964373577),(108,11806208973588639588384),(109,32644834507263268620746793),(110,918838790206218284),(111,130304744882234),(113,8707705475438841454636),(114,10000310300),(115,12147925020),(117,141300197163104),(119,4686017983607008895001),(120,10330573015638689914899),(121,51510140719889080027099798538115424272),(122,76472675630909606962905184),(124,1153050709974827110),(126,1441221706257014815),(127,7084369478953727098924),(128,4686013486607672713261),(130,15369535532),(131,842252303611559964),(132,463044284821398074708577222681),(133,125907571646627),(134,8053489708),(135,314474552821514189913232580637),(136,104466155479084),(139,7708107968795435946620843641348112),(140,3501389879884580791183245384953058223531991056),(141,77379997202937884544540768),(142,855786745685680172),(143,842272647463206940),(144,933461802387360064919210106909),(147,16711589932),(149,96723511374062058176118816),(150,7951650457211626985291922197413976),(151,105015911309438),(152,4612231011163683004445),(153,1153033667544596582),(154,106115691372670),(155,7121289991997847896092),(156,106115557138476),(157,66497782988262836293173276),(158,9298023808194400591901),(159,9150422830154576101441),(160,115466435870718984442069041),(161,103366240075800),(162,84628238796214763520204808),(163,1058455874735947878),(167,32039854976023651869237269),(168,2029380566378642440214),(169,88521089064988),(170,106115691405438),(171,131403384602726),(172,309515538777264968922904731673),(173,11437445232199628939305),(174,6936818045461363408940),(175,8117414157133414563868),(176,1004387937511276573),(177,106115691307134),(178,8117414157133011845148),(179,4612231009513542885417),(182,945892580172179104599559045151),(185,58337681401426511886286877),(187,11363649242107526488089),(188,572025878662586393),(189,106115691176062),(190,5030602142816756174802095105540198),(191,77379369928058337626300512),(192,131407411134566),(193,10403119255),(194,272409659170618186667770322254524422474602213674319897),(195,76170960743384612085202989),(196,140754468429868),(197,70729171052466017311842349),(201,4464575970687882534953),(203,125907840032812),(205,513161761837735141173304445499593499738120),(208,1441187617638162449),(209,13909417057456000344119),(211,855786744947286045),(215,98964167467073),(216,4612231007312975994905),(217,4464575966839457521686),(218,6899807447228474556444),(219,106113677910044),(221,1153058407294222432),(223,38388007003771788467740697),(224,106113677860892),(225,122606217838688),(226,106113677795356),(227,12147957814),(228,106113677393948),(229,38387859353258007743143961),(230,12953264180),(231,106115556016156),(232,1153052361390276734),(233,140753461821566),(234,140752388079742),(235,139101173956652),(236,6014115999072938770436),(237,1121526064956866662),(238,1153052359443595361),(240,36573585040484745399869481),(243,402940849268354560117635997261734816776217),(245,57430913249740347497693287),(248,12885893173),(249,130856783429758),(250,131407344418943),(251,106114751537196),(252,1157561456562004065),(255,12886376569),(257,14832738332),(259,89464348029135995418124293),(260,544750443698892149406893965340),(264,1121522214786998420),(265,106115557138460),(266,113945944534690002595438645),(268,139101174472732),(269,125905155678252),(271,12080128025),(272,139100905971740),(273,1062975417483051052),(274,106115557187612),(276,299612924825183629035866103813),(277,139104127393836),(278,130307497500716),(279,8707709976289286914092),(282,837736057922822185),(283,1058455872051396647),(284,11363442076524398977029),(289,139100904849436),(290,8560190070193539817574),(291,4464548947440716587049),(292,1153052357094785121),(293,140754468438044),(294,13909313461468417925156),(295,92919941062758),(296,1153058408301666403),(297,89464975092333711976595481),(298,9335043398780720775212),(299,100616522457190),(300,100617059360870),(301,15975619047790081433655),(302,1071961175321722977),(303,819750800968704103),(305,114852602005907326680547357),(308,563016480653156393),(309,7010609527552369090657),(310,1071978769655718014),(311,5679540209184379206906459680145433),(312,10330505474288394600456),(318,1153052359041409150),(319,99135754595077822269825032),(321,217711691915340),(322,4649079464410648657936),(323,7748657988642724107233244725289004),(325,13134563722822712401956),(326,11363433064927097757721),(328,1067482319873966182),(330,10872856604),(331,140754468479004),(332,93094151109862168509915160),(333,1153052359444062334),(334,102815814148140),(335,1071986469457920044),(336,9297996782744185086015),(338,1058452027922145455),(339,122603667513417),(340,1053937981793255469),(341,1053944579064422445),(342,1153043563351040126),(343,4612231013362907709528),(344,1067481769849749549),(345,65970201126356496619476366079358468100),(346,1153060607593250860),(347,130307900350508),(348,136904768495712),(350,106115691053182),(351,1135037413930401837),(353,8744815142966182453374),(354,8117436684470956949532),(355,6641512482406396600349),(357,1139510222467006508),(358,99515734786076),(359,4464580495729127497764),(360,14564270176),(361,684616970469646391),(362,36573806509506617705570333),(363,9335174027361385979948),(364,881488572200130949032610013229),(365,343034702966404634278431992081175246544941),(366,1058450378654703660),(367,106114751643692),(368,4624849958337784391076444243337257),(372,9150648035978360823976),(374,1441187617906597913),(378,572025880273846297),(379,76473708540480346309533724),(381,227056601096242),(382,299612925157463746132196958233),(384,4464566965137224048672),(386,584378729834503880285938278503),(387,12080840769),(388,4464580488581026750499),(391,139101173710892),(395,1076426838308044873),(397,10330573032681254363144),(398,1139547610761625726),(399,89464348029142593159110664),(400,2535600810963432455492220441853981),(401,855787295844098092),(402,66497856896837420581224476),(403,1121522214451314790),(404,12147064860),(405,15906676780),(406,563016480385097816),(412,14500536991908744052740),(413,4464575966839457521689),(414,16978903068),(417,207273847660636),(423,106390084249003342497554457),(424,1139536611148349484),(427,1153025969956569190),(428,108202698242185890940477463),(431,1139540462862295084),(432,9445588736539574124646),(435,1540297599322873881),(441,1058473471150161964),(444,63473212966836086087654753942924148752),(445,1441187618577834029),(447,103366240927788),(451,140754468380716),(453,1058437182904361004),(456,1153052359444095102),(457,633883637795520619314993168428),(458,1135037413930541101),(463,517281376165952694666648518697424892690453),(464,3416421),(467,140754468774076),(468,846779544282431516),(472,15302459497),(475,1153060608599924780),(476,58337607614439221931376668),(479,103916399665180),(481,8670816494190054064172),(482,13208337187768711503919),(483,1391678812291080217),(484,102816484991020),(485,495212588413667814373094301721),(487,129757741097004),(491,139100905971756),(492,12147957880),(493,140754468479020),(495,12550840364),(496,139101174472748),(505,3490021404),(508,990910678767673506),(510,76169706153098623186862183),(511,15369281580),(515,38083524784860919274651664),(516,38083487868852574695440400),(518,1720444885033402430),(519,106115691405456),(521,106115691372688),(522,7707625164926411917962694180839428),(526,1139531664620781626),(527,125906363687014),(535,16980025388),(540,140754468773984),(543,106115557187628),(546,136352327786616),(549,1860056469052252185),(550,1153058407294640230),(551,60453005919869200270360601),(561,31132533372477877369774105),(565,103366240075804),(568,40),(575,36573843294901777333518361),(576,6287861432944607303451670386704388),(582,15385147560757058314265),(586,886468435824353361939420143671),(589,572025880273846360),(593,4021867644610805334060),(594,3578916077418632683545),(596,8744810659159710703764),(598,56831149712629875514809081044155310108),(600,3911137636723416375324),(601,38387195256939662113415209),(602,38388006895662307666591773),(603,881503981245039526144649830436),(604,70122383573652548253868087),(605,1157564205408632953),(612,69218419628846346780475494),(618,15237474508084322050083),(619,1058471819668267052),(620,89464348038156389416509448),(621,4612231007314519744541),(623,1837537374759501869),(625,114912723607648),(626,114912455172192),(628,16040960204),(631,102816485113900),(633,1031417234407079980),(634,77379369995618929576386656),(640,470474041341872926701439352935),(641,846783026836910651964972564502),(642,1139536614571647020),(643,1022576858021460397710949785621),(646,68629448280515331412614932246259367989),(657,77380439924791254722256992),(658,14563876960),(662,136903761928288),(663,119310501748832),(665,8707705475438841339948),(666,139104060186720),(668,869299194237763628),(669,2361403943108284235792),(678,3911142140323983622172),(679,77378373754336013100236844),(680,14832738400),(681,16980353120),(683,139103053652064),(689,1387210946589925417),(691,103366240075797),(695,14831845404),(696,140754468429852),(701,102815276302364),(702,120959769190533),(703,105556404969513),(705,4464440857750923485225),(708,10268876828),(710,7969876229490519842909),(712,122610378874976),(713,107599010086637867270250537),(714,12952993816),(715,16711360576),(716,12885942392),(718,8191345279406278180960),(719,9445732885817342558304),(721,77379443782593027605930080),(722,9445723876418527690848),(726,125907571597356),(730,4464598511229095051300),(731,31131869235640331313324057),(733,128656887849056),(734,37783396443447941759475737),(739,109959283679257),(744,9297978738109106298977),(745,131407344443495),(746,572025880273846369),(749,129207985283116),(750,125907571097644),(754,131407277252710),(755,128106528039079),(757,130857454583910),(760,127556637737062),(761,130855172620390),(764,84628054184644544429211665),(771,1071986469458370604),(774,136904835899494),(775,128108474212454),(776,128108473950310),(777,94905178264187172429381674),(778,255037713276658311368978759705),(779,4464580475936106160160),(781,4464575972336478789664),(783,563000534916046868),(784,9335174027359237701696),(786,1117020814115668071),(791,4612231011163414421533),(793,141304223744120),(817,1153060605781303405),(821,1067482317055287450),(825,16711589942),(870,13872496534516341743641),(874,4612235524109629186089),(886,141303955857504),(893,4686036011203349413976),(895,216056316706820),(898,544983937785921568),(900,217706389553168),(903,224853215133712),(906,3481897),(907,3514653),(908,3547417),(909,851283137400242204),(911,3252489),(913,3219725),(917,215507366297616),(918,1441187618846138397),(921,208922041360492),(924,3514697),(929,562166742929010381615983158689588224147472),(934,206716307046425),(935,2048741269480400219812491260272662),(936,3514649),(937,84628386370159656615223316),(938,3219739),(941,12953264182),(945,139101174464608),(946,3547421),(947,36573991003988746660323369),(957,3449129),(959,3547433),(963,3416365),(965,3481901),(966,3547437),(968,14610042008051426533401),(975,3547445),(981,3547447),(982,3383611),(983,250090486259217874363533697032),(994,238056481660964),(995,3252549),(1000,139102986403884),(1002,216061149134924),(1008,217710416576588),(1011,224307486343244),(1016,3383639),(1021,102266795630643),(1023,1387164214527172649),(1031,3514721),(1034,218256615301124),(1038,4464580469338432282644),(1040,3383655),(1043,1387138925356883993),(1045,109961364316249),(1051,128108473401384),(1052,208915733127260),(1067,3984960646211776692265),(1079,10330573028283274960916),(1096,1387164214258737197),(1103,1387164214527172653),(1117,36573843362455771744149545),(1121,22064925534484117701410825),(1122,14611532742962956738636),(1126,31435871586986662495100969),(1127,63145591211943497157172616468714012716),(1132,15369576617),(1148,129757741654118),(1150,13909417057456000344123),(1154,4612172460517820334109),(1159,1711436585059000412),(1164,13208364209366676987945),(1165,89464311009550906924777497),(1171,4612172464368526991396),(1181,563007134804385837),(1182,279253417023741977),(1183,1387210952025743396),(1185,4538385488073688784932),(1190,1062975417483559014),(1191,12987079851571164184608),(1192,14020570457040380485757),(1200,125907571744870),(1201,169328347652115),(1202,4464580475937247043625),(1211,3416373),(1213,14966800539),(1215,3121529),(1216,25569468520),(1217,563017031751663720),(1218,208915598770235),(1219,3449141),(1220,1153060608667033781),(1224,16980459741),(1225,3547457),(1227,169328750534692),(1228,3481957),(1230,218255339962372),(1234,544992733879058464),(1235,3383607),(1237,31132238197548901095252000),(1239,12148056108),(1240,3416445),(1245,169328750534676),(1246,3121461),(1248,1387164214124494889),(1250,169882667515992),(1255,1387137825644060713),(1256,106390084249006641569333277),(1258,4686036011203081052205),(1265,208923115102330),(1268,15369412773),(1271,5608373214888088477725),(1277,16980484325),(1280,127558718529717),(1284,3383679),(1286,574473396463384167037719191588),(1287,129757741351061),(1291,4612172457769041264672),(1292,3246874684091592319001),(1293,127558718529700),(1295,3911115109377417396240),(1296,792313665255936879660489957421),(1297,269902968419188923580549472274),(1300,4612231010613926928420),(1301,125906699329684),(1302,544991083940454441),(1307,99516070953000),(1308,563017031751532632),(1312,3219755),(1315,106113677860960),(1319,208915598639155),(1326,1387138925356941332),(1327,4464580470439084851220),(1331,208915598639163),(1332,544992733878943776),(1335,4464580488581832114208),(1336,126041880452183827153264681),(1346,16980484140),(1351,544992733207896084),(1354,1031445275444060308),(1355,4612231010613926993965),(1363,309521886523423810642461958185),(1370,125907571605606),(1371,208915733127276),(1374,1062975417483550822),(1376,25233924169),(1377,127558718136453),(1378,900812292571865191),(1381,869298094726373530),(1383,1121526064956604518),(1384,140754200109158),(1385,89464311135655545251635236),(1388,4612172442925231693872),(1391,1693419987324903497),(1393,1693419987324706841),(1394,1387141124380270633),(1396,855784545454309478),(1398,85838345315541998721253396),(1399,36573843362444225194147860),(1402,89464347790447414392070149),(1406,206716307038281),(1413,139103590490214),(1414,1441187619047448601),(1417,125907840041101),(1420,36573843403007410850627613),(1422,842273747377504358),(1426,8560181062994285076582),(1429,1396149973036711961),(1431,169328482099236),(1433,3800475185030400983044),(1437,36573843362462368478339104),(1439,563016481123270715),(1441,812120101421584147896101838865),(1452,84628386437720248095547414),(1453,1711437685778554909),(1454,1711436584387567645),(1455,36572699533718812222627865),(1462,4612231004565740625940),(1467,572025880273715288),(1469,12953509940),(1471,1387138925357015081),(1472,4612172463818771177513),(1473,140754200092774),(1475,12483272827),(1478,140754468438112),(1479,11437445230550093045801),(1484,139101174407264),(1487,1441205211435065375),(1488,810731505810702365),(1490,89464348029142592689324040),(1491,8412471985915394564120),(1501,3911115109379162546180),(1504,206716307046497),(1505,299614134341569305737127297049),(1507,1396148323769245737),(1510,16710631476),(1511,170979964272662),(1516,1441187619047579689),(1522,869298094726267024),(1523,732891939054826204498636382225),(1525,84628386437713650757304337),(1527,1031445275443667077),(1530,13221798050),(1536,140754468831328),(1539,107598382910851810972770345),(1543,544995485477036105),(1550,1540282205959028806),(1562,141304224292990),(1563,141304223744064),(1564,1441187618846269481),(1565,1441187618846138393),(1566,141304224292960),(1569,141304223744096),(1571,11806488200064876781609),(1572,10920940892388331929605),(1573,1441205211435089949),(1575,13134568226422339739683),(1576,1765480877145907216),(1579,84628054184644544429195281),(1582,1396148323769114649),(1583,10920940892388331905032),(1586,89464348029139843910148101),(1587,1783461189653897241),(1588,767541564736506847820750389252),(1590,227055057289238),(1597,1441187617638129681),(1600,572023680042541129),(1602,1441187617906696224),(1603,1441221704109383721),(1608,1067422939064770664),(1610,12986944727638819987479),(1611,13134563722822712401961),(1612,309521885785522502704942096409),(1614,206716307021865),(1619,1720444884832075873),(1628,1697253590914048327684),(1629,1058448727910678691),(1634,544992733073653780),(1644,4464580493529634439197),(1650,1044961021121700003),(1660,1387164214258737193),(1667,84628386370166254490329113),(1684,106390084249006641569308697),(1689,940942028867007175288410570820),(1692,855784545655701656),(1697,1441205211434917905),(1698,13134644787066249257001),(1700,8449581673792694198408),(1704,208915598630941),(1705,208915598680155),(1707,1711436585126076507),(1722,12214247475),(1723,1153060608667033787),(1727,208915598762029),(1732,1540287703718494281),(1733,206716307038249),(1737,107605761608481292780216356),(1738,1788098380413870109),(1747,14020912673430140526628),(1749,572025880273846376),(1752,106389493953195183352422432),(1755,207261498900500),(1758,206716306989081),(1761,36573991008492346287743012),(1762,36573991008492346287759396),(1763,208915598762085),(1764,11363649242107258019859),(1765,4464580488581161066532),(1768,7708107968794513465291524056358941),(1772,89464975092337560468619289),(1773,141303955857534),(1775,10404391531424638001170),(1779,141303955292224),(1780,141304224751742),(1781,125907571744937),(1782,4686036011202611183645),(1786,12148031637),(1802,107598235323386771469148165),(1813,1765446791144415257),(1816,13134568225872583958569),(1819,940872817863802708718784856080),(1821,1711436584656314445),(1831,84628386437713650757320721),(1833,11437445230550092947478),(1834,1031427680908894356),(1844,30829600855720030204215300),(1849,11806353092075116109849),(1850,140754468577468),(1855,125357748199465),(1867,1387137825308483604),(1872,208922041376893),(1880,1860035029313708057),(1882,1139547610761666747),(1885,544992735825428502),(1887,16980353052),(1892,756693258285949060),(1902,15705350341),(1911,109959283810345),(1913,36573252999091418627907620),(1931,837769594772398143),(1957,544983936980459539),(1970,37178933551661625973080100),(1979,299612925157436709688140177437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2472014 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11420b7c75b004d 0x221a0d6c1c9039e 0xd9a009c01302de 0x168c2e3416f8aca) (w 0x319463441b98a16 0xcdc62e8bc70a76 0x211c3f8816e837b 0x5be30285170d26)) (q (w 0x269c3bf81bd1221 0x6e4349884710a6 0x1814057842d02de 0xaf404b815507c6) (w 0x25e4a2802711fe 0x181410280cf14bd 0x4e41cb416f835a 0x31443741b988a2))) (q (q (w 0x1a4c429871906fe 0x5bc47581390a2e 0xb7c0dc818d0c0a 0x2bc34581030386) (w 0x2bc04b81d511fe 0xa204bc945004e 0x70c16f81ad040a 0x4c04b80af026a)) (q (w 0x23ac4a28027010e 0x21c009809706d6 0x2bc04b82ad004e 0x11c40098087004e) (w 0x269c59588fe8053 0x145c3498dc3108e 0xf8c10086050c92 0x3dc75d4097826a)))) (q (q (q (w 0x159430288ff0a2e 0x2bc04b81d5128a 0x2dea04bc027128a 0x1a4c429879f068e) (w 0x181432485171b86 0x25c4a280270402 0x11c404380130052 0x2e32009c03b12ae)) (q (w 0x4c01380af087a 0x2bc1f083928053 0xac2043c013004e 0x154c08d80978c6e) (w 0x2bc0e985250a6a 0xa40098a47010e 0x16442a74087804e 0x2e3208dc0af0386))) (q (q (w 0x4c01380af07c2 0xe5c274862082df 0x63404b8988831b 0x63621686c30aae) (w 0x148a0dcc5b708e1 0x129c04a855709c6 0x70c0dc80f902ae 0x23ac10c80af03a6)) (q (w 0x23fc0138013079a 0x74c0c683cd072e 0x2bc0148087110e 0x21e0b78013004e) (w 0x75204bce75012d 0x9c0578029010e 0xf8408d82b48053 0x2bc0098135055a))))) (q (q (q (q (w 0x25c3604087804e 0x9c0578b8c812f 0x154c009411b8026 0x1e7c44f88ea82df) (w 0xec44aa869310a6 0x130c07a850b05a2 0x5bc29a86370562 0x46c1dd84471222)) (q (w 0xa6c1b581c3010e 0x25140148377055a 0xec0098027015e 0x9e6a181168027) (w 0x33e44c387bb10be 0x21e1df83aa8053 0xa6475802911fd 0x255207accf911d5))) (q (q (w 0x1524050411786fa 0xcd4527801d0fce 0x27041a68d931aa6 0x191c3cf83a11362) (w 0x249c42988490c82 0x7630282050d1e 0xf0c050c083094d 0x46e2c4871b036a)) (q (w 0x10520b3c50f02cd 0x5c4576814d002a 0x350c71d8311143e 0x312c6a8890f0876) (w 0x287a00ac549034a 0x38ec6a98c39173e 0x46c46f8d431b8e 0x264c3b289b1002a)))) (q (q (q (w 0x59c34788531092 0x251408b8605003a 0x251401483070026 0x2eea00ac9210026) (w 0xb042c985c10032 0x28843dc87870742 0x1acc6ab8e3b0d06 0x192410083131afe)) (q (w 0xf8c1448086803b 0x264c3c68bd90576 0xe24480801d10ca 0xc4c32489050402) (w 0x244456c88fe803b 0xc41898649003a 0x214c4c98026803b 0x299c30288f30d1e))) (q (q (w 0x38413482cc804f 0x26040134029928a 0x9a41ef80290a92 0x4c4a2801d0c0a) (w 0xdbc44380151242 0x11c44ab8887002a 0x7600583f2802b 0x164c3e3801908b5)) (q (w 0x1e1c1d082830582 0x1a0c50b87b90a8a 0x8043248e7302b2 0x251400e8c990626) (w 0x34ca00cc0130356 0x355c2c7890f008e 0x5400c8920803b 0x9e09487428033)))))) (q (q (q (q (q (w 0x2c00981b10219 0xc4c32489048053 0x251449080190052 0x564ab80150026) (w 0x370c62780270dfd 0x21241d088471eca 0x264c61c872d0e56 0x66302869510a6)) (q (w 0x79c0c285471b61 0x1c640d582290032 0x21241d088530efe 0x147434a8851101e) (w 0x5423840198c0a 0x9e0da8208802b 0x8da014c03310f1 0x23fc0ad80bd15a2))) (q (q (w 0x24444aa84a706fa 0x2a1435f855d0312 0x158c3ca89a70c66 0x251447586330312) (w 0x4c01481af002a 0x11aa014c0151242 0xf5c0a1404787ae 0xb62014c0150052)) (q (w 0x14ac27c869908a6 0x1ffc3cd899912aa 0x15c435f89110c7e 0x221c3198ebf0b12) (w 0x2514014801511d6 0x21e4908013035e 0x230c50f80cb00bd 0xfbc1ad892f17ce)))) (q (q (q (w 0x12dc218844d047a 0x2b4c18f8273192e 0x1c543c589990f76 0x22443ce879b130e) (w 0x1a6447f85f5065e 0x804189852b06fa 0x23ac44389550c66 0x17e00981a5128a)) (q (w 0x21c02f860519b1 0xc4c00a8013128a 0x2ca02fc9210052 0x5402f86331d7e) (w 0x13e4294817c810f 0x21241d085c308a6 0xdbc31f80b70d1e 0x3afc07388870d8e))) (q (q (w 0x884043868b0c0a 0x17c4a280290402 0xf6402f4087802a 0x21c0d28301110e) (w 0x4c4a289210052 0x146c07b874e8053 0x17e4a28ad1125e 0xf043dd80970255)) (q (w 0x26ac56989110ef6 0xc4c00981ab00be 0x23ac31983870402 0x23ac33989450016) (w 0x5449089550016 0x20cc00c405f8052 0x1c3c1f1826f0f92 0x30ec6258b190342))))) (q (q (q (q (w 0x214c38c899301b2 0x14740d586050d2a 0xf240ae80088033 0x3fc02380191222) (w 0x251449081af07ae 0x17c00a86ad0026 0x2cea00ac0290206 0x5400cc9210356)) (q (w 0xa402f86050a3a 0x562388013128a 0x142013c589004d 0xec00a40298d5e) (w 0x21ec00588dc802b 0x14608f82a0808f 0x255202fc24d0d25 0x30d414b4087871e))) (q (q (w 0x2de49d89568167 0x17dc009850f00bd 0x23ac02fc9450402 0x54043847108f2) (w 0x3661c08014817b 0x21c00a40bd817a 0x1d9c33182e0810f 0x5461a805f0a32)) (q (w 0x17e00989450bee 0xa6c33680d7125d 0x30d405e85a700be 0x11c44758945002a) (w 0x19245c0405f810e 0x46e238811792ae 0x23bc28c86490b69 0x11c4100811b11c6)))) (q (q (q (w 0x4c4a2808700be 0x215a02fc0d9017a 0x18fc14d83910ff6 0x8644aa831d012e) (w 0x30d423888eb128a 0x135403540bd802a 0x3ad435f89110a7a 0x325c603863f0c96)) (q (w 0x1e743cd87171332 0xa340cf80cf0f2a 0x23ac2fd85a7110e 0x251461a80bd12aa) (w 0x11c402f80150026 0x25144758471022e 0xd34003801e80d7 0x214c424879f0742))) (q (q (w 0x221c10085f70d9a 0x17c2168013128a 0x1ac23888eb002a 0x2f654b8956803f) (w 0x36620383390e55 0x1ac00f80bd11d5 0x2f344aa401f928a 0x1ae1a08015085a)) (q (w 0x1b3444340bd803e 0x11c471883a11092 0x30d44c4863f017a 0x17c00a8013128a) (w 0x28a44ab401f803e 0x7c05e84710402 0x5ec124401f928a 0x2f6059801480bf))))))) (q (q (q (q (q (q (w 0x376c4a2806f016d 0x23ac23880bd12aa 0x24ba037c015003e 0x4c44380d515a2) (w 0x23ac0378471003e 0x21c4aa80151bb6 0x2f62878dc480df 0x264407c818100bd)) (q (w 0x4c05e863f0d7e 0x13461a89450416 0x7e037801f002a 0x1bc2388605016d) (w 0x7e475801f128a 0x30d41e6809703b9 0x7c00a801312ae 0x1be1c1895480bf))) (q (q (w 0x11c200fc06b003d 0x17c035c94504d2 0x75c00a401f803e 0x11aa02fc957003e) (w 0x7dc08340978272 0x2de0aa81cf08a2 0x221a05ec1cf0771 0x1f144294087810e)) (q (w 0x541ba868f040a 0x251423880870c0a 0x2e40b240d591d6 0x1e40e280090046) (w 0x15ec08380dd03ee 0x214c3cf899710fa 0x30c09a868f039e 0x35443c8ba7072e)))) (q (q (q (w 0x1a2c130801f002a 0x2514043860500be 0x27c18f402388e2 0x2b4449783b10a36) (w 0x19dc0d4803f1232 0x31745e388350e56 0x371c71d88ff0faa 0x25546ed83771aa6)) (q (w 0x20843a8871510be 0x1e743cd8987134e 0x17c00989970f2a 0x11c44a28205002a) (w 0x376c05b40878046 0x21c4888955017a 0x20a043c01f002a 0xf0c253800901ca))) (q (q (w 0x27e0e789110af6 0x265c04f80bd1221 0x11c41308205072e 0x214c3cf868b0206) (w 0xeba04fc51d0d22 0x27c00a40b782a6 0x8c0438945003e 0x14e448840878026)) (q (w 0x81425288fe813f 0x2514009808708e2 0x217c5ae40b98046 0x2514102834d130e) (w 0x4d404f801300be 0x1c5c0a581250172 0x11c4102834d0f3a 0x67c4a28015003e))))) (q (q (q (q (w 0x33c02f80130a92 0x8e4758023010e 0x7c01180970029 0x540468022810f) (w 0x7c0188022812f 0x52405f8dde813f 0x1fb4391875500e2 0x325400e864709ba)) (q (w 0x1c643a98beb15de 0x8a41d088530eca 0x152442489b114ce 0x203c1a7819f13a2) (w 0x1474302869510a2 0x27c04381390ace 0x17c011809708e2 0x25140098015003e))) (q (q (w 0x25546f3824a8027 0x449089570432 0xddc6ba40158026 0x25544a2801300ae) (w 0x4c0008921002a 0x12cc4a2401591d6 0x32447f401d8026 0x38c45688377125e)) (q (w 0x221c146879b1332 0x11c46f38101071e 0x4c000892112aa 0x7e00a894511d6) (w 0x1e7c1c7828d110d 0x44908d45103e 0x8e23889450026 0xcbc63487d518a1)))) (q (q (q (w 0x23fc4978c9708ae 0xddc56885f505b2 0x1adc2a1854b0572 0x266442f86ed00d2) (w 0x261c03989a70f16 0x221c14687950f36 0x255423880230b2e 0x5400f86490d36)) (q (w 0x449088eb0416 0x248200ac013128a 0x107200fc0130042 0x255c011c2191d7e) (w 0x214c3cf8ae5003e 0x25140098021193a 0x255c10c8762803f 0x5400f847080af))) (q (q (w 0x11c43028aa6803f 0x251400f805f8d36 0x7e4758013002a 0x1bfc2b485410259) (w 0xd3414580d3029e 0x203c7a583090d0a 0x784504879f0742 0x2144427851900da)) (q (w 0xb3c42388531092 0x4c02684710d1e 0x7c4a2820b002a 0x1c6077888680db) (w 0x462036c06d11d5 0x24444a180db00d2 0x4c600804f0c7e 0xcbc0368c3d0416)))))) (q (q (q (q (q (w 0x325c3c587950f5a 0x23fc5bf879b1332 0x1342388945003e 0x24844ab8375002a) (w 0x4c02f80130042 0x1d3202fc945002a 0x5dc4bb8849009a 0x7c4a28015110e)) (q (w 0x248200ac8eb00be 0x54009800100de 0x7e169887a8003 0x23fa02fc00d1229) (w 0x24841b580698152 0x5400080130042 0x4c4ea894480db 0x136000804d00da))) (q (q (w 0x844908b9912ad 0x13400a806d8026 0x540358000802b 0x23d422589068003) (w 0xb8c40a8790802b 0x376412980991c2a 0x214c3bf87190002 0x21241d082050d0e)) (q (w 0x1e7c1a589450c0a 0x1364a2820510a6 0x4035c30f12ad 0x371c199814e80df) (w 0x4c41a683471aa2 0xe5a043c2050c0a 0x11c413083410d16 0x13406280a0812f)))) (q (q (q (w 0x11c420582dd125e 0x24440e48001039e 0x8144cb8097110e 0x1e7c42489b1010e) (w 0x1bc302868f10a6 0x932026c94508e2 0x814347804d08f2 0x13623889450c0a)) (q (w 0x23aa043c0010651 0x21c475404d809a 0x38c0fb8be4812f 0x10b46fa80df053a) (w 0x244204fc39d0272 0x23fc6fa89af04b6 0x4c34788530002 0xdac04f89450c0a))) (q (q (w 0x4e41bf84710002 0x14ea026c001009a 0x315c3d7811302d2 0xd343ce87510002) (w 0x14540678945040a 0x1c5418f827505c6 0x33c022834d0f36 0x39fc2168887125e)) (q (w 0x27e4a28471040a 0x7240e7856f0649 0x27c00081cf0752 0x217c0a0831e813f) (w 0x1e6c4c38a090e2a 0x265c1fd86150f2a 0x1bc47f809f1222 0x25141028e7f0026))))) (q (q (q (q (w 0x11c4443892f008a 0x2e61bb8954813f 0x23aa04fc04d013e 0x27c08640bd87be) (w 0x14ea04fc04d0002 0xf142018ba5007e 0x17ec5c7824115a6 0x9444d388210e2a)) (q (w 0x25543ca879b0376 0x25142168205104e 0x4c075809f05a2 0x11c4026888711fe) (w 0xfe00080bd0002 0x43400983fb1279 0x221c47f803f1222 0x13405c804d0002))) (q (q (w 0x103c1628450807f 0x244205ec1cf073a 0x139447f80bd003a 0x25542d2837715a2) (w 0x72404388eb01d6 0x27c168803f0ade 0x762388001009a 0x214c090879f01e9)) (q (w 0x181400e83810d1e 0xfe0378471128a 0x255401f83750039 0x265a01fc01d071e) (w 0x1e7c04b89110086 0x2514302868f10a6 0x1624192838108e2 0x73c00e8a470ade)))) (q (q (q (w 0xe3c4aa8001007e 0x95411a401d803a 0x1b447089450002 0x4c01089250aa6) (w 0x269201fc471003a 0x4c50f810f0322 0x6846a889450c0a 0x19044c989b1190e)) (q (w 0x36ac09888531092 0x251430289210d1e 0x25fc75040438026 0x74021404d8d1e) (w 0x7fa01fc03f08e2 0xfc0008329003a 0x76009801d0b32 0xfe00e80690025))) (q (q (w 0x73c3e840438b2a 0x221a036cebf0002 0x1202021c04306ea 0x1eac11c8dc91c9e) (w 0x329c438879f0e32 0x2514288803901ee 0x19b400e80130d36 0x28201cc0010c0e)) (q (w 0x2dc117406f8002 0xb7c20780950162 0x21e0e781b7038a 0x21c1d4803900dd) (w 0x23fc01a891101be 0x73c2168945040a 0x7400980430002 0xd423588ea806b)))))))) (q (q (q (q (q (q (q (w 0x11c44ab8001039e 0x243c32380a4806b 0x1a6c28e80010df6 0x203c42489b1108e) (w 0x746de821510a2 0x1f8201cc9450026 0x251432080290a1a 0x151429f80130d36)) (q (w 0x1e7c4238bc3003a 0x214c10288490742 0x2514302801d0d9a 0x319417182068053) (w 0xe43238379143e 0x1ac4487816d014e 0x8146e489970052 0x1dfc4d8880f16f6))) (q (q (w 0x21244288a090f3e 0x1814366884710a6 0xd41aa842d08e2 0x10c00e851d128a) (w 0xa64ab80130d36 0xa601480b90069 0xa200bc1cf002d 0x84492402980da)) (q (w 0x2a445740358026 0x10e01489208073 0x38da036c24305ed 0x25146438d4301fa) (w 0x4a037c01d0026 0x1ba043c01d129e 0x214c42489931362 0x251423886050d1e)))) (q (q (q (w 0x1b40218029006a 0x7400080130d16 0x4c01485990052 0x24845bd803e8053) (w 0x740388012806b 0x73401ac0350052 0xfe00e80130126 0xfc2388a2d1289)) (q (w 0x248401a837511fe 0x218c4078086806b 0x840d2854916b6 0xd400e80130052) (w 0xc600080310043 0xb5a01ac02112a9 0x1664000822b0aba 0xedc25380130042))) (q (q (w 0x12d44ab403f8dde 0x4c00e8945040a 0xd4238803f0052 0x23ac00985990002) (w 0xc647f80210062 0xa400e807312ad 0xdac4758471040a 0x8400985990062)) (q (w 0xd41c78887128a 0xfc00980210b32 0x40098599006a 0x4e2d980018042) (w 0x88a00ec5dd0001 0x5540b940218656 0xc60a288388053 0x454066818f01b1))))) (q (q (q (q (w 0x3dc13885f90336 0x214c38c8847134e 0x28ac0004035808a 0x10e0738213007f) (w 0x1b61e780b50011 0xeac6fa81e9141d 0xed40aa803f01be 0x10b46f684db1222)) (q (w 0xc2037c51d0002 0x214c38c892f008a 0x171c34888491362 0xc647f800112c2) (w 0x211c4d38bc70069 0x23fc49789110112 0x171c21680310052 0x10c000806f12c2))) (q (q (w 0xfa014c47111d6 0xa44aa403181ce 0xd613083988053 0x1be45981a3115d) (w 0x1bc11389e31299 0x434d88491362 0x1a444b085c680e3 0xd403840738002)) (q (w 0xa4475810300e6 0x11940c082be80e3 0x89c4a685cd0bd6 0xe64043c0010c22) (w 0xca4081896108e6 0x27a427940898002 0x40c07f80938002 0x89c1a1894c812f)))) (q (q (q (w 0x6c42a488b31b7a 0x11cc043409f8002 0xc82043c00112c2 0x21c45988af033a) (w 0x404f89610b8e 0x1c40448097006a 0x2554014810311d6 0x84000402992ae)) (q (w 0x25ec029859c8043 0x73c2b7815f064a 0xd652385250b12 0x2029c06d0001) (w 0x179c0a3406d87fe 0x173c2e58edd00ee 0x93c00440718002 0x23ac014808c8113))) (q (q (w 0x1a3c0d18920811b 0x1bc56040979dde 0x44b08599116a 0x44b08599012e) (w 0x234443838511fe 0xa7a037c8eb0052 0xf3c2e78edd0302 0x23ac00089e90656)) (q (w 0x2584000406f80de 0x152c326807e812f 0x4fc01f83bf1ba2 0x21244c989b106f6) (w 0x3bbc490868f10a6 0x25c07088ff08e2 0x2861df803e813f 0x221c037809f12a9)))))) (q (q (q (q (q (w 0xa601488eb011a 0x42e780771db9 0xa6014895680df 0x1e42098ae90011) (w 0x57c0b2818300fa 0x17ca03cc1cf0392 0x203ec38b03ea 0x1864000408d93d2)) (q (w 0x2962308000813f 0x2053c5cf0001 0x172400040b18b96 0x2e62348000816f) (w 0x205ec4650001 0x8b400040bf8cb6 0x326009845c8187 0x2066c21d0001))) (q (q (w 0x85c00040d58462 0x3762e6800081b7 0x2071c6550001 0x2b0c00040e5856e) (w 0x3d64fd800081d7 0x207ec0130945 0x65c00040ff9626 0x41e58580008203)) (q (w 0x2086cedd0001 0x3524000410f9436 0x4565f780008227 0x2060c0c10001) (w 0x37ac000405d80ba 0x4661b98000822f 0x208dc013119d 0x2834000411f864e)))) (q (q (q (w 0x49630680008243 0x2051c0a30001 0x2a540004129959e 0x4b655a80008257) (w 0x2098c60f0001 0x18440004139957a 0x50e50080008283 0x2002c0130009)) (q (w 0xba40004013906e 0x51e47c8000828b 0x20a4c2110001 0x61c000410b8216) (w 0x5361d380008297 0x20a7c9510001 0x135c00041538a0a 0x56e0ed800082b3))) (q (q (w 0x20aec4a90001 0x2ac000415f8436 0x41608280008157 0x20b2c32b0001) (w 0xd440004167879e 0x5b6264800082d3 0x2045c08b0001 0x2364000416f8b5a)) (q (w 0x5ce20f800082e3 0x20bbce550001 0x339400040b5816a 0xe001800082f7) (w 0x2012c0250001 0x176c000406380c6 0x621c800082fb 0xa20c1c0cd0011))))) (q (q (q (q (w 0x354004418596f6 0x2e406a80dc830f 0x62629e81ca81ab 0x26c400489e302cd) (w 0x166434d80731092 0x23f4488418d910e 0x39c050418f9242 0x64617689208143)) (q (w 0x214c4c9818f0142 0x1664443818d00e6 0x65e1c584a6831b 0x7d4012419b8202) (w 0x1cc0c78cbb0546 0x634066825703da 0x1ce1b78599110e 0x43425380c3014d))) (q (q (w 0x6340728144831b 0x62049c9af0126 0x25c2e384711dde 0x2b4047813a8033) (w 0x23e05c802f00ca 0xd9404a81c303e5 0x52c0c085f304b2 0xdb404780ff00ea)) (q (w 0x39c2b7809708e6 0x284004808d0172 0xaa40d3806480eb 0x62c2668b1d005e) (w 0x584136402f894e 0x2e401781810cd6 0x4f409781450012 0x1d404b836d06a6)))) (q (q (q (w 0x37d40498019030e 0x664aa8073110e 0x940ab81810555 0x960738177077e) (w 0x1a5442989930321 0x25c2e384711dde 0x3340f6819b004a 0x644aa888704ae)) (q (w 0x6144ab836f00e6 0xafa00cc02911d6 0x47c09480bd0522 0x1a2c2cc808702da) (w 0x4941c48383024e 0xdc409280d50306 0x6600c88eb004b 0xa608c810d01b9))) (q (q (w 0xbe31f898501bd 0x26c40e7842d014e 0xa42fa868f1092 0x19605c80088053) (w 0x17d464840298052 0x221a039c0dd014e 0x11c447f892f0796 0x1d4055802880eb)) (q (w 0x2442043c019003a 0x28243d688ff050e 0x211c4d388530f3e 0x17d40b2868f016a) (w 0x7403a8029010e 0x255c4aa806d0032 0x1d6415849a8053 0x221c2fa81fd08fd))))))) (q (q (q (q (q (q (w 0x2c449780131aea 0x255409680750c7e 0x20aa009c0190052 0x2adc348863f028e) (w 0x261c4bb885f1092 0x7bc4aa8d75068e 0x4e4ab80190026 0x22014c15f0011)) (q (w 0x3bbc238407581b6 0x2431481d8810f 0x20e46a8810d0a96 0x212406980cb1362) (w 0x2e4043868f151e 0x23e096803500e6 0x214c3cf8b7f08e1 0x23c04380938d1e))) (q (q (w 0x53c043408f825a 0x2cbc2fa898710be 0x23c0f7806d0126 0x23fc00980190152) (w 0x4ac01a401392aa 0xd629285890ade 0xdc009c01312ad 0x7fc2cc40378032)) (q (w 0x22049c341011f 0x4c04940ab8272 0x26c44040138032 0x39425340938b8e) (w 0x7c400c409b814e 0x22240058922815b 0x1e7c19680608173 0x1a4442489b110a6)))) (q (q (q (w 0x3ac04485f080c3 0x4b41cb84730282 0x11c2044c0190682 0x1d205ecdcb03fa) (w 0x3ac203ac14101d6 0x2c9423688870a2e 0x2cbc03a87950262 0x25dc424808103de)) (q (w 0x23aa03ac1ef165e 0x20649080038006 0x64044807511fd 0xb2a03ac9550d5a) (w 0xf5c363800909ee 0x54c4904089950a 0x23ac01984f10197 0x29c54281670112))) (q (q (w 0x33c75f4089950a 0x5a065ca5d0196 0x22bc47b88f51a0e 0x214c3cf87190196) (w 0x5a447580331b7a 0x3bca00bca85028e 0x21e443a8881065e 0x5a4287801710f6)) (q (w 0x26bc0f78a85028e 0x87c00a40178112 0x171c0438695108e 0x154c443853506be) (w 0x26bc5428147002e 0x22ea00ac9550112 0x5e23888eb065e 0x23fc019c0870b8e))))) (q (q (q (q (w 0xca044c887025a 0x36dc3484033820e 0x237402388f7000e 0x171c04481ef0066) (w 0x1e00a8107110e 0x1c5cc803b0731 0x1e4aa803700d2 0x255a00ac063028d)) (q (w 0x30dc1ed403380ea 0xde21781af03fe 0x23ac023c3cd0299 0x2f401d8399186a) (w 0x1d400a88ff010e 0x11a00ac0370a1e 0x310c0004037986a 0x25540038033002a))) (q (q (w 0x147424d8062800f 0x222a00ac1470c7e 0x51c31f80150baa 0x22c12b807c802b) (w 0x59c23980290012 0x560b28015000e 0x6400a81bf12ad 0x2d44884015910e)) (q (w 0x1e406289bb0012 0x29a014c1670ade 0x1f840f78629021a 0x36546a8834d0a96) (w 0x11c401485bd019e 0x21244d888530f3e 0x7404385c70d22 0x54003892102ca)))) (q (q (q (w 0x65a00ac0190016 0xa6080825702be 0x39a200ac01512ad 0x37641a6830d01a2) (w 0x11c402d81fd0612 0x26c44b18087125e 0x214c424879f0efe 0xd540a385c70d22)) (q (w 0x18fc17a40338d36 0x1c00a89570066 0x564aa88870032 0x29a019c1670011) (w 0x5cc0a2404783de 0x3d4031c8eb00b7 0x1b1a034c007002a 0x3bc03acebf0432))) (q (q (w 0x2fc25340798a6a 0x248407a807880fb 0x5444380690016 0x3d402d401592aa) (w 0x59c014800880b7 0x1a6003802982ca 0x18203cc0c3094d 0x644ab80898a3a)) (q (w 0x179469c408b80d2 0x2dc156829b0386 0x4d405780f9021a 0x169205ac007002a) (w 0x130c0158ba10392 0xb4425383950256 0xa34112402b825a 0x214c06f89110f3e)))))) (q (q (q (q (q (w 0x21c497869316be 0x2d401585c708e2 0x4d405780f90016 0x22c1a08007002a) (w 0x2c49080690032 0x19aa015c8870032 0x29c2034c18104ba 0x22e42988490f3e)) (q (w 0x1a015c02b12a9 0x18e01580f500c6 0x1afc043853d05f9 0x1d628e814700ea) (w 0x30d400381350265 0x1d405f80150056 0x4d461a81d50aca 0x1c00a802b110e))) (q (q (w 0x3e403e8c0080eb 0x2c4908c35026a 0x1f403a895480fb 0x221c031800b1242) (w 0x1e00380150056 0x4a40ad815f17e9 0x5609284b88017 0x54488843f01bd)) (q (w 0x18fc040800311fe 0x1c012800b12ae 0x56c01680aa8017 0x51c09482450252) (w 0x23fa00ac007024a 0xb6238802b96fe 0x1acc43280638f3e 0x94475863f0d36)))) (q (q (q (w 0x1c005801512ae 0x56592810e8017 0x376c34c8b83071a 0x9404081250016) (w 0x940408377000e 0x2e0c00a400b800e 0xe341bb86ef0d32 0x560058007024a)) (q (w 0x2046f481430d31 0x49400580150b32 0xdd4003c0070d16 0x412009c0130017) (w 0x2b42224015814a 0x152401340138026 0xcc31f86b90a7a 0x1c0aa843f0646))) (q (q (w 0x2444317839e804b 0x354c01287fb198a 0x26c4429879f0f5a 0x21c34788471092) (w 0xe4a012c471003a 0x9e0578155087e 0x1e7c4cb81ef00e1 0x74043868f10a6)) (q (w 0x291c01381651222 0x7fc0038021004a 0x255c00c83410026 0x1a40ae401d92aa) (w 0x4b42c681ef0242 0x29429481470262 0x18c4294021800e 0x84012c0870d1e))))) (q (q (q (q (w 0x7400981550032 0x1ae44de893e8043 0x4b42c6863f03de 0x1c0528529028e) (w 0x740108019004a 0x864aa80ad12ae 0x129c04a855109e9 0x3e40ea83570386)) (q (w 0x14940578a4702aa 0x25541a081ff000e 0x9600c80210026 0x167c15e81c306c1) (w 0x291c057852502fe 0x261c42f8733000e 0x4b431f81ef127e 0x160c4974027828e))) (q (q (w 0x255c3fd802708e2 0x9400c801d12aa 0x2552009c0130042 0x64009801d83e2) (w 0x11c412389108027 0x2e00580128043 0x4e0be807902cd 0x2e00c800b0039)) (q (w 0x14a00cc42f11d5 0x141c488401d950a 0x1e7c49f8cc511fe 0x1fec347884710a6) (w 0x2a140a38087003a 0x2c4aa801903ae 0x255421781fe8033 0x66014800b0032)))) (q (q (q (w 0x37c00584bb1aed 0x2c216839d0776 0x8601088ea803b 0x7400c80070702) (w 0x661e8000803b 0x7fc00ec00b003a 0x3afc66c8920804b 0x21c2bf80f50d7e)) (q (w 0x25c1c2803903f2 0x640058007004a 0x3c5c4b24027803a 0x5dc49083c108e2) (w 0x21c01280e10012 0x154c2928107022a 0x640058007004e 0x38c03b4019803a))) (q (q (w 0x23405f806e803b 0x1c1c2801d094e 0x2c012809708e6 0x1c1ba80198032) (w 0x16c005401d83fe 0x2e4aa8019003a 0xe3c00cc3890101 0x1742003c0070016)) (q (w 0x2e00f88eb00c2 0x762388ae51221 0x101a009c0130011 0x393c729856d05e6) (w 0x90400d80f70022 0x237443c88ad001a 0x21d2008c007134e 0x44030887b16fe))))))))) (q (q (q (q (q (q (q (w 0x214c38c879f108e 0x237a005c00b0d22 0x1c46e88ad001a 0x10b400580148023) (w 0x2e4aa850f02e2 0x23bc481833b1181 0x5c4005895b1116 0x1404565400b800e)) (q (w 0xa62012c007044a 0x102c01240278112 0x23ac013c0270053 0x1a44429879f0026) (w 0x1e7c01340338a1e 0x5bc287869110a6 0x9e4aa803311d6 0x5457280291229))) (q (q (w 0x17fc34988530f3e 0x222c47788c10a3a 0x5c4005802712b6 0x26a005c043000e) (w 0x2942c4808300da 0x4da00ac1c1039e 0xf4152812300b2 0x16240958203094e)) (q (w 0x8601081c10a52 0x84112802b0021 0x9846c588530f3e 0x541ba800708e2) (w 0x2c1c089550016 0x5bc14a84f88017 0x4605282d10ade 0x15bc09580c51039)))) (q (q (q (w 0x23ac0fe888705a2 0x2c23885ff0022 0x4aa008c955000e 0x56168856f01ce) (w 0x4aa008c00b0022 0x4429785890ade 0x154004400b8016 0x149c06081130216)) (q (w 0x46003800b010a 0x86376852d0d31 0x2e005838f0021 0x15940f584490559) (w 0x24445ac8d2901da 0x123430f874b1012 0x1c09a80cf0a92 0x14440bc8a191202))) (q (q (w 0xb1c44488eb033e 0x464ab800b0076 0xbcc06c4027822e 0x17fc1148e531c9e) (w 0x23fc238801b01ee 0x12c2b68007033e 0x269c38c880f1a52 0x136c423885310a2)) (q (w 0x143c2a4842d0d22 0xa61b5800b033e 0x7c00d815504d5 0x21f41da887510f6) (w 0x26c4533836b000e 0x21d42ff8bc11092 0x1c00585490052 0x255c013801112aa))))) (q (q (q (q (w 0x7bc6d388ea8023 0x18fc3cf89b1014e 0x2f0415788531092 0x2942ff85490a1e) (w 0xe040058471000e 0x28a008c9550022 0x4ac00480c51d2e 0x7e29480a50afa)) (q (w 0x302008c01112ad 0x1c0428027871a 0x46008838f0022 0x2944aa808d00e5) (w 0xd340b280468053 0x1a4c429879f051a 0x25544438517019e 0x98402e85f511d6))) (q (q (w 0xb44052800b08e2 0x2e00380850022 0x58c12f40298052 0x18dc0f6829b03a6) (w 0x1692015c0070c72 0xac2dd84971d92 0xfe404680e9014e 0x45c16880a50256)) (q (w 0x2e1c35b402b815e 0x234053863f0586 0x145c34988491362 0x2944aa8887094e) (w 0x21408b805d0bea 0xac29e8551000e 0xb44042800b0052 0x7a005c0070022)))) (q (q (q (w 0x21243cf89b11d42 0x11c42ff868f10a6 0x2c4aa800711d6 0x3ec17d8284803f) (w 0x1e540a8831505ce 0x6c19788cd0482 0xdd40fe88ff005a 0x23ac23881050bfe)) (q (w 0x7c4aa80a5000e 0x255c00583810016 0x2c04f80208017 0x2a44aa400b8022) (w 0x2b94011401191fe 0x7e238842d051a 0x7c19e818902a5 0x17fc6de88530f3e))) (q (q (w 0x11c444388eb12aa 0xa3200fc00b000e 0x221c47585ff078e 0x2cc0eb800708e2) (w 0x7e4aa800b003e 0x8600f836b0021 0x7c01080370015 0x6000800a803f)) (q (w 0x143c00b401f803e 0x1c47f84710bfe 0xdd4005801103ae 0x7c1c08955003e) (w 0xe3c01340018002 0x60038001010a 0x3244005c15f0161 0x3204000892e8023)))))) (q (q (q (q (q (w 0x2da00bc955000e 0x1894017800b00ca 0x1a3442489b112ae 0x73c23882610bfe) (w 0x1c0008093085a 0x23ac4f789568017 0x224443400b8016 0x2e00588eb12ae)) (q (w 0x1ce4203846f1685 0x64c42882f302ea 0x340d9801b0a32 0x11c4497808715be) (w 0x1c000842d11fe 0xdd4006c01711d6 0x35a005c9550016 0x24bc33681e10d0e))) (q (q (w 0x3414d88eb08e2 0x5c61a81d70002 0x2e4aa80070016 0x242006c1350049) (w 0x4a00bc0070002 0x9842ff86250022 0x46003800108e2 0x153460e846f125d)) (q (w 0x193435a830900ce 0x7f4045834d0c8a 0x1a6c00588eb0022 0x214c3cf88470fe2) (w 0x17fc34788491362 0x1c000882b08e2 0x4e00580568023 0x4c47589c50519)))) (q (q (q (w 0x221c2e385ff00d6 0x4e00380010016 0x46a008c4710022 0x26c46a8892f08de) (w 0x1a3c42388491042 0x1a6c2ff8001006a 0xdd4016401f800e 0x23ac34788530f3e)) (q (w 0x2c00385ff003e 0x160a008c01108e2 0x255c02789110662 0x449788eb00d6) (w 0x4600584710022 0x7e343831704f9 0x862388261072d 0x7bc0e881190ba5))) (q (q (w 0xc2c16f8dd90386 0x1c09a80af035a 0x8c006801c8047 0x1e7c49788870c4a) (w 0x17fc34988530efe 0x2c415847104c2 0x23ac00880210002 0x303c511400d800e)) (q (w 0x35445b689830a96 0x258c1a683490d0a 0x26c4429879f019e 0x1c2ff86931092) (w 0x220400f8298803b 0x1e7c130828d139e 0x20ac2ff869310a6 0x74443401f800e))))) (q (q (q (q (w 0x23ac006801f125e 0x20ac05784710042 0x36000800b0022 0x36006801308e1) (w 0xd741f182a703a1 0x31b44d3882106b2 0x2bf42378513108e 0x19b449780070bfa)) (q (w 0x23fc00382410036 0x4400080af08e2 0x255400683750016 0x41bb80908017) (w 0x2c1c780070016 0x2e00b83810003 0x3dc19b8bcf1655 0x41b5800a801b))) (q (q (w 0x2e2ff8f768003 0x4600384ad1169 0x311c2588d891211 0x1fc40508011190a) (w 0x214439c88531326 0x19346bf8b77108e 0x1a5442489b1156e 0x166444385c7158a)) (q (w 0x23a009c001000e 0x7619480178002 0x248200fc2210061 0x5400940218002) (w 0x255c238861b0356 0xec2cc8021003e 0x1c00b8887003a 0x14cc27740138002)))) (q (q (q (w 0xc2c31f83eb1222 0x17fc53486d5134a 0x16644ab84710d36 0x5c0038001085e) (w 0x4c4438021033a 0x7630d8470802f 0x5c010819d000e 0x42cc88870026)) (q (w 0x2940ac818c8027 0x40ff4017935e 0xc05c88ea8047 0x40ff80010042) (w 0x963508a388007 0x74013c3290005 0xa600380210356 0x3214460836d00a1))) (q (q (w 0x264c0018021086a 0x1c2fe8ae310a6 0x1a841e284088057 0x221a016c0070d06) (w 0x6c44ab40298052 0xc21780290042 0x31c1598708805f 0x2c00340318636)) (q (w 0x8428e802f08e2 0x22c2005c8870052 0x1c5628011004a 0x193465c85028023) (w 0x2cfc61c84d51472 0x211c3f889090d42 0x186c42489b11afe 0x1a44429899318f6))))))) (q (q (q (q (q (q (w 0x184c26f4025800e 0xcfc59f8a390176 0x2674204802d1482 0x9046338e2b0e1e) (w 0x376448d84d918be 0x31ec0ca8025008a 0xc4c30d8bd915ea 0x35fc01d8ac50022)) (q (w 0x264c3bf89b10e72 0x21443d687f11042 0x1a4442388531092 0x28400980151056) (w 0x8400180270016 0xa840064011800e 0x322006c9151206 0x2bd413f84870956))) (q (q (w 0x319c3bf87390f8e 0x2b8c231885310a2 0xc4c23785fd0056 0x230400380450042) (w 0x2454237800d06da 0x7c41580111266 0x39c01380150142 0x1c010800b0006)) (q (w 0x5622789088023 0x23cc23784950235 0x9600385fd1aa2 0x26142a58c0f01f9) (w 0x54012802794ce 0x20843f8836d023a 0x26c46a8819d108e 0x264c58683e31092)))) (q (q (q (w 0x5c415869110a6 0x1c01080110006 0x960888002802b 0x2674599823b0bbd) (w 0x3c413187090a96 0x8a418c872d14ce 0x208400988b51212 0x26c46a88719108e)) (q (w 0x264c58682e51092 0x674382869110a6 0xa60038ac50042 0x1c6a880271161) (w 0xc640188098804f 0xa40138229008a 0xb9400a8ac5004a 0x1dfc4d88b0d07c6))) (q (q (w 0x212441089930e32 0x1a44382884710a6 0x20ac0108011033a 0x560038003002e) (w 0xdb448181090019 0x20ac0108011033a 0x5c00a893308de 0x360038003085e)) (q (w 0x4e009812f0049 0x30ec13f8041090d 0x214418c89930e72 0x2b8c537846310a6) (w 0x1c022846f0bfa 0x23041fe8013122a 0x10bc00a8933001a 0x67400180171056))))) (q (q (q (q (w 0x1c010800b0022 0x44010819d003a 0x2e4aa8887000e 0x52404f817b1be9) (w 0xdc4048400d8006 0x1c001800b001a 0x1fa005c1030007 0x2552006c64d0a8a)) (q (w 0x11bc02440118046 0x8fc1798c490bc6 0x2c0038a1f09b2 0x211c41088c50e3e) (w 0x35fc6a1800d17b2 0x264c64281991aa6 0x21244d883290626 0x17fc34788530efe))) (q (q (w 0x3cc479400b800e 0x350c34e836f09de 0x20e452786b5190a 0x2c2a481a50c5e) (w 0x21244d389931362 0x84347884710a6 0x4407084710bfe 0xa005c003000e)) (q (w 0x2c4aa400d86de 0x400c80028017 0xc294812a8027 0x460098010802b) (w 0x1ec46040178652 0x7600f80108033 0x44070808d05b5 0x2c00e8925002e)))) (q (q (q (w 0x400380030026 0x4c005801d12b6 0x7602f8902802f 0x44070836f09de) (w 0x1c009800b12b6 0x6942ff86170006 0x2c4ad8017124a 0x6400080070026)) (q (w 0x2e00880130016 0x5c01082d508e1 0x1c008800b085e 0x6451b80108033) (w 0xf0401f401f8006 0x3448089ab1222 0x6449181a5003e 0x38400b800b085e))) (q (q (w 0x400380130022 0x354400240018006 0x17fc2068dab1072 0xca442489b11412) (w 0x8c2388d8b108e 0x13bc78b801d000e 0x11c401180e106de 0x1600180070042)) (q (w 0x234479863f0609 0xfc46d5810d06de 0x10cc00781150012 0x40118525009a) (w 0x311c18985ff04c2 0x1c6c588531326 0x8400289570006 0x4c09f400588e2)))))) (q (q (q (w 0xdbc23880210bfe 0x1c01180e109de 0xa12004c9570006 0x9041bd8277013a) (w 0x10cc0b5877f0036 0x17fc34788531326 0x35fc0e380070626 0x1a3c424861b1362)) (q (w 0xc23885ff0046 0x140048957000e 0x189405840058042 0x154c07a808d002a) (w 0x4c2388261000a 0x1c000802301c2 0x4c4aa40018006 0x2))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h56 h58 h59 h64 h73 h92 h105 h107 h109 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u43 := (R (R (R Z4143 u56 56) u107 107) u120 120)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472014 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,Z877,Z1571,Z2657⟩,⟨⟨Z292,Z3948,Z292,Z292⟩,(R u92 Z1005 92),Z1839,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z4047,(R (R (R Z545 u67 67) u73 73) u107 107),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,(R u71 Z1171 71),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3320⟩,⟨(R u71 Z740 71),(R u92 Z1432 92),Z2439,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,Z902,Z1592,(R Z2695 u120 120)⟩,⟨⟨(R u7 Z341 7),Z3975,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1058,(R u37 Z1885 37),(R u57 Z3112 57)⟩,⟨⟨(R u92 Z592 92),(R (R Z4075 u56 56) u120 120),(R u92 Z592 92),(R u92 Z592 92)⟩,Z1210,(R u106 Z2260 106),Z3372⟩,⟨Z772,Z1467,Z2485,Z3572⟩⟩,⟨⟨⟨Z159,Z3833,Z159,Z159⟩,Z926,(R u92 Z1638 92),Z2758⟩,⟨⟨(R u1 Z401 1),Z3997,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1102 u30 30),(R u101 Z1933 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z661,Z4152,Z661,Z661⟩,Z1288,Z2333,Z3420⟩,⟨Z796,Z1533,(R Z2566 u58 58),Z3619⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3877,(R Z190 u67 67),(R Z190 u67 67)⟩,Z970,(R u106 Z1752 106),Z2799⟩,⟨⟨(R u106 Z482 106),Z4019,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u7 Z1132 7),Z2048,Z3291⟩,⟨Z702,(R (R Z1365 u28 28) u59 59),(R u106 Z2374 106),Z3454⟩,⟨(R u1 Z821 1),Z1552,(R Z2618 u59 59),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z3759,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,Z881,Z1579,Z2667⟩,⟨⟨(R u7 Z304 7),Z3957,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1023,Z1844,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z553,Z4053,Z553,Z553⟩,Z1177,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3325⟩,⟨(R u71 Z748 71),(R u92 Z1436 92),(R Z2458 u64 64),Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,Z1598,Z2700⟩,⟨⟨Z360,Z3979,Z360,Z360⟩,(R Z1072 u69 69),Z1905,(R u57 Z3123 57)⟩,⟨⟨Z605,Z4107,Z605,Z605⟩,Z1222,(R u106 Z2264 106),Z3382⟩,⟨Z776,Z1487,(R u57 Z2493 57),Z3578⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3859,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z943 u3 3),(R u92 Z1645 92),Z2771⟩,⟨⟨Z443,Z4001,Z443,Z443⟩,Z1107,(R u101 Z1938 101),Z3211⟩,⟨⟨Z674,Z4156,Z674,Z674⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2345,Z3432⟩,⟨Z800,Z1537,(R (R Z2588 u113 113) u122 122),Z3641⟩⟩,⟨⟨⟨Z261,Z3881,Z261,Z261⟩,Z976,(R u106 Z1758 106),(R Z2803 u120 120)⟩,⟨⟨(R u106 Z486 106),Z4029,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u7 Z1141 7),(R (R Z2060 u103 103) u120 120),Z3297⟩,⟨(R u7 Z710 7),(R (R Z1393 u89 89) u123 123),Z2385,Z3471⟩,⟨(R u65 Z843 65),Z1556,Z2639,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,Z887,Z1583,Z2677⟩,⟨⟨(R u71 Z321 71),Z3961,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1041,Z1857,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z569 u28 28),(R (R Z4061 u56 56) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1187,(R u43 Z2230 43),Z3331⟩,⟨Z761,(R u92 Z1440 92),Z2465,Z3547⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,Z910,(R (R Z1627 u28 28) u30 30),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z367 71),Z3983,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1080,(R u37 Z1909 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z620 u5 5),Z4111,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u57 Z1242 57),Z2268,Z3388⟩,⟨Z780,(R (R Z1498 u89 89) u125 125),(R Z2511 u33 33),Z3596⟩⟩,⟨⟨⟨Z181,Z3863,Z181,Z181⟩,Z950,Z1656,(R Z2776 u56 56)⟩,⟨⟨Z454,Z4011,Z454,Z454⟩,Z1117,Z2011,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z679,Z4160,Z679,Z679⟩,(R u92 Z1328 92),(R u106 Z2366 106),Z3437⟩,⟨Z805,Z1541,(R Z2593 u122 122),Z3652⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3886,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z991 u28 28),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2821⟩,⟨⟨(R u43 Z497 43),Z4033,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u7 Z1148 7),(R u106 (R u105 Z2148 105) 106),Z3306⟩,⟨(R u7 Z719 7),(R u92 Z1424 92),(R u43 Z2394 43),Z3501⟩,⟨Z865,Z1560,(R (R Z2644 u113 113) u123 123),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,Z895,Z1588,Z2687⟩,⟨⟨(R u7 Z335 7),Z3965,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1050,Z1867,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u92 Z575 92),Z4067,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1199,Z2240,Z3339⟩,⟨Z768,(R u92 Z1445 92),Z2476,Z3566⟩⟩,⟨⟨⟨Z155,Z3823,Z155,Z155⟩,Z919,(R (R Z1631 u28 28) u64 64),(R u101 Z2736 101)⟩,⟨⟨Z386,Z3993,Z386,Z386⟩,(R Z1097 u30 30),(R u37 Z1913 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4148,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R u57 Z1250 57),(R u37 Z2285 37),Z3401⟩,⟨Z788,Z1529,Z2560,Z3615⟩⟩,⟨⟨⟨Z185,Z3873,Z185,Z185⟩,Z961,Z1731,Z2788⟩,⟨⟨Z477,Z4015,Z477,Z477⟩,Z1125,Z2029,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z686,(R (R Z4164 u56 56) u120 120),Z686,Z686⟩,Z1355,Z2370,Z3446⟩,⟨Z811,Z1545,Z2606,Z3658⟩⟩,⟨⟨⟨Z287,Z3942,Z287,Z287⟩,(R Z996 u28 28),Z1818,Z2843⟩,⟨⟨(R u43 Z509 43),Z4043,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u71 Z1163 71),(R (R u106 Z2169 106) u122 122),(R Z3316 u120 120)⟩,⟨(R u7 Z725 7),(R u92 Z1428 92),(R (R (R Z2430 u103 103) u107 107) u109 109),Z3509⟩,⟨Z871,Z1565,Z2650,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,Z878,Z1572,Z2661⟩,⟨⟨Z293,Z3953,Z293,Z293⟩,(R u92 Z1011 92),Z1840,(R u57 Z2923 57)⟩,⟨⟨Z546,Z4048,Z546,Z546⟩,(R u71 Z1172 71),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3321⟩,⟨(R u71 Z742 71),(R u92 Z1433 92),Z2444,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,Z903,Z1594,(R Z2696 u120 120)⟩,⟨⟨(R u7 Z342 7),(R (R Z3976 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1060,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3116 57)⟩,⟨⟨Z594,Z4076,Z594,Z594⟩,Z1213,(R u106 Z2261 106),Z3373⟩,⟨Z773,(R Z1469 u30 30),Z2486,Z3574⟩⟩,⟨⟨⟨Z160,Z3835,Z160,Z160⟩,Z932,(R u92 Z1639 92),Z2760⟩,⟨⟨(R Z410 u41 41),Z3998,(R Z410 u41 41),(R Z410 u41 41)⟩,Z1104,(R u101 Z1934 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z663,Z4153,Z663,Z663⟩,Z1296,Z2339,Z3424⟩,⟨Z797,Z1534,(R Z2567 u58 58),Z3620⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3878,(R Z191 u67 67),(R Z191 u67 67)⟩,Z971,(R u106 Z1753 106),(R Z2800 u120 120)⟩,⟨⟨Z483,Z4022,Z483,Z483⟩,(R u7 Z1135 7),Z2052,Z3293⟩,⟨Z703,(R (R Z1366 u28 28) u59 59),Z2375,Z3456⟩,⟨(R u1 Z823 1),Z1553,(R Z2619 u59 59),Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3760,Z35,Z35⟩,Z882,Z1580,(R Z2668 u56 56)⟩,⟨⟨(R u7 Z305 7),Z3958,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1025,Z1847,Z3052⟩,⟨⟨Z559,Z4058,Z559,Z559⟩,Z1182,Z2223,Z3326⟩,⟨(R u71 Z749 71),(R u92 Z1437 92),(R Z2459 u64 64),Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,Z907,Z1604,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z362 71),Z3980,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1073 u69 69),(R u37 Z1906 37),(R u57 Z3124 57)⟩,⟨⟨Z606,Z4108,Z606,Z606⟩,Z1225,(R u106 Z2265 106),Z3384⟩,⟨Z777,(R (R Z1495 u89 89) u125 125),(R u57 Z2497 57),Z3579⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3860,(R Z164 u3 3),(R Z164 u3 3)⟩,Z944,(R u92 Z1649 92),Z2772⟩,⟨⟨Z446,Z4002,Z446,Z446⟩,Z1109,(R u101 Z1939 101),Z3226⟩,⟨⟨(R Z675 u30 30),Z4157,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1312 u28 28) u58 58),Z2349,Z3433⟩,⟨Z802,Z1538,(R (R Z2589 u113 113) u122 122),Z3644⟩⟩,⟨⟨⟨Z264,Z3882,Z264,Z264⟩,Z977,(R Z1761 u97 97),(R Z2805 u120 120)⟩,⟨⟨(R Z487 u73 73),(R (R Z4030 u56 56) u120 120),(R Z487 u73 73),(R Z487 u73 73)⟩,(R u7 Z1143 7),(R (R Z2061 u103 103) u120 120),Z3300⟩,⟨(R u7 Z713 7),(R u92 Z1421 92),(R u43 Z2388 43),Z3477⟩,⟨(R u65 Z849 65),Z1557,(R (R Z2641 u113 113) u123 123),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,Z1584,Z2681⟩,⟨⟨(R u71 Z330 71),Z3962,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1046 u5 5),Z1864,(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨(R Z570 u28 28),Z4062,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1193,(R u43 Z2231 43),Z3333⟩,⟨Z762,(R u92 Z1441 92),Z2467,Z3550⟩⟩,⟨⟨⟨Z152,Z3817,Z152,Z152⟩,Z913,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z368 71),Z3984,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1083,(R u37 Z1910 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4112,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1244 57),Z2269,Z3390⟩,⟨Z782,(R (R Z1499 u89 89) u125 125),Z2541,Z3610⟩⟩,⟨⟨⟨Z182,Z3864,Z182,Z182⟩,Z952,Z1712,(R Z2777 u56 56)⟩,⟨⟨Z457,Z4012,Z457,Z457⟩,Z1121,Z2022,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z680,Z4161,Z680,Z680⟩,(R (R Z1339 u89 89) u122 122),(R u106 Z2367 106),Z3439⟩,⟨Z807,Z1542,Z2594,Z3653⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3939,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z992 u28 28),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2824⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,(R u7 Z1149 7),(R u106 (R u105 Z2150 105) 106),Z3309⟩,⟨(R u7 Z720 7),(R u92 Z1425 92),(R u43 Z2401 43),Z3503⟩,⟨Z866,Z1562,(R (R Z2646 u113 113) u123 123),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,Z1589,Z2688⟩,⟨⟨(R u7 Z336 7),Z3968,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1051,Z1868,(R u57 Z3106 57)⟩,⟨⟨(R u92 Z584 92),Z4072,(R u92 Z584 92),(R u92 Z584 92)⟩,(R Z1205 u56 56),Z2241,Z3341⟩,⟨Z769,(R u92 Z1446 92),Z2482,Z3568⟩⟩,⟨⟨⟨Z156,Z3824,Z156,Z156⟩,Z921,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2742 101)⟩,⟨⟨(R u1 Z389 1),Z3994,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1098 u30 30),(R u37 Z1915 37),Z3198⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R Z4149 u56 56) u120 120),(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,(R u57 Z1251 57),(R u37 Z2291 37),Z3408⟩,⟨Z791,Z1530,(R Z2562 u58 58),Z3616⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,(R Z964 u67 67),(R (R Z1734 u33 33) u42 42),Z2796⟩,⟨⟨Z478,Z4016,Z478,Z478⟩,Z1126,(R (R Z2032 u39 39) u56 56),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z699,Z4165,Z699,Z699⟩,Z1358,Z2371,Z3449⟩,⟨(R u1 Z814 1),Z1546,Z2613,Z3660⟩⟩,⟨⟨⟨Z288,Z3943,Z288,Z288⟩,(R u92 Z998 92),Z1825,Z2847⟩,⟨⟨(R u43 Z512 43),Z4044,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u71 Z1165 71),(R u43 Z2177 43),Z3317⟩,⟨(R u71 Z733 71),(R u92 Z1429 92),(R (R (R Z2434 u103 103) u107 107) u109 109),Z3510⟩,⟨Z873,Z1566,Z2651,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3757,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z879,Z1574,Z2662⟩,⟨⟨(R Z295 u69 69),Z3954,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u92 Z1014 92),Z1842,(R u57 Z2925 57)⟩,⟨⟨Z547,Z4049,Z547,Z547⟩,(R u71 Z1174 71),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3322⟩,⟨(R u71 Z745 71),(R u92 Z1434 92),Z2448,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,Z904,Z1595,(R Z2698 u120 120)⟩,⟨⟨(R u7 Z343 7),Z3977,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1064,(R u101 Z1892 101),(R u57 Z3117 57)⟩,⟨⟨Z599,Z4077,Z599,Z599⟩,Z1219,(R u106 Z2262 106),Z3375⟩,⟨Z774,(R Z1470 u30 30),Z2487,Z3575⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,(R Z938 u3 3),Z1642,Z2762⟩,⟨⟨Z440,Z3999,Z440,Z440⟩,Z1105,(R u101 Z1936 101),(R Z3208 u125 125)⟩,⟨⟨Z665,(R (R Z4154 u56 56) u120 120),Z665,Z665⟩,(R (R Z1309 u28 28) u30 30),Z2343,Z3425⟩,⟨Z798,Z1535,Z2579,Z3632⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3879,(R Z192 u67 67),(R Z192 u67 67)⟩,Z973,(R u106 Z1755 106),(R Z2801 u120 120)⟩,⟨⟨(R u106 Z484 106),Z4027,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u7 Z1137 7),Z2055,Z3294⟩,⟨Z704,(R u92 Z1372 92),Z2382,Z3458⟩,⟨Z833,Z1554,Z2627,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,Z883,Z1581,Z2675⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3959,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1028,Z1850,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z564,Z4059,Z564,Z564⟩,Z1183,(R u43 Z2228 43),Z3327⟩,⟨Z758,(R u92 Z1438 92),(R Z2460 u64 64),Z3534⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,Z1606,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z365 71),Z3981,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R u37 Z1907 37),Z3158⟩,⟨⟨Z609,Z4109,Z609,Z609⟩,(R Z1233 u120 120),Z2266,Z3385⟩,⟨Z778,(R (R Z1496 u89 89) u125 125),(R u57 Z2499 57),Z3589⟩⟩,⟨⟨⟨Z178,Z3861,Z178,Z178⟩,Z945,(R u92 Z1650 92),Z2773⟩,⟨⟨Z451,Z4005,Z451,Z451⟩,Z1112,(R u101 Z1941 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z676 u30 30),(R (R Z4158 u56 56) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2351 u42 42),Z3434⟩,⟨Z803,Z1539,(R (R Z2591 u113 113) u122 122),Z3645⟩⟩,⟨⟨⟨Z267,Z3883,Z267,Z267⟩,Z980,Z1765,Z2806⟩,⟨⟨Z493,Z4031,Z493,Z493⟩,(R u7 Z1145 7),(R u106 (R u105 Z2144 105) 106),Z3302⟩,⟨(R u7 Z714 7),(R u92 Z1422 92),(R u43 Z2389 43),Z3488⟩,⟨(R (R Z859 u89 89) u113 113),Z1558,(R (R Z2642 u113 113) u123 123),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,Z892,Z1585,Z2682⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3963,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1047 u5 5),Z1865,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z571 u28 28),Z4063,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1194,(R u43 Z2232 43),Z3335⟩,⟨Z764,(R u92 Z1442 92),Z2468,Z3563⟩⟩,⟨⟨⟨Z153,Z3820,Z153,Z153⟩,Z914,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z369 71),Z3987,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1088,(R u37 Z1911 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4113,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1245 57),(R Z2274 u107 107),Z3395⟩,⟨Z785,Z1527,Z2548,Z3613⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,Z954,Z1724,Z2784⟩,⟨⟨(R Z462 u42 42),(R (R Z4013 u56 56) u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,Z1123,Z2024,Z3246⟩,⟨⟨Z682,(R (R Z4162 u56 56) u120 120),Z682,Z682⟩,Z1341,(R u106 Z2368 106),Z3443⟩,⟨Z809,Z1543,Z2600,Z3654⟩⟩,⟨⟨⟨Z284,Z3940,Z284,Z284⟩,(R Z994 u28 28),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨(R u43 Z500 43),Z4035,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u71 Z1158 71),(R u106 (R u105 Z2152 105) 106),(R Z3314 u120 120)⟩,⟨(R u7 Z722 7),(R u92 Z1426 92),(R Z2406 u39 39),Z3505⟩,⟨Z868,Z1563,Z2647,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,Z1590,Z2689⟩,⟨⟨(R u7 Z339 7),Z3973,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1054,Z1870,(R u57 Z3110 57)⟩,⟨⟨(R u92 Z586 92),Z4073,(R u92 Z586 92),(R u92 Z586 92)⟩,(R Z1206 u56 56),Z2242,Z3351⟩,⟨Z770,Z1447,Z2483,Z3569⟩⟩,⟨⟨⟨Z157,Z3825,Z157,Z157⟩,Z922,(R u92 Z1633 92),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z392 1),(R (R Z3995 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1100 u30 30),Z1931,Z3199⟩,⟨⟨Z652,Z4150,Z652,Z652⟩,(R u57 Z1253 57),Z2329,Z3412⟩,⟨Z794,Z1531,(R Z2563 u58 58),Z3617⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3875,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z966 u67 67),(R (R Z1737 u33 33) u42 42),Z2797⟩,⟨⟨(R u106 Z479 106),Z4017,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1127,(R (R Z2034 u39 39) u56 56),(R Z3262 u123 123)⟩,⟨⟨Z700,Z4167,Z700,Z700⟩,(R (R Z1363 u28 28) u59 59),(R u106 Z2372 106),Z3451⟩,⟨(R u1 Z817 1),Z1549,(R Z2615 u59 59),Z3661⟩⟩,⟨⟨⟨Z290,Z3944,Z290,Z290⟩,(R u92 Z1001 92),Z1827,Z2850⟩,⟨⟨(R Z514 u3 3),Z4045,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1167 71),(R u43 Z2179 43),Z3318⟩,⟨(R u71 Z736 71),(R u92 Z1430 92),Z2435,Z3512⟩,⟨Z875,Z1568,Z2655,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,Z880,Z1577,Z2663⟩,⟨⟨(R Z296 u69 69),(R (R Z3956 u56 56) u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1019,Z1843,(R u57 Z2927 57)⟩,⟨⟨Z550,Z4050,Z550,Z550⟩,(R u71 Z1175 71),(R (R u43 Z2195 43) u59 59),Z3324⟩,⟨(R u71 Z746 71),(R u92 Z1435 92),(R Z2456 u64 64),Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3791,(R u65 Z67 65),(R u65 Z67 65)⟩,Z905,Z1597,(R Z2699 u120 120)⟩,⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1067,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),(R u57 Z3118 57)⟩,⟨⟨Z602,Z4078,Z602,Z602⟩,Z1220,(R u106 Z2263 106),Z3380⟩,⟨Z775,(R Z1472 u30 30),(R u57 Z2490 57),Z3577⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3858,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z940 u3 3),(R u92 Z1644 92),Z2770⟩,⟨⟨Z441,Z4000,Z441,Z441⟩,Z1106,(R u101 Z1937 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z673 u30 30),Z4155,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2344,Z3427⟩,⟨Z799,Z1536,Z2580,Z3635⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,Z974,(R u106 Z1756 106),(R Z2802 u120 120)⟩,⟨⟨(R u106 Z485 106),Z4028,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u7 Z1139 7),(R (R Z2058 u103 103) u120 120),Z3296⟩,⟨(R u7 Z707 7),(R u92 Z1373 92),(R u43 Z2383 43),Z3469⟩,⟨(R u65 Z840 65),Z1555,Z2630,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,Z884,Z1582,Z2676⟩,⟨⟨(R u71 Z320 71),Z3960,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1032,Z1856,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z567 u28 28),Z4060,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1184,(R u43 Z2229 43),Z3328⟩,⟨Z759,(R u92 Z1439 92),(R Z2461 u64 64),Z3545⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,Z909,Z1614,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z366 71),Z3982,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R u37 Z1908 37),Z3166⟩,⟨⟨Z615,(R (R Z4110 u56 56) u120 120),Z615,Z615⟩,(R u57 Z1239 57),Z2267,Z3386⟩,⟨Z779,(R Z1497 u125 125),(R u57 Z2503 57),Z3591⟩⟩,⟨⟨⟨Z179,Z3862,Z179,Z179⟩,Z947,(R u92 Z1651 92),(R Z2774 u56 56)⟩,⟨⟨Z452,Z4010,Z452,Z452⟩,Z1115,Z1957,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z678 u30 30),Z4159,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u92 Z1325 92),(R Z2354 u42 42),Z3436⟩,⟨Z804,Z1540,(R (R Z2592 u113 113) u122 122),Z3651⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3885,(R Z269 u5 5),(R Z269 u5 5)⟩,Z982,(R u43 Z1773 43),Z2817⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,(R u7 Z1146 7),(R u106 (R u105 Z2145 105) 106),Z3303⟩,⟨(R u7 Z716 7),(R u92 Z1423 92),Z2392,Z3500⟩,⟨Z864,Z1559,(R Z2643 u113 113),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,Z894,Z1586,Z2683⟩,⟨⟨Z334,Z3964,Z334,Z334⟩,(R Z1049 u5 5),Z1866,(R u92 Z3098 92)⟩,⟨⟨(R Z572 u28 28),Z4064,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1196,(R u43 Z2233 43),Z3337⟩,⟨Z765,(R u92 Z1444 92),Z2475,Z3564⟩⟩,⟨⟨⟨Z154,Z3821,Z154,Z154⟩,Z917,(R (R Z1630 u30 30) u64 64),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z370 71),Z3992,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1089,(R u37 Z1912 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z628,Z4147,Z628,Z628⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3397⟩,⟨Z787,Z1528,Z2554,Z3614⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,Z958,Z1728,Z2786⟩,⟨⟨(R Z465 u42 42),Z4014,(R Z465 u42 42),(R Z465 u42 42)⟩,Z1124,Z2026,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z684,(R (R Z4163 u56 56) u120 120),Z684,Z684⟩,Z1353,Z2369,Z3445⟩,⟨Z810,Z1544,Z2601,Z3656⟩⟩,⟨⟨⟨Z285,Z3941,Z285,Z285⟩,(R Z995 u28 28),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨(R u43 Z503 43),Z4038,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u71 Z1161 71),(R u106 Z2161 106),(R Z3315 u120 120)⟩,⟨(R u7 Z723 7),(R u92 Z1427 92),Z2418,Z3508⟩,⟨Z869,Z1564,Z2649,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,Z1591,Z2693⟩,⟨⟨(R u7 Z340 7),Z3974,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1056,(R u37 Z1875 37),(R u57 Z3111 57)⟩,⟨⟨(R u92 Z591 92),Z4074,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1209,Z2243,Z3353⟩,⟨Z771,Z1461,Z2484,Z3570⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,Z924,(R u92 Z1637 92),Z2753⟩,⟨⟨(R u1 Z398 1),Z3996,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1101 u30 30),(R u101 Z1932 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z656,Z4151,Z656,Z656⟩,(R u57 Z1254 57),Z2332,Z3415⟩,⟨Z795,Z1532,(R Z2565 u58 58),Z3618⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3876,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z968 u67 67),(R u106 Z1749 106),Z2798⟩,⟨⟨(R u106 Z481 106),Z4018,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1128,(R (R Z2035 u39 39) u56 56),(R (R Z3263 u123 123) u125 125)⟩,⟨Z701,(R (R Z1364 u28 28) u59 59),(R u106 Z2373 106),Z3452⟩,⟨(R u1 Z819 1),Z1550,(R Z2616 u59 59),Z3663⟩⟩,⟨⟨⟨Z291,Z3945,Z291,Z291⟩,(R u92 Z1004 92),Z1831,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R Z4046 u56 56) u120 120),(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,(R u71 Z1169 71),(R u43 Z2188 43),Z3319⟩,⟨(R u71 Z739 71),(R u92 Z1431 92),Z2437,Z3515⟩,⟨Z876,Z1569,Z2656,Z3746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
