import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2474353 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1026932878649892996) (lf 16980599019) (lf 1204357)) (node (lf 119307817394327) (lf 119311441764505) (lf 105563317338136) (lf 119307817394327)) (node (lf 12282355879) (lf 8302034753247350751392) (lf 12282355879) (lf 12282355879)) (node (lf 135801968320663) (lf 16980484301) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 110511187435657) (lf 1925339) (lf 69827176546398) (lf 110511187435657)) (node (lf 1319053) (lf 14967070875) (lf 116560447045686) (lf 1319053)) (node (lf 828759099600830600) (lf 486445941139456036) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 2072763) (lf 15906513073) (lf 2072763) (lf 2072763))) (node (node (lf 14027071633) (lf 1728595) (lf 17248821441) (lf 14027071633)) (node (lf 53330676293657) (lf 123709890928845) (lf 126456722931776) (lf 53330676293657)) (node (lf 1450033) (lf 9076870068535266164902) (lf 1450033) (lf 1450033)) (node (lf 140200686117039) (lf 2056437) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 118207768879251) (lf 9002984002601856041108) (lf 1245208) (lf 118207768879251)) (node (lf 123708011454617) (lf 140202833862871) (lf 139652339056726) (lf 123708011454617)) (node (lf 12550856883) (lf 1908937) (lf 12550856883) (lf 12550856883)) (node (lf 12953575601) (lf 16980549845) (lf 12953575601) (lf 12953575601)))) (node (node (node (lf 13221568645) (lf 1646665) (lf 17114816731) (lf 13221568645)) (node (lf 7969822190145161576596) (lf 123709622493385) (lf 125354526933016) (lf 7969822190145161576596)) (node (lf 127005875298467) (lf 9445746396616225063072) (lf 127005875298467) (lf 127005875298467)) (node (lf 9076626847213796245654) (lf 9298226494919463764140) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 9731940485) (lf 14027432133) (lf 140203773386943) (lf 9731940485)) (node (lf 1810581) (lf 1810525) (lf 109963645616186) (lf 1810581)) (node (lf 1044936280432214152) (lf 9003074085041039229092) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 2072749) (lf 1071986469257216176) (lf 2072749) (lf 2072749))) (node (node (lf 7748434236364146507923) (lf 14295916691) (lf 3277089) (lf 7748434236364146507923)) (node (lf 15100813471) (lf 15101305037) (lf 117661166649416) (lf 15100813471)) (node (lf 1450159) (lf 57731273498697) (lf 1450159) (lf 1450159)) (node (lf 140200551866551) (lf 2056439) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 100615985488019) (lf 6308946002) (lf 1572928) (lf 100615985488019)) (node (lf 12013838499) (lf 1144036915530088606) (lf 139653278580836) (lf 12013838499)) (node (lf 409636) (lf 9224444023324234498218) (lf 409636) (lf 409636)) (node (lf 17248559281) (lf 17114783959) (lf 17248559281) (lf 17248559281)))) (node (node (node (lf 11074183301) (lf 8560262142083443769540) (lf 8389607532) (lf 11074183301)) (node (lf 1269787) (lf 1008925627905638600) (lf 109962706092076) (lf 1269787)) (node (lf 15637733541) (lf 15369789603) (lf 15637733541) (lf 15637733541)) (node (lf 106115288719513) (lf 17114718443) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 1433745) (lf 13758931085) (lf 9445881521099197104318) (lf 1433745)) (node (lf 12819112095) (lf 68725987057741) (lf 126456320278586) (lf 12819112095)) (node (lf 1417261) (lf 60480119693410) (lf 1417261) (lf 1417261)) (node (lf 69823350956087) (lf 1007715) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 10268876947) (lf 50583239802948) (lf 3244363) (lf 10268876947)) (node (lf 10805780625) (lf 16980353237) (lf 139651399532616) (lf 10805780625)) (node (lf 12953460881) (lf 128108608659657) (lf 12953460881) (lf 12953460881)) (node (lf 140200551833759) (lf 2056419) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 963857191877664914) (lf 9076798002144061571270) (lf 1835104) (lf 963857191877664914)) (node (lf 6778363941) (lf 123710025212113) (lf 6778363941) (lf 6778363941)) (node (lf 1499191) (lf 68726792429645) (lf 1499191) (lf 1499191)) (node (lf 1459212463857270853) (lf 16577650871) (lf 1459212463857270853) (lf 1459212463857270853)))) (node (node (node (lf 10268778629) (lf 8560262142083443753096) (lf 16980484317) (lf 10268778629)) (node (lf 981886983952621714) (lf 6241869907) (lf 139649520484396) (lf 981886983952621714)) (node (lf 11879620745) (lf 59930162520101) (lf 11879620745) (lf 11879620745)) (node (lf 549473243359494170) (lf 17114718383) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 10805715081) (lf 15101206733) (lf 17249067201) (lf 10805715081)) (node (lf 14966579355) (lf 139103322218715) (lf 116561118134336) (lf 14966579355)) (node (lf 12819226795) (lf 9076870068535266394310) (lf 12819226795) (lf 12819226795)) (node (lf 106115691405471) (lf 811059) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 14295441557) (lf 119311307415701) (lf 3211631) (lf 14295441557)) (node (lf 15100813457) (lf 1576312652513886294) (lf 138552693194836) (lf 15100813457)) (node (lf 1466419) (lf 15638257865) (lf 1466419) (lf 1466419)) (node (lf 1581121) (lf 1859763) (lf 1581121) (lf 1581121))) (node (node (lf 262169) (lf 9076798002144061472918) (lf 2080894) (lf 262169)) (node (lf 15369281669) (lf 141302345474257) (lf 15369281669) (lf 15369281669)) (node (lf 507959) (lf 15906726061) (lf 507959) (lf 507959)) (node (lf 117111478853765) (lf 8389615707) (lf 117111478853765) (lf 117111478853765))))) (node (node (node (node (lf 10872832132) (lf 14362935495) (lf 16980599003) (lf 10872832132)) (node (lf 119307280507017) (lf 123709622509769) (lf 109961363914776) (lf 119307280507017)) (node (lf 15503581351) (lf 9445746397716005191840) (lf 15503581351) (lf 15503581351)) (node (lf 7010591510958326464662) (lf 16980484269) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 13490069641) (lf 15705260236) (lf 69827176546366) (lf 13490069641)) (node (lf 1810593) (lf 14698569883) (lf 125356540198966) (lf 1810593)) (node (lf 1044936280432230564) (lf 468429893160960036) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1581229) (lf 17248886993) (lf 1581229) (lf 1581229))) (node (node (lf 7674638256168252833928) (lf 5839167571) (lf 3285391) (lf 7674638256168252833928)) (node (lf 158336117121048) (lf 139103322218709) (lf 138551351017536) (lf 158336117121048)) (node (lf 20401496108) (lf 9076870067985174806694) (lf 20401496108) (lf 20401496108)) (node (lf 140200686117023) (lf 2007267) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 100615985504407) (lf 9003002017000365523092) (lf 1409068) (lf 100615985504407)) (node (lf 123708011454609) (lf 140202833862815) (lf 138553498501216) (lf 123708011454609)) (node (lf 12282388643) (lf 7449976939) (lf 12282388643) (lf 12282388643)) (node (lf 12953575585) (lf 16443547861) (lf 12953575585) (lf 12953575585)))) (node (node (node (lf 10000375941) (lf 6979919940) (lf 17114816699) (lf 10000375941)) (node (lf 7969822186296669536392) (lf 123709622493337) (lf 138548666662936) (lf 7969822186296669536392)) (node (lf 1035927981531652258) (lf 6913040483) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9076653869361651826838) (lf 1957999) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 112711552868493) (lf 15906513101) (lf 9445881521099734106334) (lf 112711552868493)) (node (lf 1810573) (lf 68725987057755) (lf 116560715481146) (lf 1810573)) (node (lf 96218878664867) (lf 9003056068993060733092) (lf 96218878664867) (lf 96218878664867)) (node (lf 138551351525548) (lf 1153052362329948336) (lf 138551351525548) (lf 138551351525548))) (node (node (lf 1220629) (lf 14698602707) (lf 3260721) (lf 1220629)) (node (lf 106113677910169) (lf 16980386013) (lf 125357748158536) (lf 106113677910169)) (node (lf 12953460911) (lf 7047274569) (lf 12953460911) (lf 12953460911)) (node (lf 140200551866543) (lf 2023651) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 118209782145171) (lf 6308946002) (lf 1638472) (lf 118209782145171)) (node (lf 15235063971) (lf 1843297) (lf 139653412798566) (lf 15235063971)) (node (lf 409620) (lf 1941613) (lf 409620) (lf 409620)) (node (lf 9445602264933327044768) (lf 17114783927) (lf 9445602264933327044768) (lf 9445602264933327044768)))) (node (node (node (lf 13221666949) (lf 8560226109437932765320) (lf 8389607516) (lf 13221666949)) (node (lf 10671579283) (lf 977398781112287384) (lf 116559775957036) (lf 10671579283)) (node (lf 11879637129) (lf 15504007331) (lf 11879637129) (lf 11879637129)) (node (lf 12416639129) (lf 16040943791) (lf 12416639129) (lf 12416639129))) (node (node (lf 1433759) (lf 15906611405) (lf 9445881518900173848766) (lf 1433759)) (node (lf 14966595743) (lf 68725718556749) (lf 138550948364346) (lf 14966595743)) (node (lf 11879702699) (lf 60480119693410) (lf 11879702699) (lf 11879702699)) (node (lf 69823216705591) (lf 1007699) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 117108257235091) (lf 50583239802900) (lf 3260747) (lf 117108257235091)) (node (lf 12953329817) (lf 16980353229) (lf 117661971955796) (lf 12953329817)) (node (lf 1581233) (lf 15638257893) (lf 1581233) (lf 1581233)) (node (lf 7084410014100092207262) (lf 2056403) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 1253401) (lf 8191327264458147414166) (lf 1867876) (lf 1253401)) (node (lf 11611185315) (lf 123710025179345) (lf 11611185315) (lf 11611185315)) (node (lf 4161200178) (lf 68726792429613) (lf 4161200178) (lf 4161200178)) (node (lf 117111747322053) (lf 2056315) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 110511187370117) (lf 181426532859980) (lf 9445872513900345131228) (lf 110511187370117)) (node (lf 1319067) (lf 14967087323) (lf 102266795671606) (lf 1319067)) (node (lf 15637815461) (lf 59930430971941) (lf 15637815461) (lf 15637815461)) (node (lf 1581243) (lf 1144045712696983726) (lf 1581243) (lf 1581243))) (node (node (lf 11879456905) (lf 15101206729) (lf 141304358772929) (lf 11879456905)) (node (lf 12819095703) (lf 15101305051) (lf 117660629778496) (lf 12819095703)) (node (lf 12819226791) (lf 9076870068535266394278) (lf 12819226791) (lf 12819226791)) (node (lf 106115691372719) (lf 679987) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 117108257235077) (lf 9003002018649834406084) (lf 3285391) (lf 117108257235077)) (node (lf 15101075617) (lf 123710025195735) (lf 139652204838996) (lf 15101075617)) (node (lf 450611) (lf 15638241481) (lf 450611) (lf 450611)) (node (lf 4362584112) (lf 1728691) (lf 4362584112) (lf 4362584112))) (node (node (lf 88520954929301) (lf 9076798001593970114710) (lf 94568200896536) (lf 88520954929301)) (node (lf 1026915284114751620) (lf 141302345441489) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100617327796375) (lf 16980484325) (lf 100617327796375) (lf 100617327796375)) (node (lf 125908377247941) (lf 8389615675) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 10000343173) (lf 15436677319) (lf 16980598971) (lf 10000343173)) (node (lf 119307280490633) (lf 123709622509721) (lf 116558433779736) (lf 119307280490633)) (node (lf 15503646887) (lf 9445746397716005126304) (lf 15503646887) (lf 15503646887)) (node (lf 9076653869361651925158) (lf 15906480301) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 13490135177) (lf 6241755205) (lf 69827176415294) (lf 13490135177)) (node (lf 1220749) (lf 16846119067) (lf 138550679928886) (lf 1220749)) (node (lf 1044936279761125512) (lf 486445941139210276) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16980123821) (lf 1153052362330144976) (lf 16980123821) (lf 16980123821))) (node (node (lf 10134659219) (lf 14430150867) (lf 3227925) (lf 10134659219)) (node (lf 10805829785) (lf 15101305045) (lf 139650862661696) (lf 10805829785)) (node (lf 11879702701) (lf 1908841) (lf 11879702701) (lf 11879702701)) (node (lf 105015911309487) (lf 2007251) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 118208171548823) (lf 9003002018649834291348) (lf 1490998) (lf 118208171548823)) (node (lf 11208532131) (lf 140202699612375) (lf 126459138850916) (lf 11208532131)) (node (lf 12282388627) (lf 16040960235) (lf 12282388627) (lf 12282388627)) (node (lf 17248559295) (lf 138554908639444) (lf 17248559295) (lf 17248559295)))) (node (node (node (lf 11074117765) (lf 6979977289) (lf 2072701) (lf 11074117765)) (node (lf 7969822190145161576584) (lf 119311307448473) (lf 100067101294636) (lf 7969822190145161576584)) (node (lf 11879637157) (lf 15504023779) (lf 11879637157) (lf 11879637157)) (node (lf 9076653868811560468630) (lf 201218077835366) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 918828891648401540) (lf 14832738501) (lf 9445881521099734106302) (lf 918828891648401540)) (node (lf 990879889287708812) (lf 68725718605909) (lf 117660227125306) (lf 990879889287708812)) (node (lf 129205167022243) (lf 9003074083391570215076) (lf 129205167022243) (lf 129205167022243)) (node (lf 1564735) (lf 1153052362061512880) (lf 1564735) (lf 1564735))) (node (node (lf 5704458261) (lf 14430134419) (lf 3227973) (lf 5704458261)) (node (lf 123705863954585) (lf 139103053717709) (lf 126457259802696) (lf 123705863954585)) (node (lf 1450157) (lf 7047258185) (lf 1450157) (lf 1450157)) (node (lf 140200551866527) (lf 2023635) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 118209782210711) (lf 712786) (lf 1736788) (lf 118209782210711)) (node (lf 8338730055520019054755) (lf 53332690051105) (lf 139654889193596) (lf 8338730055520019054755)) (node (lf 3355738132) (lf 68726792478821) (lf 3355738132) (lf 3355738132)) (node (lf 1613893) (lf 16577781975) (lf 1613893) (lf 1613893)))) (node (node (node (lf 13221798021) (lf 8560262138234951729288) (lf 8389492828) (lf 13221798021)) (node (lf 12550627475) (lf 1008925627905540248) (lf 117659287601196) (lf 12550627475)) (node (lf 15637815463) (lf 15772442787) (lf 15637815463) (lf 15637815463)) (node (lf 12953526425) (lf 17114718439) (lf 12953526425) (lf 12953526425))) (node (node (lf 11678236816) (lf 8707854109071898083468) (lf 17249067261) (lf 11678236816)) (node (lf 10671579287) (lf 12839366271999406669900) (lf 139650460008506) (lf 10671579287)) (node (lf 12819243183) (lf 6980165730) (lf 12819243183) (lf 12819243183)) (node (lf 106115691405495) (lf 1007667) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 14295408787) (lf 46734747664404) (lf 3277149) (lf 14295408787)) (node (lf 15100813465) (lf 1826911) (lf 125358553464916) (lf 15100813465)) (node (lf 1450129) (lf 15638257865) (lf 1450129) (lf 1450129)) (node (lf 9371810785588751483038) (lf 2056371) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 2147688468) (lf 9076798002144061571222) (lf 1884262) (lf 2147688468)) (node (lf 15369281699) (lf 123710025179297) (lf 15369281699) (lf 15369281699)) (node (lf 4161200178) (lf 15906726117) (lf 4161200178) (lf 4161200178)) (node (lf 125907840344261) (lf 8523849851) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 13490004101) (lf 1794253) (lf 2089087) (lf 13490004101)) (node (lf 1269909) (lf 14967070931) (lf 105565330604086) (lf 1269909)) (node (lf 15637717129) (lf 59930162274341) (lf 15637717129) (lf 15637717129)) (node (lf 16980123835) (lf 16040960209) (lf 16980123835) (lf 16980123835))) (node (node (lf 14026940553) (lf 14027399313) (lf 17249050849) (lf 14026940553)) (node (lf 14966841503) (lf 139103053766869) (lf 123158187999296) (lf 14966841503)) (node (lf 16040583343) (lf 8781695141208057757862) (lf 16040583343) (lf 16040583343)) (node (lf 106115691372703) (lf 67076786634802) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 14295408773) (lf 8117540287063797563540) (lf 3252619) (lf 14295408773)) (node (lf 106113677861009) (lf 140202833862875) (lf 125358687682646) (lf 106113677861009)) (node (lf 483379) (lf 1908965) (lf 483379) (lf 483379)) (node (lf 4362584096) (lf 9224480056518695862450) (lf 4362584096) (lf 4362584096))) (node (node (lf 84122774184073) (lf 123709622509781) (lf 100065759117336) (lf 84122774184073)) (node (lf 12282290339) (lf 123709622460577) (lf 12282290339) (lf 12282290339)) (node (lf 105015642742935) (lf 15906676941) (lf 105015642742935) (lf 105015642742935)) (node (lf 125908377182341) (lf 8523833403) (lf 125908377182341) (lf 125908377182341))))) (node (node (node (node (lf 11074084997) (lf 15436792007) (lf 17114816747) (lf 11074084997)) (node (lf 6789122479188201341064) (lf 119311441666201) (lf 117657945423896) (lf 6789122479188201341064)) (node (lf 100617059360931) (lf 9445746397715736690848) (lf 100617059360931) (lf 100617059360931)) (node (lf 9076653869361651925142) (lf 139104127590605) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 900803498022609028) (lf 7315628109) (lf 69826371108926) (lf 900803498022609028)) (node (lf 14832279693) (lf 9224371956933029675162) (lf 105565599039546) (lf 14832279693)) (node (lf 1044936280432230536) (lf 9003074085041039229124) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 2072769) (lf 1153052362330144944) (lf 2072769) (lf 2072769))) (node (node (lf 10403111059) (lf 14698586323) (lf 3211553) (lf 10403111059)) (node (lf 12953329823) (lf 139103322218701) (lf 116561655005256) (lf 12953329823)) (node (lf 12953460911) (lf 7047274597) (lf 12953460911) (lf 12953460911)) (node (lf 105015911309471) (lf 2007219) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 118209782161559) (lf 1761367) (lf 1523770) (lf 118209782161559)) (node (lf 11476967587) (lf 1144037465621479582) (lf 138553766936676) (lf 11476967587)) (node (lf 12550824099) (lf 16846282987) (lf 12550824099) (lf 12550824099)) (node (lf 141300197744817) (lf 17114783975) (lf 141300197744817) (lf 141300197744817)))) (node (node (node (lf 13221601413) (lf 128107668971721) (lf 68727664902236) (lf 13221601413)) (node (lf 7969822190145161560200) (lf 123709622395033) (lf 102266124582956) (lf 7969822190145161560200)) (node (lf 11208532105) (lf 15772459235) (lf 11208532105) (lf 11208532105)) (node (lf 12953526455) (lf 16040943847) (lf 12953526455) (lf 12953526455))) (node (node (lf 1302673) (lf 15906480325) (lf 9445881521099733975230) (lf 1302673)) (node (lf 10805829783) (lf 68725987057749) (lf 125356808634426) (lf 10805829783)) (node (lf 1053944579064430763) (lf 1892455) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 69823350956091) (lf 1153051262549885104) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 151738241974293) (lf 1744981) (lf 3195211) (lf 151738241974293)) (node (lf 123708011454623) (lf 14832804045) (lf 138551887888456) (lf 123708011454623)) (node (lf 11879686289) (lf 15638257893) (lf 11879686289) (lf 11879686289)) (node (lf 140200551833775) (lf 2023603) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 819742003801809042) (lf 770135) (lf 1753174) (lf 819742003801809042)) (node (lf 1351717) (lf 123710025212121) (lf 1351717) (lf 1351717)) (node (lf 294932) (lf 68726792478765) (lf 294932) (lf 294932)) (node (lf 55531042054213) (lf 16577781943) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 9731907717) (lf 8560262142083443769480) (lf 17249050875) (lf 9731907717)) (node (lf 14698111123) (lf 6376104027) (lf 138550008840236) (lf 14698111123)) (node (lf 15637733513) (lf 1876069) (lf 15637733513) (lf 15637733513)) (node (lf 105565532897432) (lf 16040911023) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 9731940489) (lf 1712209) (lf 17249067233) (lf 9731940489)) (node (lf 12819095707) (lf 123709890978005) (lf 109964048269376) (lf 12819095707)) (node (lf 16040468655) (lf 7382827111) (lf 16040468655) (lf 16040468655)) (node (lf 106115691405487) (lf 811091) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 10268876933) (lf 119311307530437) (lf 3211615) (lf 10268876933)) (node (lf 12953329809) (lf 69825498701911) (lf 126458065109076) (lf 12953329809)) (node (lf 12953460881) (lf 1908967) (lf 12953460881) (lf 12953460881)) (node (lf 9371806279240076607646) (lf 1859795) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 204820) (lf 9076770979996205891734) (lf 2064508) (lf 204820)) (node (lf 11611185285) (lf 123709890961617) (lf 11611185285) (lf 11611185285)) (node (lf 450610) (lf 16980484331) (lf 450610) (lf 450610)) (node (lf 125908377215173) (lf 8389615723) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 10268844169) (lf 1925325) (lf 69826438225983) (lf 10268844169)) (node (lf 1319061) (lf 16846151899) (lf 109963377180726) (lf 1319061)) (node (lf 15637881009) (lf 486445941139456068) (lf 15637881009) (lf 15637881009)) (node (lf 1532077) (lf 15906709713) (lf 1532077) (lf 1532077))) (node (node (lf 11879587985) (lf 15101206673) (lf 17249050817) (lf 11879587985)) (node (lf 1318945) (lf 14832853205) (lf 125357211287616) (lf 1318945)) (node (lf 8781505959783715651750) (lf 9076843046387410583718) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 140200686117047) (lf 2023669) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 100615582834835) (lf 9003002018649834406036) (lf 3219847) (lf 100615582834835)) (node (lf 123705863905425) (lf 123710025195679) (lf 138552827412566) (lf 123705863905425)) (node (lf 3959873587) (lf 15638241481) (lf 3959873587) (lf 3959873587)) (node (lf 4362469408) (lf 16980549861) (lf 4362469408) (lf 4362469408))) (node (node (lf 88520954929289) (lf 119311441764553) (lf 102264782405656) (lf 88520954929289)) (node (lf 15503515811) (lf 9445746397716005191888) (lf 15503515811) (lf 15503515811)) (node (lf 135802505322647) (lf 15906676909) (lf 135802505322647) (lf 135802505322647)) (node (lf 954875284611965060) (lf 17114833147) (lf 954875284611965060) (lf 954875284611965060))))))
set_option maxRecDepth 65536 in
private def p2474353 : Prog := (q (q (q (q (q (q (q (q (q (w 0x942277c1f704b5 0x41409344f183de 0xfec20844f386ae 0x13de1b5841089eb) (w 0x5d227cc04b02d5 0xb1c11144fb82be 0x56c0b544fd8572 0x14060ae816889ff)) (q (w 0x5aa281c1a90921 0xc2c199450582ba 0x141e0d681728667 0x5a2284c0f102d1) (w 0x68c248450b81de 0xdac15484148a1b 0x14460b280028a1f 0x1be05a804700dd))) (q (q (w 0x144e18683530675 0x9da28ac35d0651 0x95c1954517848a 0xd74265425787ae) (w 0x146e0a983a68a33 0xa28ec2490091 0xd1c191451f80a6 0x8ec10b45218616)) (q (w 0xa34029808a8a47 0xc4428f82608a4b 0x97a28fc3e307ae 0x39407d4527848e) (w 0xd207dc129024e 0x4040934529828e 0x6ec0c1452b828e 0x14be05880348a5b)))) (q (q (q (w 0x58c0c14531826a 0xf3c0c5453381fa 0x40429681bb079f 0x6e60dc80348a5b) (w 0x14d607e81630311 0x14de1f181f70655 0x104a29cc3b30825 0xdcc208453b87f6)) (q (w 0x106a29fc3f50a7b 0x414092454187fe 0x8bc116841a8a87 0x151e1bd83288a8b) (w 0x2322a4c0f50249 0xd22a5c28f01aa 0x3f40c4454d8202 0x49c07281288a9f))) (q (q (w 0x7040e180348aa3 0x8ec14783088aa7 0x155e16580d50aab 0x156620084030445) (w 0x60a2adc3d704bd 0x10922aec101038a 0x6dc0dc455f85ae 0x6e60b18510836f)) (q (w 0xd2288c15d02d9 0x61a2b0c1cb039a 0x113c10d456387d6 0x25604a851c8acb) (w 0x49a2b3c1f7064d 0xed420945698276 0x5d60d981748ad7 0x9560b583bb04a9))))) (q (q (q (q (w 0xb9a2b6c24304d5 0x104205cc0b90542 0xd6410142a187ea 0xc2c190456f840e) (w 0x15ce0ca81ea8ae3 0x8520abc1570a51 0x98210ac01b03f2 0x41419f452980b6)) (q (w 0x15de18783268aeb 0x52401a457986ea 0x15f61bb83a48af7 0x7f4195457f8722) (w 0x98a2c0c3e301f2 0xfc01a4583848e 0x3e409245858166 0x3740a885728b0f))) (q (q (w 0x160e15e85828ae7 0x162619083b10821 0x7fa2c5c0670311 0xca4195822f0012) (w 0x262c080f9024a 0xf4418784fd0835 0x110c22944fd87be 0x612221c4550436)) (q (w 0x1fc090445381fa 0x16361c0855888ab 0x3bc078851509d1 0x12641e883c102d2) (w 0x19c0c981868a2b 0x13a40f7831e8b1f 0xffc2ac836b070e 0x164e1a983288b23)))) (q (q (q (w 0x6a424c80f109d2 0xf0428080ef0b1a 0x10141ff84b507a2 0x164418584e88b1b) (w 0x16461ff8559070e 0xd2c2c881a90a29 0x574268858d09d6 0x13ae1ff8405096a)) (q (w 0x3c4274835f0651 0x145607783d10782 0x14542c6c1a90931 0x10141ff84b50a02) (w 0x13ae2ac838109d6 0x61a28ac1ad0309 0x30403a459180ce 0x1656185831e80eb))) (q (q (w 0x86a128c24304a1 0x1ac0c4445188a2 0x166608281848b2f 0x5740b480f10b19) (w 0x166e07885008b1b 0x140227cc4f904c5 0x7ec196859d81de 0x12d41e883c1070e)) (q (w 0x13ac26d8559080a 0x163425a459f87fe 0xffc2cf84e9080a 0x168611483ae8b1b) (w 0x16522d1c3bb04a5 0x56c0b4459583de 0x94e15782528b4b 0x97612e83c504c9)))))) (q (q (q (q (q (w 0x14ba132c3fb0a79 0x14be0c481870276 0x97a29ec2bd054d 0x56c0bb45a785a2) (w 0x168e2d1816a8b53 0x9dc13c824b05cd 0x14b60c7852c85cf 0xf241df83810835)) (q (w 0xf9c1ca83388b57 0x16be01281268b5b 0x1092226c45d0899 0xf0c2ba45b187ea) (w 0x8c0934575877e 0xf7c07c83288b67 0x16de2b5816a8b6b 0x7aa2d1c04d0b45))) (q (q (w 0xc342d645b982a6 0x16ee1fa84128b5b 0x5a22c3c01d0b0d 0x90c13645bd8ad6) (w 0x10cc1e484308b7f 0x10ce00f80428863 0x17060e781d10069 0x170e0de81bb0069)) (q (w 0xebc11983650445 0x4040c24233875a 0x614031854c86cb 0xaa42dd45c5830e) (w 0xd541ca83ac8b8f 0x9cc1e682788b93 0x9e602685b684e7 0x152a2dbc35d075d)))) (q (q (q (w 0x9ca2a5c02500ce 0xe641d545cb80ce 0xfc403681868b9b 0x112c22d844880db) (w 0xa3c11d83008893 0x113c22f84588603 0xd210dc21b071a 0x61a0a2c14f028a)) (q (w 0xee4190414f80d6 0x112e18880ec871b 0xe9a01fc03f0a61 0x134282444f86ba) (w 0x12c41a584a888b3 0x6fc21c81ea88b7 0x160e1f085828a63 0x5d2295c18f0a55))) (q (q (w 0x5842ae45cf82be 0x15c61a385708abb 0x8522bfc4350afd 0x91c29e4215851a) (w 0x17160c985c48a7b 0x111222fc45f0ac9 0x100c29e444588ba 0xcf41e5834088bb)) (q (w 0xcb61f1832c867b 0x13ba00bc0170085 0x7c01a434187c6 0x14f61e1855a89df) (w 0x156e1e083d304bd 0xcac194822f03fd 0x1596026816a845f 0xcd22e8c3810445))))) (q (q (q (q (w 0xff42af45d38616 0x175e02280708bab 0x17661fe81af0abd 0x7d60fa8351064d) (w 0xb622edc1af0849 0x10d426242d988ae 0x5740cc4457887e 0xf7c1bd841a8333)) (q (w 0x5de0bb84648bbb 0xad22b1c1bf0ac5 0xedc19a42b58886 0x177e1c584208887) (w 0x10c22f0c2af0825 0xf5c13045e3835a 0x7dc19585e58786 0x4b407645e787c6))) (q (q (w 0x17a60098200825b 0x15ea2f5c25b04be 0xa34130415582aa 0x151e1ae85468af7) (w 0xba22f6c30d067d 0x56c2b245ef8166 0x17ce00a81fe8be3 0xebc1d281370735)) (q (w 0x17d60fc8528826f 0xc9a1dbc3b70661 0x2f403645f38be6 0x9cc13b82e707b6) (w 0x14008812485cf 0xe361c681688bef 0x104411382ab08a1 0xf3413045f98826)))) (q (q (q (w 0x17f602c825c8bf7 0x94e157853904a5 0xdbe1fb836f0821 0xeb229cc0230425) (w 0x110c13445ff86c2 0x159e1f185668c03 0xd22d6c34f0b59 0xc9a063c0d7018e)) (q (w 0xee419140d787be 0x7bc12a43b982d2 0xfbc0c9818484ab 0x2bc0454603820a) (w 0x64c27940af811e 0x64c031808c8c0b 0x150e0c985428c0f 0xdcc0b483b50821))) (q (q (w 0xa0428b460981e2 0x149228bc06707e2 0x18c0c5460b80be 0x5440a385c3006a) (w 0x56c284418b832a 0xe36078838c8c1b 0xdb61fb836d0821 0xa0c1c3cf0305)) (q (w 0x183e07c83cf81ea 0x4922cbc1650b2d 0xa01dc1230076 0x14046461182c6) (w 0x4240c440058112 0x2d4038461382c6 0x18560118128816b 0x10b230bc0250251))))))) (q (q (q (q (q (q (w 0x4a230cc1c10732 0x7600e861b81f2 0x9b2023c0470169 0xf5c13140b58886) (w 0x114e0b184528887 0x49a30ec0f70251 0x61230fc123000e 0x802310c101039e)) (q (w 0x8b6130825f045a 0xb3e16782bf0445 0x188e0c480bb0309 0x157c134c3b304d1) (w 0x14fc245462585ae 0x17e61b685f88c4f 0x9ea314c3490ba5 0x98a315c24d00d6))) (q (q (w 0x7140c2462d8402 0x4920e2c1610202 0xd201dc03b004e 0x14aa036c5c300da) (w 0x48a013c031004e 0x4040a38027000e 0xd4c2f640278a56 0x7dc1af85768bdb)) (q (w 0x161e1af85868aef 0x18be0da81610309 0x17b608283ef0bd9 0xc821dbc3b704d9) (w 0x9e2190c30b0692 0x7bc1914279855e 0xda2191c30b0692 0xf241e58139027a)))) (q (q (q (w 0x18ae1f8862a8793 0x7d22cbc3f10b2d 0x59c09641f5861a 0x59e1ef8546825b) (w 0x18822a3c30d0b25 0x10e430c459387d6 0x761af801c8c33 0x15da1a4c3490b29)) (q (w 0x63c013457787c6 0x262c38008804f 0x4b22c3c2af0b75 0xaf420d412d862a) (w 0x88a18ac58d07c2 0x88a1bcc38506f2 0x7521c2c37d06ea 0x188c0c280ed0272))) (q (q (w 0xdc415884148b2b 0x18c61ba83288c43 0x8ae1d6822b074d 0x15c2319c3d50c31) (w 0x6c40b9463581e2 0xdac150417382b6 0x18e60f783248c6f 0x164203ac04d00e9)) (q (w 0x17c0c4459187e2 0xfc40b0858e8c77 0x18f60b081888b1f 0x136231fc1af03b9) (w 0x9fc1a042cf859e 0xa7e14f83dc84ff 0xc3430780090075 0x97c2a285e88077))))) (q (q (q (q (w 0x4c12f454584b6 0xd4c01d401384b6 0x9fe122827e8077 0x88a2f4c3770ba1) (w 0xcae195864183f6 0x190e12782d1059d 0xc342c081b907b9 0x187c0dc464586a6)) (q (w 0x15bc19d4647820a 0x144001433b8686 0xd8e1b1821a8687 0x22c01f80110241) (w 0x222b7c019000a 0xfc043400986a6 0x60c0c486470bee 0x17de00c8193020a))) (q (q (w 0xd2324c0d1011d 0x84324464b8042 0x152607e85488c93 0xcfa326c5c10b89) (w 0xb442fe41098212 0x19460aa84f28c9f 0x13ba329c0d10069 0x13be044808f00ca)) (q (w 0xd232ac1ad03b9 0x62a065c0dd0196 0x7f42944657820a 0x64c08281828a53) (w 0x17dc0dc81888cb3 0x14a232dc193020a 0x68c24b452987c6 0x41400481b8892f)))) (q (q (q (w 0x17da004c3c707b2 0xa2fbc00306ae 0x16c0dc854f8a9e 0x84a292c5250116) (w 0x422109c007002a 0x2e431541098626 0x2e6126806b0092 0x252189c0d10a5d)) (q (w 0xa04ac16100be 0x197e028865d80ae 0x1082189c0810625 0x20c328421b8436) (w 0xf640c486618c46 0x4141f78357067e 0xfbc30946638326 0x19962df846e8c27))) (q (q (w 0x76c0a083570c8d 0x19c32c8189035a 0x199e0c9810507de 0x5a40ed81590a29) (w 0x150c09380ef0282 0x4141f7802506b2 0x198431e41598326 0xfbc082819302c2)) (q (w 0x6141ec833a8a2b 0x157c21081ad0716 0xcee16b810507de 0x157e23785d908cd) (w 0x199c0ac82030cc5 0x165c30985f68c7b 0x64c08283ef00ce 0x129c1fe833a8bef)))))) (q (q (q (q (q (w 0x64c2fb84bb0a2a 0x131631e84bd098a 0x9a616b82690675 0x64001433b8976) (w 0x2e407e8515810e 0xfc40c981890626 0xff42ed40b980ce 0x60a258c4b10627)) (q (w 0x31401a81010caa 0x6404380bf01a2 0x5940b180030326 0xa4403382050172) (w 0xfc42a745db849e 0x176c02880570c22 0x93c14880670326 0x197c043454f898a))) (q (q (w 0x15362a681828bb7 0x1992258c1a10961 0x2e22a7c54f050e 0x31432945f780ae) (w 0x197c309c0870c23 0x194e2c384de8c7b 0x2e40b083130955 0xfc414085350cbe)) (q (w 0x34404346558326 0x116c1054661803e 0x98c1fe81ed0952 0x14d40d683cd084a) (w 0x64c00c80030a66 0x12b40d6862488b7 0x2fc062863f0a9a 0x164330845b010e)))) (q (q (q (w 0x1894256445b8326 0x15340d6842507fa 0x116c0b2851d0126 0x16416886610342) (w 0x64c32a829107c2 0x116e26282050a9e 0x14d41ed865f0171 0x2e60c983f104f6)) (q (w 0xb54262820508de 0x12aa22dc45b05ae 0x134c2ec851d8342 0x153c22d8287051a) (w 0xff413584ac88b7 0x9bc25646258766 0x18963128425035e 0x157a333c2d708dd))) (q (q (w 0x116c03386698342 0x2e416a865488b7 0x153406285148173 0x14560c986610a66) (w 0x25428a81c70069 0x64c02c86610aba 0x25428a46258c4a 0x18fc0ee84ad035a)) (q (w 0x137c02c85bb05da 0x2e4148862505ae 0x116c2a784c5040a 0x2e6146846c812b) (w 0xbb6333826f08dd 0x153c05c809500ce 0x19842fb8342812b 0x163c0e380350a6a))))) (q (q (q (q (w 0x64c1f881610aba 0x81421283fd094e 0x184a05cc4c5050e 0xc212c01900ae) (w 0x61c080816508b7 0x14d405c81ad0306 0x130a05cc19307e2 0x16c425385158342)) (q (w 0x40431e454f8baa 0x153c0d685330306 0x2e425d8291004a 0x2e604a8193049e) (w 0x12dc2aec34b0c01 0x12e4140828d0976 0x25426284c10172 0x19c13784ba8173))) (q (q (w 0xa05cc0950172 0x9ec31583db0bee 0x19c1438535040a 0xb5416b84bb07e2) (w 0x64c26280950172 0x2e62dd84de812b 0x2d2143c41f066d 0x55400e43378696)) (q (w 0x11e404a8470803b 0x131616b826a812b 0x22c04480390a5d 0x6e201cc3f100ce) (w 0xd6c10845f78036 0x17dc102421183ee 0x19c17380390116 0x19c17345f787e2)))) (q (q (q (w 0x184e11e821685cf 0x64c10282e70cd1 0xb5c2ae42e7812a 0x17c028808a8c57) (w 0x15c057801c8c7b 0x18f41af85490006 0x197200ec193004a 0x64c03385f70a6a)) (q (w 0xb9c00e84728a93 0x15b4255401d812a 0x11bc16b85d90342 0x18fe0f683248bb3) (w 0xda41a2836b0c9e 0x4e409e80ef01f6 0x17141118595007e 0x91c0018101038a))) (q (q (w 0x7e40f9803507b6 0x23c12f855b0a7a 0x193c0d48649015e 0x15242ec805905a2) (w 0xc5c0c980950c7a 0x761738025003a 0x184a01fc5510005 0xfc42ec40af86c2)) (q (w 0x1642d341f9803a 0x16d40ff832685cf 0xf3417381f88a7b 0x9ba00ec095003a) (w 0x85401f41f985ae 0x1656012836102aa 0x64c2fb80510a91 0x169e1ef84728a93)))))))) (q (q (q (q (q (q (q (w 0xb5c25883470c01 0x2542a4846f0b4e 0xa00ec01d077e 0x165c32c85350ade) (w 0x4141f7819300ce 0x64c134846e8963 0x25400e82698962 0xd4c3078542803b)) (q (w 0x15261f885488a87 0xf84173456f812a 0x15b413584b90482 0x15340d6854e84d7) (w 0x9404680d1018a 0x64c16b855d096e 0x9ae16b826a818b 0x12ea173c05b0005))) (q (q (w 0x9ae04a856f04d6 0x9ac19dc4b10675 0x760c98095003a 0x7e60fc865309a5) (w 0x198400c81b90a5d 0x1640c9808b0112 0xd40e2855e84d7 0x64c04780d1038b)) (q (w 0x346135806300b2 0x18c068801f0389 0x64c04a81f904d6 0x7e2068c01d0ade) (w 0x23a0e2c01d0ade 0x16412f81930146 0x2e2051c3cd077e 0x4b205cc62505ae)))) (q (q (q (w 0x6042af800301ea 0x8b432080b900be 0xafc0518019004a 0x16412f82610552) (w 0x3441df83cd038a 0x9a400e856f012a 0x165425c40a3812a 0x17c03184b70b0e)) (q (w 0x12ec16b80c50aba 0x64c04a8549040e 0x28c19d84c30982 0x11c40c98095003a) (w 0x3c41dc401d88f2 0x8b400a8260812b 0x6c40d7849a8147 0x3e00782008173))) (q (q (w 0x9ca062c2af0a29 0x14c17340d180ca 0x31606284a6825b 0xcca0c0c1a1094d) (w 0x161c23b41c5868e 0x9a61a6838c83f3 0x1192135c1a10935 0x7600e82738b52)) (q (w 0x14f216bc5b503fd 0xb4e2ee837b05a6 0x1182199c05b0a3d 0x11c400e846d00ea) (w 0x742d1848080eb 0xcec22c80c48677 0x7425e84b90902 0xdc4207407580ea))))) (q (q (q (q (w 0x9340358274818b 0x76412780748677 0xfbc2cc4075883a 0x15741a5828686e3) (w 0xe361b08522850f 0xd741bd84fd064d 0x23a240c3df087a 0x81c1c644b1803e)) (q (w 0x22c03382068977 0x22e1478025071a 0xd840aa86150069 0x1a40498048871b) (w 0x24e1b5834880d3 0x31225ec3f10b15 0x107c2b640c58566 0x3e118800e8983))) (q (q (w 0xcea084c3ef0211 0xf8c12b423187e2 0x8e01180ae84af 0x1a2057c28d0be9) (w 0xfbc32b406982ca 0xd4e1a9865a8677 0x151228ac3ef0c89 0xfac326452387c2)) (q (w 0xd4e1f783528a5f 0x18e228ac3e30a29 0x4140c6453d869a 0x19c245418d87de) (w 0xc8c267454589be 0xd2c1a384ca8a93 0x107e20f83308a9b 0x942c783710975)))) (q (q (q (w 0xa25dc28f0326 0x10f42ee454f802a 0xd840aa85508abf 0x14dc19985e68adf) (w 0x18c2199c1f706be 0x174001430f861e 0x89c15a405580aa 0x162e15085bb06de)) (q (w 0x16ec113829706c5 0x1bc15343638542 0x14fc26c406f84f6 0xd3430184cc84f7) (w 0x7bc04a44cd868e 0x13322cac53f099e 0x12a424f84cd82c2 0x9ec3138595069a))) (q (q (w 0x9ee0d881af035a 0x11fc23dc19f08f5 0x165613d81af093f 0x86a2ccc4cd0ba5) (w 0xbac2cc845f05b2 0x31415685bf07ea 0x6b41fa836d0b76 0x163c2df84de818b)) (q (w 0x165423381ad018a 0x107c2ae40c5835e 0xdc426984d70616 0x13340b081930b1e) (w 0x31424284ab098e 0x1232062c1af035a 0x31405c821b833e 0x1392062c1b104f6)))))) (q (q (q (q (q (w 0x163c1b884dd050e 0x58424481ad0326 0x31426584af0946 0x11ea062c1b1035e) (w 0x122c0d7847f0a7e 0xb660b084ba84f7 0x6b416c441f8966 0x12b40c9854a88f7)) (q (w 0xb541fa84210982 0x6bc23d80d50602 0xc060d781ad083e 0x2e4252853f0435) (w 0x128210dc1b10602 0x6b410d84ab05b2 0x31413d81b1035e 0x128c16c84ae8437))) (q (q (w 0x6b4062821b0912 0x1212062c1b1035e 0x10740ec801d00ea 0x3142e3848a80eb) (w 0x163c26f421b80ea 0x16ec26781ef04a2 0x1d406282a9035a 0x6b40b084bb0436)) (q (w 0x12ca10dc21b00ea 0xaa40d7821b0b76 0x139a10dc075018a 0x314154821b0b76) (w 0x16ec252421b80ea 0x31415481b10436 0x171c062421b80ea 0x31610d84d900ea)))) (q (q (q (w 0x3140d781a108fd 0x94621e85568437 0xee213dc1a10189 0x12a4078834d03de) (w 0x12bc0d48251091e 0x6bc03a821b04f6 0x6bc062851d018a 0x50c22480c2818b)) (q (w 0x14fc0a1c1db03ba 0x31403a82eb08ee 0x17a41d5421b88e6 0xae416a84270716) (w 0x50405f8555060e 0xa3c21e81db03ba 0x3c4231427b8476 0xd340f781a90772))) (q (q (w 0x64c0ac808a83df 0x3c40b7804b08d6 0x22c13d85028117 0x86c062807503de) (w 0x22e232847308c2 0x11b404580c502f1 0x11ac14384748117 0x163c16c837108de)) (q (w 0x119423381610326 0x11840d781b1035a 0x640dc40c580ea 0x30c22f844682b3) (w 0xab415981dd06de 0x31403a82eb0b76 0xbac0a140c388ee 0x30e06180c500ea))))) (q (q (q (q (w 0x30c230825100e9 0x12041ae82d6818b 0x13f420285dd058e 0x4da0a1c43d06f6) (w 0xf54200823906e2 0x64c2da82d303fe 0x10f427e848106ba 0x2e20bcc3df06f6)) (q (w 0x10740d681790286 0x108c1c5844e8287 0x10f4165855f07e6 0x504045807506f6) (w 0x1d4062814303b6 0x1d606184610116 0x1da061c5f30651 0xb2427140c5809a))) (q (q (w 0x5e62f884a48287 0x13720d8c4ff0949 0x13412a40938126 0x2c605881d2809b) (w 0x1be12582e500dd 0x74e0ad815d0935 0x12ca0f7c3610afd 0x3c419041ff88b2)) (q (w 0x3d4091421b86e6 0x53e0b2814e84a3 0x1e213dc37d075d 0x102415340798182) (w 0xa1e1b985888183 0x88610e82210711 0x108a156c4430659 0xace1fa85b106c6)))) (q (q (q (w 0x8f41d642c9835e 0x10b409c836885a7 0xd7c2c083ce85af 0x7cc11142d98666) (w 0xb960e9816883e7 0x186126806104ed 0x9de1ab864706e1 0x64c1f880670a49)) (q (w 0xef2180c0250502 0x89c15a83190532 0x14ec1b682278822 0x159414cc3fb02ba) (w 0xd64092432182ba 0xdac31f4125804a 0x1d60628074865b 0xcce1fc82ab081d))) (q (q (w 0x13c21acc4350a81 0xa0412f42438486 0x3f41284363848a 0xdbe00c861a84a3) (w 0x15cc06586330a5d 0x54c21c853107d6 0x12c0b64389831e 0x32c040852c82db)) (q (w 0x57414c81688103 0x1be1f4806e8533 0x11d21dcc1530b6d 0x13cc23a434f869e) (w 0x8161978204879f 0x81a1cdc32f0735 0xc3423a4207865e 0xe561ca8474861b))))))) (q (q (q (q (q (q (w 0x11d219cc33908e9 0xcf423a433f867e 0x42e197810a867b 0x11d21aac35508e9) (w 0xfbc23a435186a2 0xd5e1ab847487df 0x11d21f6c3ed08e9 0x41423a43e787ce)) (q (w 0xe3e1c78474820b 0x11d21cbc39708e9 0x40c23a40ff81fe 0x103e2ba84748207) (w 0x11d220fc5c908e9 0x16b423a41f583ea 0x109e2a384748843 0x11d209bc32f026d))) (q (q (w 0xd4c23a403b8076 0x4260848474865f 0x11d21a9c51508e9 0x191c23a44438ca2) (w 0x260048474888f 0x11d2224c51308e9 0x150c23a433b8676 0x11663318474889f)) (q (w 0x11d222fc5ed08e9 0x63423a437186e2 0x11ee3028474831b 0x11d213bc27708e9) (w 0x7042184125824a 0x41419f44758732 0x14e219fc35707de 0x12240c361047a)))) (q (q (q (w 0x12160dc80670322 0x492246c0630069 0xdc2247c193020a 0x18c0c144bb8326) (w 0x6540f381570983 0xe260df838883cf 0x170a266c5c303d5 0x145a13bc277003e)) (q (w 0x232180c301040a 0xf421944d78196 0x170c2a880cb006e 0x3f4229818b0376) (w 0xa3416c4037832a 0x3740dd85c4807b 0x62e1e683db0196 0x10aa16cc3570679))) (q (q (w 0x95c13144e3872a 0x95e1f181f70bce 0xd2272c1950b5d 0xc4400144f18c32) (w 0x3c41a3858889e7 0x37425844fd86e6 0x3fe07f812481bb 0x1402092c35b04ad)) (q (w 0x59431d42578642 0x12c61b086168643 0x14b213bc277079d 0xf3e065810108aa) (w 0x147a22ac3bf0bf5 0x11a227fc1f7051a 0x74230847100f2 0x13960a984e4803b))))) (q (q (q (q (w 0x7621a843d0039 0x11c21c7c38f0af9 0x36c23842898512 0x10ee21d847081b7) (w 0x11c221ec43d08e1 0xa2c23842c38586 0x110622084708517 0x11c2177c2ef08e1)) (q (w 0x36423842cb8596 0x35606a847081b3 0x11c2162c2c508e1 0xb1c2384437886e) (w 0xb061608470858f 0x11c211cc23908e1 0xb7423842e185c2 0xb7e16f847085bb))) (q (q (w 0x11c2171c2e308e1 0x8ec23842f185e2 0xbee17d84708477 0x11c211fc23f08e1) (w 0xbdc23842fd85fa 0xbce179847085ef 0x11c217cc2f908e1 0xa0c238428f851e)) (q (w 0xa1614284708507 0x11c213ec27d08e1 0x38423842f585ea 0xade15b847081c3) (w 0x11c215cc2b908e1 0xb6c23842bb8576 0x33e067847085b7 0x11c2066c0cd08e1)))) (q (q (q (w 0x38c23840c98192 0x37e06f847081c7 0x11c2184c30908e1 0xc0c23842ff85fe) (w 0xc1618284708607 0xa52183c30708e1 0xbac148429585d6 0x7621f801c8523)) (q (w 0x372175c43908e9 0xd8427240dd832a 0x9de0ca827688e3 0xc221e7c195079d) (w 0x10aa23ac28f01c2 0x8ec1d744e585c2 0x148c1e6842a8a07 0xbfc11d837b073a))) (q (q (w 0x10417f45138586 0xc342b340418606 0x8fc2a9435186a2 0x8e416082fe8a2b) (w 0xa8c15283dc8a3b 0xa7614e829e8547 0xf442e8835d064d 0xf7c20084030c82)) (q (w 0x59e1e88166853f 0x80a152c1050891 0xf7622f81050b2e 0xd740a985a101ad) (w 0x156420b837b07a2 0xf4611c830881af 0x101428080750955 0x167c0b380ef053e)))))) (q (q (q (q (q (w 0x129c2ce8166853f 0x35e06b829f080a 0x5140ed82e30bc5 0x11420b3c4370282) (w 0x138a0f8c1f1089a 0xadc111429f87ce 0x7dc13f85790582 0x91c15b834084ff)) (q (w 0xf8c187832a8583 0xd0616382228657 0xfbc15244018572 0x105e1b08502854b) (w 0x1332226c23f0755 0xc1a271c23f05fa 0x8ec10b4503847e 0x147e06b85dc842f))) (q (q (w 0x33e06780e30069 0x752071c1450755 0x8ca0eac397072a 0xe92119c36102a6) (w 0xd2114c3270452 0x18c04340d981b2 0xcc61a583308a4b 0x113a298c1550755)) (q (w 0x106a197c32f00be 0xd2227c3e10586 0x17c028866100d2 0xd8411d821880d3) (w 0x115e22b84ec8433 0x1b2271c44109c5 0x1b61f885c306ca 0x146a1b2c35f0a6d)))) (q (q (q (w 0x3840f5451b8882 0x51c06545378882 0x14e60ad8176828f 0xba22a1c19b0965) (w 0x87411c8305017a 0xa2411d83088a8f 0xc0c11d82928a97 0xcb420d4555860a)) (q (w 0x158409e80b0865b 0x2c6215842f0b82 0x93c03a4557877e 0x13ac06b808a8abb) (w 0xa275c0c5049e 0x33401a455f8492 0x7c26640cd81be 0x15860c98121079e))) (q (q (w 0x136213bc33b04ed 0x58c32f42e785ce 0x4841e7817b010e 0x5660c9815902a6) (w 0x64001819300d1 0x14cc2968081010e 0x64c0ac8187079a 0x794299812d03ca)) (q (w 0xa4429b412d8326 0x7942c881e9025a 0xa096c1590326 0xd41d184330052) (w 0x484094810101fa 0x4b402f80630106 0x12c40c981e90102 0x1102014c19303d2))))) (q (q (q (q (w 0x10fc267412d8c56 0x69c2a2417b825a 0x61e0ec845702f6 0x9da0f4c0b509c1) (w 0x14fc28c412d825a 0xc076812b0922 0x1cc0c381e9025a 0x60c02f8063006a)) (q (w 0x14bc2e185c50796 0x4840128019003e 0x12f40f38123068a 0x4b613b81590326) (w 0x125429f835d09b9 0x4b400180ed0256 0x18c01a818703d2 0x17140c183cb00be))) (q (q (w 0x6400f852f0b86 0x12f40908345004a 0x64c03981e70246 0x222076c15904ee) (w 0x32c0c980dd091a 0x2c1d180168247 0x55c01a80030252 0x64c02f806300fa)) (q (w 0x40409180cb01fa 0x1372005c02901da 0x14c11784d304aa 0x171400183cb077e) (w 0x7c08b85c300da 0x824005808d000a 0x32c07e81590326 0x3b408081230096)))) (q (q (q (w 0x1b4264400b8052 0x1b60c98025003e 0xd410380230991 0x1b4046860700ce) (w 0x32c0ac82770326 0x2c01480ed0202 0x64c00283428017 0x40409180cb01fa)) (q (w 0x2a08bc02901da 0x4a41a28277016a 0x1f40c9806302ae 0x3b40808123022e) (w 0x51c1e7400b8052 0x5f42b980348053 0x78426040ed80c6 0x64c2b0811782ae))) (q (q (w 0x2c07641298016 0x1332076c1290202 0x2c0c9801f0226 0x3b42ed81290052) (w 0x64c014812901fa 0x7c2e181828017 0xa60058193021e 0x21c27180a50865)) (q (w 0x14b406581930052 0x21a052c5c302a2 0x21e0c9852d0196 0x133a076c52d09ad) (w 0x3dc248853f034e 0x2c1c484d10996 0x4a62ea828a8227 0x170c094816d01b9))))))))) (q (q (q (q (q (q (q (q (w 0x44c0018453035a 0x18bc254815d0642 0x2c08880ef0326 0x134410285170992) (w 0x12a206ec2770712 0x14fc267819d0a22 0x14c00180f30922 0x44e077804b0022)) (q (w 0x7ac0bd853f0a19 0x21c051817f0102 0x3741df83cd0226 0x64c265838909a2) (w 0x145c264800b0236 0x21a06ec277040a 0x372089c05f00a6 0x372094c00b01ea))) (q (q (w 0x44c094800301f2 0x23a06ec00b098e 0x11ba094c0e10516 0x9dc10285170c56) (w 0x5c11b820c8257 0xd140c981eb0b86 0x4b6005800d0236 0x51e21f821b09d9)) (q (w 0x28c22a83c70309 0x4b40c5808103c6 0x4ac2748499028e 0x4400a81110326) (w 0x2c07c838901ee 0x64c008812904ee 0x9da095c0dd0016 0x140c2e1412d8c56)))) (q (q (q (w 0x54607085370882 0x64c09680590251 0x14fc0d384de8253 0x3cc07a849509ba) (w 0x37400581290006 0x44c13b82050a2e 0x1ec11641298256 0x7ac1df83cd0102)) (q (w 0x64c0da862f0a66 0x2c07a81110236 0x1ec28084b480f7 0xe2424c84e9028e) (w 0x2c07780f301ea 0x4ac094800304ee 0x29203dc0dd0226 0x32c26d808d0c56))) (q (q (w 0x14b40c1856309a6 0x64c0b2805f0b2e 0x69c26c412984ee 0x13541c484db0a7e) (w 0xc07980f50926 0x138c219412b8016 0x38429b808f0b86 0x19c26d84d30c56)) (q (w 0x4400680870712 0x37403d81290256 0x44408d82770326 0x64c076407b8016) (w 0x1ee1b0807a81bb 0x181c00181570aa1 0x32c0c9828d042a 0xc0410381130a56))))) (q (q (q (q (w 0x44c00140ed84ee 0x44e0de84c08223 0x64c07281170aa1 0x14fc0bd40e58016) (w 0x124426584d1022f 0x10fc26f411b866e 0x138426e84950a7e 0x5f42b983890236)) (q (w 0x18c0ab8035024e 0x3e400880f7010e 0x64c18080ed0222 0x394295800b04ee) (w 0x3de240829081db 0x5c0be857305f6 0x55c01a8207024e 0x21c091806300ce))) (q (q (w 0x64c00a8011001a 0x14ac065800b04ee 0x21a00ac07b01da 0x54001805f00a2) (w 0x197a00ac07b01ca 0x14da03dc08701fa 0x3400b40cb81ee 0x5412780ca801b)) (q (w 0xd407e805f0a9e 0x9dc033820700c6 0x64c080807b02fa 0xa00bc00b021a) (w 0x17c09180118022 0x2c080807b01fa 0xa4411f4017802e 0xa42006c00d041e)))) (q (q (q (w 0x342e1853706c2 0x54127800b0006 0x64c0898157024e 0xba2006c081002e) (w 0x2ac1f28305053a 0x170c0bf8433034e 0x14dc27180a50882 0x3ac23883890522)) (q (w 0x93c00580e901ea 0x64c0898157002a 0x29203dc081002e 0x5412784710522) (w 0x64c02f80170306 0xc22006c07b001a 0xba414d85c3047e 0xe240a885370882))) (q (q (w 0x64c089815701c2 0x139a03dc00d002e 0x12c12981a70a92 0x23a040c0f501de) (w 0x3404080a581a6 0x2c13b801500f6 0x55c09383610326 0x5600b81930226)) (q (w 0x4400681930149 0x3406e805f002a 0x14d4008400d8016 0x19c1f88597010e) (w 0x2c0c98017001a 0x17c0038002801b 0x1e005800d0052 0x135426d81170925)))))) (q (q (q (q (q (w 0xc8c26e401189a6 0xe2c07783b700da 0x28c00880e7027e 0xdc1e68083077e) (w 0x44c01a8593023a 0x3a407980f5021e 0x7c2e181eb000e 0x1f4005811900fe)) (q (w 0x34012802900ce 0x3d42a6819304ee 0x2c0068025000e 0xc3c097400784ee) (w 0x188c0c183bf038e 0x4cc0aa814d00c6 0x3f407a844b04a2 0x1872005c19302c6))) (q (q (w 0x6bc0cc400d8032 0x934034401187fa 0x1c23440158326 0x165c0808014802f) (w 0x53c29a845a802b 0x64c0c1810107e2 0x172a014c46f00ce 0x41401a80bd040a)) (q (w 0x7c0dc84bd0202 0x64c0468005004a 0x16014846f00ce 0x2fc0d681dd002d) (w 0x11e2002c0050052 0x4d409080f90116 0x64c0398101039e 0x141408029002e)))) (q (q (q (w 0x64c212846f0032 0x14d4001846f00ce 0x11bc03383f10326 0x140c98014800b) (w 0xa3c10b400588de 0x29c1844015804a 0x37c00f8043011e 0xb7415c8304802f)) (q (w 0xa60a684b08033 0x5201bc23d0425 0x160c110401586c2 0xd401b80fa8087) (w 0xde1b08155071a 0x6f42e181570b65 0xb7c182405f831e 0xc1c161829280d3))) (q (q (w 0x33c0f5406d860a 0x91c29140738882 0xd9203dc2bd0806 0x10dc20f407f8622) (w 0x12c15482ac8103 0x1404282853b01de 0xbac06783048107 0x110420b40878872)) (q (w 0x4141aa805e8147 0xfdc1fc845080bf 0x29e00e851e814b 0xfec1f184f70105) (w 0x22e062808a8107 0xb0204cc0010131 0x9f412f40ab8512 0x91414a40cb848a))))) (q (q (q (q (w 0x396078832481bb 0x37613180dd04b9 0xb442cd80a7097d 0x118c0d381a1094e) (w 0x39c0d384b881cf 0x3a607a807e81cf 0x113a06cc0c901b1 0x69423140eb8ab2)) (q (w 0x3ce09a842c81db 0xea07bc5c1085d 0xc1a01dc3dd020a 0x10dc17f40fb819a) (w 0x241b841018476 0x88c16381428013 0x42e2a8810a821b 0x43e24380c509a5))) (q (q (w 0x118a088c0c50911 0x8ec23a41138352 0x46615d810c822f 0x46e1f082cd06b1) (w 0x18b207dc23b01f5 0x4761f082890586 0x1fa090c37f08c5 0x9242af82030c1e)) (q (w 0xb8414f407f848a 0xdf41144123886e 0x4ae11c85308253 0x4b601a81550899) (w 0x22097c59b08fd 0x2bc27f400980be 0x23a02fc3e307ae 0x1272022c08d008a)))) (q (q (q (w 0x68c231408d800a 0x4ce1f484e4815f 0x118a09ac1310355 0x534231413f833e) (w 0x51e1c184628287 0xb2015c02b08c5 0x514231402d8262 0x5361bc8462828b)) (q (w 0x118a0a7c16708c5 0xa423140e381c6 0x39e09880e68053 0x10a01bc131006d) (w 0x3423140438262 0x4c62af822c801b 0x11f2088c11109a9 0x15020a8c4a1018a))) (q (q (w 0x5661ef8387058e 0x49a0b3c35d061d 0x314263410b8216 0x46c11141278906) (w 0x29208dc41d062a 0xc22052c5f90c42 0x87411c851d0bde 0x4e12d80130402)) (q (w 0x7d20b6c3e304fd 0x15e4111820706fa 0x7dc10880ab02da 0xa2411d83e306b6) (w 0x5b6162825c8157 0xd740c7802700e5 0x8e413d417b82a6 0xe5c081844882fb))))))) (q (q (q (q (q (q (w 0x45e22081168207 0xe9a071c23901c5 0x1ca0bfc4410c6e 0xe2c1cb8423035a) (w 0x1ce1ab817f07ea 0x113a090c121084d 0xd1c1ca417f886a 0x61e27d84b28307)) (q (w 0x23c044801f0919 0x160403f401f819a 0x117c1a7830d06a6 0x14c124857a80ff) (w 0xf61f181f7007a 0x11a20c5c2a90bf9 0x11e418b824f0116 0x20611d80808333))) (q (q (w 0x139a0cec1570a6d 0x3cc2c2419f8c1a 0xb1c1d583d10b56 0xd620d1c43d0702) (w 0xb2c1ff85dd0126 0x4cc14f842b077e 0x14c2049c43d07fe 0xddc21e82e305e2)) (q (w 0x10b409c812c834b 0xd641e183bf06d2 0xffc1718377034a 0xe04095412d887a) (w 0xb8c21e812d0446 0xa3c087412b85ba 0xb7411181a3021f 0x8ec21e83ff0266)))) (q (q (q (w 0x4b40878100825b 0x10f41ff81330802 0x43e127823b03de 0x43c264812b0125) (w 0x24e21e83ff0266 0x10ac1df82cb0a81 0x43e1ff843d06ee 0xd41e183bf05ad)) (q (w 0x10f4178823f06b2 0x14c4171837707fe 0xddc1c8843d05c6 0x11b406284608257) (w 0xe44095810e825b 0x88c04d80c0821f 0xc1405883cd0b56 0xffc21e810f0802))) (q (q (w 0x4ae15c810c8183 0xe0411180d90031 0x304018843d021e 0xc408d846c8063) (w 0x432018c10f087a 0x118406f83050032 0x43c2068031018a 0x472018c0c1087a)) (q (w 0x4ec0cb809d0c3e 0xe7c21880b7006a 0x1174123839d0742 0x8fc17e855502fe) (w 0x10f41ff82f70bba 0xc411c810f0446 0x8e4087822300de 0xc411d820505ee))))) (q (q (q (q (w 0x1be1ff843d053e 0x88a04ec30b0661 0xfac07b40c1854e 0xefc1ce854081ef) (w 0x4361ff842f0862 0x15041b5834908e5 0xffc2ee829f077e 0x2dc060411b887a)) (q (w 0xe641ac8035078a 0x11b408d842b073a 0x1bc145846b021a 0x8fc11d82f701ee) (w 0xffc21e80310472 0xb542b64031821e 0xffc0bf846d0062 0xac0a2843280df))) (q (q (w 0x5740b4803501e2 0x88c04984ad0732 0x43c236806f09ba 0xbd416e82e305c2) (w 0xffc0bf85dd05e6 0x68421e803105de 0x17a41ff817f025a 0x88a015c03105ba)) (q (w 0xffc21e829f05ba 0x2c2018c381021e 0x10426a84cb0236 0xae428981010606) (w 0xffc21e822305ba 0xe041bd802b021e 0xc41b5857100df 0xc6037814701e2)))) (q (q (q (w 0xc0c020855706b1 0x10f416e82b900df 0x24e018802b07fe 0xac1ff843d00dd) (w 0x3cc1d5406f8062 0x24c11140b18732 0x2740934093821e 0xd410380230222)) (q (w 0xb841c58395019a 0x1bc0d180b10166 0x56411c85ab07a2 0xc40bf8093058e) (w 0x8e1ff843d0056 0xa4a015c14b0b99 0xc6043830905c2 0x4341df82e309e1))) (q (q (w 0x154c1ff843d06b2 0x1004037c023047e 0x43c1a04093821e 0x8c01580cf0032) (w 0x28a04ec093087a 0x21c01882e302ae 0x24c01580cf013a 0x8c1ff817f087a)) (q (w 0xeac21485728063 0x21c1718157006a 0x10f4011802b0062 0x43c21e80190682) (w 0x66011803101c2 0x103400c812b00dd 0xae20c8019821e 0x10f404385150219)))))) (q (q (q (q (q (w 0x1742011c02b0046 0x43c00c802305ba 0xf1c1ea841a8033 0x8ec1aa838e8047) (w 0x22c26a402b887a 0xa142774031897e 0x640cc406f819a 0x3ac018846d010f)) (q (w 0x11e421e821f06ee 0x21c01840938032 0x69c00c8479049e 0x32c04f83d0810f) (w 0x254257409d84fa 0x108c11a81af03da 0xeac036838b0142 0x8e4019814905d2))) (q (q (w 0x11e421e81130702 0x61405c406d8032 0x50408f811503b6 0xe6c06c83ab0a8e) (w 0xa2c08980e700da 0xfcc202809d0026 0x11b41f0844f07a6 0x16ac0118137010e)) (q (w 0x88c20083810472 0x69c21e854d0126 0xc2009c01908f2 0x4da011c4790332) (w 0x10f4111838106c2 0x4e009823b0032 0x8e00c802308d9 0x4c10f837701d6)))) (q (q (q (w 0x147a009c1a7087a 0x4e21e80130596 0xb0c200802b0185 0xdec186834f058e) (w 0x4c21e851f07be 0xeba015c1a70046 0x3ac11c801306ae 0x1b621e85e90056)) (q (w 0xe92043c5df08f1 0xc1416a808706ae 0xb0c07582390026 0x10f4015844f07e6) (w 0x39a009c0190bd2 0x4c05f811303be 0xac127806d0282 0xae306849c8027))) (q (q (w 0x12da036c08b08d9 0xc4236808b009a 0xc0a018c28308f2 0x92c153843d0136) (w 0x4c15c82db0806 0x13413e8030809b 0xae400c843d0a3e 0xa1413a40318026)) (q (w 0xfc4018846100ce 0xc600982db0496 0x4c15c851f0045 0x27c2a54023887a) (w 0x8c1f0807b0a4e 0x10f400982b90a3e 0x68431a84ae809b 0x1c4000811c80cf))))) (q (q (q (q (w 0xcfa000c28b0bae 0x134144820307b2 0x1a40ea40718062 0xd5c082833d073a) (w 0x6b40ee80bf0342 0xa24101821d01d6 0x10f400982b90062 0xb7c22e4069809a)) (q (w 0x91c10e80470002 0x1a40c640018516 0xc4026800100e2 0x4c21e82b90a3e) (w 0xa9c04880108003 0x4033831305aa 0xdac12382b90a3e 0x10f410e80eb028e))) (q (q (w 0x6423c80130806 0x12fc13484b68003 0xa241b581470002 0xae428f821d01d6) (w 0x8c026843d0026 0x147c01584be8003 0x3ac0a380010572 0x4c21e8023043a)) (q (w 0x14240d081d28023 0xae428f81730946 0x87407581470002 0x44009843d0046) (w 0x69c000c01908f2 0x12c16280ca8023 0x12412c82308027 0x1ac12282a3053a)))) (q (q (q (w 0x78411f83ae8033 0x4ec19e40238b86 0xadc12f402b872e 0x11e2018c2470516) (w 0x4c237404785c2 0x136236826f07c6 0x19e1b682270825 0xcd4091826d08dd)) (q (w 0x4fc25440698636 0xd1c0c1814f0102 0xad4112831f069a 0xfe423c8069082a) (w 0xfcc1d883b307ea 0x95c062816900ce 0x119a033c36d0c12 0x19c0ae8609027e))) (q (q (w 0x2ac235406780f2 0xd2c05a846e80d3 0x11aa034c01300d2 0x132038c46f066e) (w 0x11e42c585bb052e 0x80c06280690842 0x482026c0ab0026 0x9b419b83bb0a16)) (q (w 0x4c026846f08d6 0x10dc23c40138156 0x50c1ab800c809b 0x1a62df8004801b) (w 0xed4040c46102ee 0x11b415780c50826 0x5740628080810f 0x157423c408188da)))))))) (q (q (q (q (q (q (q (w 0x20429c826a8117 0x10bc0e484668123 0x22c04883eb003a 0x20416a846d09d6) (w 0x11da040c08708ee 0x9bc0024087810e 0x20423680c508c2 0x423b408184e6)) (q (w 0x19c000c1d900f2 0xb7423c406788e6 0xf8c00980768117 0x1e4062846d00ce) (w 0x99c10140018002 0xf2009c00508be 0xbcc2f5403d80be 0x17e1e683bf05e2))) (q (q (w 0x11b2033c0110985 0x3b424b407580ea 0x9e003802680ef 0x2a03cc1530145) (w 0x63c004400b86ba 0x24614780fa8013 0xea00fc193003d 0x1c0bd403b8026)) (q (w 0x8e0f280228127 0x11e200cc1650031 0xfac23c40958816 0x2761f484788137) (w 0x11e204fc40708f1 0xf9c23c40a18812 0x2c621a84788147 0x11e2059c43908f1)))) (q (q (q (w 0xe5423c40b58852 0x2fe1c884788173 0x11e2060c39908f1 0x74423c40c3837e) (w 0x3360e784788197 0x11e2067c1c108f1 0x73423c40d98386 0x3ae0e5847881cf)) (q (w 0x11e2076c43b08f1 0x10b423c40f385c6 0x3ee217847881ef 0xba2080c42b08f1) (w 0x10741cd410d883a 0x44620e81d6821f 0x4561c581c50171 0x17fa08dc0c101ed))) (q (q (w 0x32401a411d82aa 0x23a020c3030082 0x129a00dc01b00ae 0x44c02bc1a10b36) (w 0x47e02c816c8193 0xd8a090c2bf0a4d 0xd54169412380b2 0xaf41968582824f)) (q (w 0x27c111412b87c2 0x43c1d641338142 0x170c0dd81e1047e 0x12140548038821f) (w 0x8fc183829b021a 0x38406185c3037a 0x33c01a40398882 0x4423b40cf81b2))))) (q (q (q (q (w 0x27408041378a1e 0xbe41d44101808e 0x22209cc137074e 0x7ac05dc0bb0152) (w 0x3842208153032a 0xd740cf80768277 0xd409e83a70022 0x110407081eb047e)) (q (w 0x2d20a0c157026e 0xc1c1d5829b021a 0xe425240b5826e 0x7ac00880b50282) (w 0xe6070844102ae 0xeac09e80170069 0x6740ab8441026e 0x9c41e48118802f))) (q (q (w 0xc2c10283bd0482 0xe9c0af83fd06ae 0x33c0db813d0966 0x5c178823f006a) (w 0x54c0f5813700f2 0x12940708441032a 0x4ec00884e7000e 0x5c09d8038802f)) (q (w 0x90c26f4017832a 0x5c145828509b2 0x4dc03c84cf0552 0x44200bc01109ce) (w 0x33c0db813d0176 0xd7411f82f70a36 0x6540f580170772 0x110409b8153000e)))) (q (q (q (w 0x904262401781c2 0x14168805904be 0x1b414683e104e6 0xe400084608073) (w 0x148422c40398022 0x156c13181ed05ca 0x4230806d07a6 0x1ec22c82e4816b)) (q (w 0x106c1b585e90c6a 0x1641b18203016a 0x423083e105a2 0x1b408980f1003a) (w 0x7601c84730342 0x11da01cc1610975 0x166c03b401d803a 0x74261819b0966))) (q (q (w 0x2cc07b407789ce 0x404101407b8172 0x2e407b40b58672 0xa1407980d08177) (w 0x33c099807a81a3 0x26c07b40cf8146 0x8fc06740e18186 0x3b405c83ad0456)) (q (w 0x16e2086c15306ae 0x3b406d80c3031e 0x466079809081db 0x33a09dc13705fd) (w 0x2cc1aa81270456 0x254075811a819f 0x4f4073803481d7 0x4fc04c80ac81cf)))))) (q (q (q (q (q (w 0x3c10080f30116 0x1342a583d10606 0x47c02c82c501aa 0x3ac01a400f8516) (w 0xc0c11f80f300be 0x17e02683d10612 0x402019c0330231 0xbfa04cc09f017e)) (q (w 0x27e09b814d0116 0x534111806501c5 0x4041e980a104ea 0x2641428047013a) (w 0x26614c84a680cb 0x2861b980f10a79 0x3ea05fc10505b1 0x27404a810101ce))) (q (q (w 0xcc08e40e3808e 0x3ae11d80b901cf 0xa3c11d809f082d 0x1994236409f8286) (w 0x8ec09d841681e7 0x37e06f850281f7 0x2e401a820501a1 0x27c03280df0182)) (q (w 0x3cc0268285008e 0xd623680c508c2 0x2e4235823b01cd 0xdcc07886350a7a) (w 0x3aa032c473009a 0x1834252409f809a 0x45410180be818b 0x34610480bf8646)))) (q (q (q (w 0x5401982070885 0x13406884cf004a 0x194062819301e2 0x994254401588e6) (w 0x3ec0a480908067 0x13406f80e30066 0xa1402384730142 0x140624033802a)) (q (w 0x11cc00a803304ce 0x44096803508da 0x4d2007c00f002b 0x354162854b00be) (w 0x3c02680150516 0x44234800108c2 0xdcc31a810c801f 0x560078473015e))) (q (q (w 0xa1403780a90081 0x129430680ae8067 0x3b4239800f002a 0x2ea007c011001e) (w 0x15442a740158146 0x12c4305818b006b 0x106146802506c2 0xccc2288445009d)) (q (w 0x10441da816b0562 0x11e127841506da 0x5ba02fc4f5093d 0x1114105804f063a) (w 0x11c1278065814a 0xfdc0f8831e808f 0x104415882ab0762 0xa2037c24f082a))))) (q (q (q (q (w 0x4fc24d84a90326 0x13e027816e8123 0x9cc2358335091d 0x111402780ef0632) (w 0x1bc127804f814a 0x11e0438461008e 0xed40b480ef0121 0x1be2d484f50822)) (q (w 0x11aa048c13f0935 0x15ac04881930082 0xc6c2d281690a02 0x1061a6814300de) (w 0x17c18d8501093d 0x11cc04380470082 0x11a40008477001e 0x160c11140418226))) (q (q (w 0x11cc3048476808f 0x4840f9405f8082 0x392037c059051a 0x7b4037846b069a) (w 0xdac1c08377008e 0x163402080b10836 0xf84168805908e6 0x3e02f800f0102)) (q (w 0x3f40b186230add 0x540658442808f 0x32c06680368123 0x149401b40a18082) (w 0x28407b80c10c22 0x11c32f8091040e 0x2c42c68041004a 0xde0c9809b00be)))) (q (q (q (w 0x99c01b80bf096d 0x3c4306849d011a 0x11b42398041001e 0x12dc1a6812a806f) (w 0x17a41bb804300de 0x3c42c680b10836 0xb44020805908e6 0x3c02f803707c2)) (q (w 0x684000812e801f 0x3c239805f0082 0x10402b8472801f 0x42a007c00f00be) (w 0x2cc1b081eb0ad2 0x69c007403782a6 0x13f42cd85428083 0x10e00784730082))) (q (q (w 0x11aa023c0070941 0x1ec06c8157019e 0x8aa02bc0b90146 0xd3402b813302a6) (w 0x15e05c80b3068a 0x2e405980e104e5 0x25414384b280bf 0x3c402b859b00be)) (q (w 0x10400784730086 0x130a007c00f015e 0x3c239801d0192 0x1040d380768083) (w 0x14fc2394041801e 0x3a020c00f0082 0x6cc0c340438542 0x44c26140578966))))))) (q (q (q (q (q (q (w 0x3c03680af0082 0x161c007405f8082 0x104057405f80be 0x3c00e806700df) (w 0x11cc000809880cf 0x104127813f08c2 0x11aa033c06f00ce 0x4c203bc4730c52)) (q (w 0x424223818900fa 0x11ec082800d081e 0x80c03b835707de 0x64c020828b0286) (w 0x16033800504ce 0xa430580350431 0x64c0028361004a 0x19c14580410286))) (q (q (w 0x360378468800b 0x34007817308c9 0x1b40064005800a 0x17c002c00f000a) (w 0x742614029849e 0x1bc021801d801e 0x6b401c8466806b 0x3e00782c90566)) (q (w 0x42308065009d 0x1623980050052 0x11840028347001d 0x9cc239800d0002) (w 0x44c01a806f003a 0x63c01d40058082 0x372004c0050012 0x12006c00507c6)))) (q (q (q (w 0xd7c002400f87c6 0xa60fb8004803b 0x1201ac35d0009 0xc9c00240398652) (w 0x1060fe80048077 0x12021c1fb0009 0x3e4002404f86fa 0x19607a800480bf)) (q (w 0x12033c3750009 0xe14002406d8c1e 0x1de2bb800480df 0x1203dc6410009) (w 0x944002407d8a52 0x2461868004811b 0x1204ac4270009 0xdbc002409988be))) (q (q (w 0x28619780048137 0x12052c1250009 0xa9400240a98656 0x2ee09480048163) (w 0x1205fc0d70009 0xd4400240838106 0x31607480048183 0x12005c00b0009)) (q (w 0x24c00240a7814e 0x3260be80048127 0x1201ec03d0009 0x1fc00240cb8206) (w 0x3360b3800480ff 0x12009c0130009 0x13cc00240ab8156 0xa841b58094800b))))) (q (q (q (q (w 0x6403d4095801e 0x10402e800c8033 0x2600484c2801b 0x30401d80190405) (w 0x18dc1f7800f0122 0x26403f806d06ce 0x240588357012a 0x1184139800f0002)) (q (w 0x2405f807e8013 0x2e4058400984e6 0x4a004c00904e6 0x261398009007a) (w 0xee0d38019810e 0x20424e85cf0301 0x66004803b0032 0x8ac09985070029))) (q (q (w 0xd5c05c80b302a6 0x56232801902b6 0x54004808108d1 0xa840ba84b2802b) (w 0x660ad807906d6 0x6c001806501fd 0x6541478025008a 0x159423e403b81b6)) (q (w 0x66c0e980190942 0x6600480150076 0x6401dc07508d1 0x159423040198012) (w 0x11b40a8815b0083 0x11b2022c09f0012 0x1060e980090082 0x6600a80190089)))) (q (q (q (w 0xca020c19b0081 0xfb40658111017a 0x54c0ca80728067 0x144042803e808b) (w 0x2dc0168303015a 0xac088802f017a 0x32404d80330406 0x11040a9801703d6)) (q (w 0x2bc0ca80db06ae 0x540cd8041008a 0x5e004803b0032 0x24405c804d0169) (w 0x2ec099402b8146 0xf0404880b9009a 0xd5c00c80170056 0x5600a8011002a))) (q (q (w 0x282004c0090259 0x540048013004a 0x98c02f855e8013 0x314014800f014a) (w 0x20c0cd84668027 0x1bc03b40158052 0x1540098643057e 0x4e23680c5002a)) (q (w 0x562f083b502ed 0x118200bc1ff0915 0x4c00b801304f2 0x173c01b40138336) (w 0x65401284a10956 0x66c00480d3007a 0x41c2e18184802f 0x157c03180210c96)))))) (q (q (q (q (q (w 0x6c044808f07b6 0xa3402c857b08aa 0x644023800f0052 0x5e069801702e2) (w 0x15a00ac0070029 0x129406980370336 0x540048025032a 0x4c0038013002e)) (q (w 0x19c08781ea8027 0x7403c844102a6 0x22a00ac009031e 0x13c18282230542) (w 0x11041b5813700ce 0x4c06d80790476 0x22c00a8178802f 0x136409b806f060a))) (q (q (w 0x2ac11d844100f2 0x4c00b848b01b6 0x110415d8232802b 0x4c00a81170476) (w 0x25c0244013834e 0x6e4001806b0446 0x3c00684f90086 0x14ec167400d848a)) (q (w 0x3bc066800d0552 0x57428281690096 0x66c2378467001e 0x54c235862b011a) (w 0x4c003818f006a 0x69c236800904e6 0x31a003c1a703f2 0xd40a981eb004e)))) (q (q (q (w 0x30c0598013031e 0x2a2003c273000e 0x19c011400d80ca 0x4c0498009021e) (w 0x1c01a82730882 0x1c07682728027 0x118400084690026 0x1e16880a68003)) (q (w 0x16ec154812305d9 0xa009c001001e 0x1840908005001a 0x274122828100fa) (w 0x401e8205001e 0xf401a80710012 0x16400980010012 0xe00384770002))) (q (q (w 0x334054807b0bc9 0xc00780310516 0x4e2003c0350002 0x129400f81490726) (w 0xaa403d85a50b7a 0x17c2af825f04c2 0xd400380ef00ca 0xc00780310516)) (q (w 0x1e00180110002 0x5bc1b580ef0071 0x3c0b583b50822 0x14c02d80050096) (w 0x160008035000e 0x14173800b0361 0x1c029804b049e 0x11b400180110002))))) (w 0xc03480008007 0x4e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2474353 : (runProg 5 (evenMask 217) (s2474353,get4 s2474353 0) p2474353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h26 h28 h44 h56 h58 h59 h60 h64 h84 h94
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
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
  have u78 := (R (R u3 Z3897 3) u14 14)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u120 := (R (R u3 Z3931 3) u56 56)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474353 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z1761 u97 97),(R u121 Z3136 121),(R u65 Z21 65)⟩,⟨Z579,Z2253,Z3945,Z579⟩,⟨(R u84 Z948 84),Z2483,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1387,(R u120 Z2793 120),Z1387,Z1387⟩⟩,⟨⟨Z185,(R u101 Z1901 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z185⟩,⟨(R u94 (R u78 Z692 78) 94),(R u101 Z2317 101),Z4041,(R u94 (R u78 Z692 78) 94)⟩,⟨(R u84 Z1017 84),(R (R Z2563 u58 58) u178 178),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R u120 Z2901 120),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩⟩,⟨⟨(R u71 Z369 71),Z2064,(R u120 Z3310 120),(R u71 Z369 71)⟩,⟨Z777,Z2366,Z4074,Z777⟩,⟨Z1182,Z2645,Z1182,Z1182⟩,⟨Z1588,(R u121 Z2931 121),Z1588,Z1588⟩⟩,⟨⟨Z523,Z2167,(R u3 Z3895 3),Z523⟩,⟨Z803,Z2414,Z4146,Z803⟩,⟨(R u121 Z1274 121),(R u120 (R u84 Z2692 84) 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u94 Z1634 94),(R u121 Z2978 121),(R u94 Z1634 94),(R u94 Z1634 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1818,(R u121 Z3143 121),(R u65 Z65 65)⟩,⟨Z595,Z2260,Z3954,Z595⟩,⟨Z958,Z2487,Z958,Z958⟩,⟨Z1391,Z2804,Z1391,Z1391⟩⟩,⟨⟨(R u78 Z284 78),(R u101 Z1932 101),Z3257,(R u78 Z284 78)⟩,⟨(R u94 (R u78 Z697 78) 94),Z2329,Z4053,(R u94 (R u78 Z697 78) 94)⟩,⟨(R u84 Z1022 84),Z2589,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u94 (R u78 Z1546 78) 94),(R u120 Z2908 120),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩⟩,⟨⟨Z436,(R u121 Z2100 121),Z3472,Z436⟩,⟨(R u78 Z788 78),(R u78 Z2370 78),Z4106,(R u78 Z788 78)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2650,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1592,(R u121 Z2935 121),Z1592,Z1592⟩⟩,⟨⟨Z531,(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),(R u3 Z3909 3),Z531⟩,⟨(R u65 Z845 65),(R Z2434 u103 103),Z4157,(R u65 Z845 65)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2748,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u94 Z1647 94),(R u121 Z3037 121),(R u94 Z1647 94),(R u94 Z1647 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1865,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u65 Z69 65)⟩,⟨Z599,(R Z2270 u124 124),Z4005,Z599⟩,⟨(R u84 Z1000 84),(R u121 Z2523 121),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1426,(R u120 Z2834 120),Z1426,Z1426⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1938 101),Z3261,(R u71 Z321 71)⟩,⟨(R u71 Z739 71),Z2343,Z4060,(R u71 Z739 71)⟩,⟨Z1076,(R (R (R Z2615 u35 35) u59 59) u179 179),Z1076,Z1076⟩,⟨Z1560,(R u57 Z2923 57),Z1560,Z1560⟩⟩,⟨⟨(R u78 Z467 78),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3665,(R u78 Z467 78)⟩,⟨(R u78 Z795 78),(R u78 Z2374 78),Z4113,(R u78 Z795 78)⟩,⟨(R u84 Z1225 84),Z2676,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1598,(R u121 Z2939 121),Z1598,Z1598⟩⟩,⟨⟨(R Z541 u67 67),Z2217,(R u3 Z3925 3),(R Z541 u67 67)⟩,⟨(R u26 Z882 26),Z2463,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1341,Z2770,Z1341,Z1341⟩,⟨(R (R Z1734 u2 2) u33 33),(R u121 Z3041 121),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z1870,(R u94 Z3204 94),(R u84 Z181 84)⟩,⟨(R Z651 u69 69),(R u37 Z2281 37),Z4016,(R Z651 u69 69)⟩,⟨(R u84 Z1008 84),Z2548,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u120 Z2841 120),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨(R u71 Z365 71),(R u120 Z2051 120),(R u120 Z3299 120),(R u71 Z365 71)⟩,⟨(R u71 Z746 71),Z2358,Z4070,(R u71 Z746 71)⟩,⟨(R u71 Z1169 71),Z2641,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1582,(R u57 Z2927 57),Z1582,Z1582⟩⟩,⟨⟨(R u78 Z479 78),Z2158,Z3820,(R u78 Z479 78)⟩,⟨(R u78 Z799 78),(R (R Z2404 u15 15) u39 39),Z4138,(R u78 Z799 78)⟩,⟨Z1235,(R u84 Z2683 84),Z1235,Z1235⟩,⟨Z1606,(R u121 Z2943 121),Z1606,Z1606⟩⟩,⟨⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z2221,(R u3 Z3937 3),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z906 84),Z2475,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),(R u120 Z2783 120),(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155)⟩,⟨Z1753,(R u57 Z3111 57),Z1753,Z1753⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z3137 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z581,Z2254,Z3948,Z581⟩,⟨(R u84 Z950 84),Z2484,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1388,(R u120 Z2794 120),Z1388,Z1388⟩⟩,⟨⟨(R u84 Z186 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u84 Z186 84)⟩,⟨(R u94 (R u78 Z694 78) 94),(R u101 Z2320 101),Z4044,(R u94 (R u78 Z694 78) 94)⟩,⟨(R u84 Z1018 84),(R (R Z2565 u58 58) u178 178),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R u120 Z2902 120),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩⟩,⟨⟨Z386,(R u57 Z2067 57),Z3324,Z386⟩,⟨(R (R (R Z780 u8 8) u14 14) u15 15),Z2367,Z4077,(R (R (R Z780 u8 8) u14 14) u15 15)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z2646,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨Z1589,(R u121 Z2932 121),Z1589,Z1589⟩⟩,⟨⟨Z525,Z2168,(R u3 Z3901 3),Z525⟩,⟨Z804,Z2418,Z4151,Z804⟩,⟨(R u121 Z1276 121),(R u37 Z2703 37),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u94 Z1635 94),(R u121 Z2980 121),(R u94 Z1635 94),(R u94 Z1635 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R u121 Z3144 121),(R u65 Z66 65)⟩,⟨Z596,Z2262,Z3958,Z596⟩,⟨(R Z969 u67 67),(R u57 Z2490 57),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1392,Z2806,Z1392,Z1392⟩⟩,⟨⟨Z289,(R u101 Z1934 101),Z3258,Z289⟩,⟨(R u94 (R u78 Z698 78) 94),Z2332,Z4056,(R u94 (R u78 Z698 78) 94)⟩,⟨Z1050,Z2591,Z1050,Z1050⟩,⟨(R u94 (R Z1548 u90 90) 94),(R u120 Z2909 120),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩⟩,⟨⟨Z440,(R u121 Z2102 121),Z3548,Z440⟩,⟨Z790,(R u78 Z2371 78),Z4108,Z790⟩,⟨(R u120 Z1217 120),(R u60 Z2655 60),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1594,(R u121 Z2936 121),Z1594,Z1594⟩⟩,⟨⟨Z535,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u3 Z3915 3),Z535⟩,⟨(R u65 Z847 65),Z2435,Z4161,(R u65 Z847 65)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2753,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1657,(R u121 Z3038 121),Z1657,Z1657⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1867,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u65 Z70 65)⟩,⟨(R u78 Z626 78),(R Z2273 u124 124),Z4008,(R u78 Z626 78)⟩,⟨(R u84 Z1002 84),(R u121 Z2529 121),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u84 Z1428 84),(R u120 Z2836 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z1939 101),Z3262,(R u71 Z330 71)⟩,⟨(R u71 Z740 71),Z2346,Z4063,(R u71 Z740 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z2616 u19 19) u59 59) u179 179),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1566,(R u57 Z2924 57),Z1566,Z1566⟩⟩,⟨⟨Z470,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3666,Z470⟩,⟨(R u78 Z796 78),(R u78 Z2375 78),Z4132,(R u78 Z796 78)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u84 Z2677 84),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1600,(R u121 Z2940 121),Z1600,Z1600⟩⟩,⟨⟨Z546,Z2218,(R u3 Z3927 3),Z546⟩,⟨(R u84 Z891 84),Z2466,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),Z2771,(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155)⟩,⟨Z1749,Z3105,Z1749,Z1749⟩⟩⟩,⟨⟨⟨Z182,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3205,Z182⟩,⟨(R u94 (R u78 Z681 78) 94),(R u101 Z2304 101),Z4034,(R u94 (R u78 Z681 78) 94)⟩,⟨(R u84 Z1009 84),Z2554,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R Z2858 u103 103),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u120 Z2054 120),Z3300,(R u71 Z366 71)⟩,⟨(R u71 Z748 71),(R u78 Z2359 78),Z4071,(R u71 Z748 71)⟩,⟨(R u71 Z1172 71),Z2642,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1584,(R u57 Z2928 57),Z1584,Z1584⟩⟩,⟨⟨Z481,Z2164,Z3823,Z481⟩,⟨(R u78 Z800 78),Z2409,Z4139,(R u78 Z800 78)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u120 Z2685 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2944 121),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z573,Z2222,Z3941,Z573⟩,⟨(R Z915 u90 90),Z2478,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1381,(R u120 Z2790 120),Z1381,Z1381⟩,⟨Z1755,(R u57 Z3112 57),Z1755,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z3138 121),(R u65 Z63 65)⟩,⟨Z587,Z2256,Z3951,Z587⟩,⟨(R u84 Z952 84),Z2485,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1389,(R u120 Z2795 120),Z1389,Z1389⟩⟩,⟨⟨(R u84 Z187 84),(R u37 Z1910 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u84 Z187 84)⟩,⟨(R u94 (R u78 Z695 78) 94),(R u101 Z2322 101),Z4048,(R u94 (R u78 Z695 78) 94)⟩,⟨(R u84 Z1020 84),(R (R Z2567 u58 58) u178 178),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u94 Z1541 94),(R u120 Z2906 120),(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z2093 121),Z3415,(R u65 Z415 65)⟩,⟨(R u78 Z785 78),(R u78 Z2368 78),Z4078,(R u78 Z785 78)⟩,⟨(R u120 Z1212 120),Z2647,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1590,(R u121 Z2933 121),Z1590,Z1590⟩⟩,⟨⟨Z526,Z2169,(R u3 Z3905 3),Z526⟩,⟨(R u65 Z840 65),Z2420,Z4153,(R u65 Z840 65)⟩,⟨(R u121 Z1277 121),(R u101 Z2729 101),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u94 Z1636 94),(R (R Z2998 u90 90) u124 124),(R u94 Z1636 94),(R u94 Z1636 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),Z3158,(R u65 Z67 65)⟩,⟨Z597,Z2264,Z4000,Z597⟩,⟨(R u84 Z997 84),(R u121 Z2516 121),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1393,(R (R (R Z2829 u23 23) u39 39) u56 56),Z1393,Z1393⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1936 101),Z3259,(R Z296 u69 69)⟩,⟨(R u78 Z700 78),Z2335,Z4057,(R u78 Z700 78)⟩,⟨Z1067,Z2592,Z1067,Z1067⟩,⟨Z1553,(R u120 Z2910 120),Z1553,Z1553⟩⟩,⟨⟨(R u26 Z456 26),(R u121 Z2106 121),Z3635,(R u26 Z456 26)⟩,⟨Z791,Z2372,Z4109,Z791⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u60 Z2661 60),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1595,(R u121 Z2937 121),Z1595,Z1595⟩⟩,⟨⟨Z538,(R (R (R (R (R Z2194 u11 11) u35 35) u44 44) u59 59) u171 171),(R u3 Z3921 3),Z538⟩,⟨Z859,Z2439,Z4167,Z859⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2758,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩,⟨Z1712,(R u121 Z3039 121),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1868,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u65 Z71 65)⟩,⟨(R u78 Z631 78),(R Z2274 u124 124),Z4009,(R u78 Z631 78)⟩,⟨(R u84 Z1003 84),(R u121 Z2532 121),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u84 Z1437 84),(R u120 Z2837 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1957,(R u120 Z3292 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z742 71),(R Z2351 u14 14),Z4064,(R u71 Z742 71)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z2618 u19 19) u35 35) u59 59) u179 179),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1580,(R u57 Z2925 57),Z1580,Z1580⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3746,(R u78 Z473 78)⟩,⟨(R u78 Z797 78),Z2382,Z4134,(R u78 Z797 78)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2679 120),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1603,(R u121 Z2941 121),Z1603,Z1603⟩⟩,⟨⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z2219,(R u3 Z3929 3),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z894 84),Z2468,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u120 Z2780 120),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩,⟨Z1750,(R u57 Z3106 57),Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u101 Z1891 101),Z3211,(R u84 Z183 84)⟩,⟨(R u94 (R u78 Z684 78) 94),(R u101 Z2313 101),Z4035,(R u94 (R u78 Z684 78) 94)⟩,⟨(R u84 Z1012 84),Z2560,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u94 Z1530 94),(R u120 Z2888 120),(R u94 Z1530 94),(R u94 Z1530 94)⟩⟩,⟨⟨(R u71 Z367 71),(R u120 Z2056 120),(R u120 Z3304 120),(R u71 Z367 71)⟩,⟨(R u71 Z751 71),Z2361,Z4072,(R u71 Z751 71)⟩,⟨(R u71 Z1175 71),Z2643,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1585,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1585,Z1585⟩⟩,⟨⟨(R u78 Z484 78),Z2165,Z3854,(R u78 Z484 78)⟩,⟨Z801,Z2411,Z4141,Z801⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u120 (R u84 Z2686 84) 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2945 121),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z574,Z2250,Z3943,Z574⟩,⟨(R u84 Z945 84),Z2479,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1384,(R u120 Z2791 120),Z1384,Z1384⟩,⟨Z1758,(R u57 Z3118 57),Z1758,Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3142 121),(R u65 Z64 65)⟩,⟨Z593,Z2258,Z3952,Z593⟩,⟨Z954,Z2486,Z954,Z954⟩,⟨Z1390,Z2796,Z1390,Z1390⟩⟩,⟨⟨(R Z189 u67 67),(R u37 Z1913 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z189 u67 67)⟩,⟨(R u78 Z696 78),Z2325,Z4050,(R u78 Z696 78)⟩,⟨(R u84 Z1021 84),Z2588,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R u120 Z2907 120),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z2096 121),Z3470,(R u65 Z424 65)⟩,⟨(R u78 Z787 78),Z2369,Z4105,(R u78 Z787 78)⟩,⟨(R u84 Z1213 84),(R u60 Z2649 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1591,(R u121 Z2934 121),Z1591,Z1591⟩⟩,⟨⟨Z529,Z2170,(R u3 Z3907 3),Z529⟩,⟨(R u65 Z843 65),(R Z2432 u103 103),Z4156,(R u65 Z843 65)⟩,⟨(R u121 Z1279 121),(R u101 Z2740 101),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1641,(R u121 Z3036 121),Z1641,Z1641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1861,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z68 65)⟩,⟨Z598,Z2267,Z4001,Z598⟩,⟨(R u84 Z999 84),(R u121 Z2519 121),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u84 Z1425 84),(R u120 Z2833 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1937 101),Z3260,(R u71 Z320 71)⟩,⟨(R u71 Z736 71),Z2341,Z4059,(R u71 Z736 71)⟩,⟨(R Z1073 u69 69),Z2594,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1557,(R u120 Z2911 120),Z1557,Z1557⟩⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u14 14),Z2117,Z3663,(R (R (R Z462 u2 2) u9 9) u14 14)⟩,⟨Z794,(R u78 Z2373 78),Z4112,Z794⟩,⟨(R u120 Z1224 120),(R u120 Z2674 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1597,(R u121 Z2938 121),Z1597,Z1597⟩⟩,⟨⟨(R Z540 u67 67),(R (R (R (R (R Z2195 u11 11) u35 35) u44 44) u59 59) u171 171),(R u3 Z3923 3),(R Z540 u67 67)⟩,⟨Z864,Z2462,Z864,Z864⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2762,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1726,(R u121 Z3040 121),Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z1869,(R u94 Z3188 94),(R u84 Z179 84)⟩,⟨(R u78 Z632 78),(R u37 Z2278 37),Z4015,(R u78 Z632 78)⟩,⟨(R u84 Z1006 84),Z2541,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1443 u90 90) u124 124),(R u120 Z2839 120),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩⟩,⟨⟨(R u71 Z361 71),Z2011,(R u120 Z3298 120),(R u71 Z361 71)⟩,⟨(R u71 Z745 71),Z2356,Z4067,(R u71 Z745 71)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z2619 u19 19) u35 35) u59 59) u179 179),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1581,(R u57 Z2926 57),Z1581,Z1581⟩⟩,⟨⟨(R u78 Z477 78),Z2145,Z3752,(R u78 Z477 78)⟩,⟨(R u78 Z798 78),Z2388,Z4135,(R u78 Z798 78)⟩,⟨(R u120 Z1228 120),(R u120 (R u84 Z2680 84) 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1605,(R u121 Z2942 121),Z1605,Z1605⟩⟩,⟨⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z2220,(R u3 Z3935 3),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z902 84),Z2472,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R u120 Z2781 120),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155)⟩,⟨Z1752,(R u57 Z3110 57),Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u101 Z1892 101),Z3231,(R u84 Z184 84)⟩,⟨(R u94 (R u78 Z690 78) 94),(R u101 Z2316 101),Z4038,(R u94 (R u78 Z690 78) 94)⟩,⟨(R u84 Z1014 84),(R (R Z2562 u58 58) u178 178),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R u120 Z2897 120),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩⟩,⟨⟨(R u71 Z368 71),(R u120 Z2057 120),(R u120 Z3305 120),(R u71 Z368 71)⟩,⟨Z758,(R u78 Z2362 78),Z4073,Z758⟩,⟨Z1177,Z2644,Z1177,Z1177⟩,⟨Z1586,(R u121 Z2930 121),Z1586,Z1586⟩⟩,⟨⟨Z522,Z2166,Z3868,Z522⟩,⟨Z802,Z2412,Z4145,Z802⟩,⟨(R u57 Z1248 57),(R u84 Z2689 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2977 121),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z577,Z2251,Z3944,Z577⟩,⟨(R u84 Z947 84),Z2482,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1386,(R u120 Z2792 120),Z1386,Z1386⟩,⟨(R Z1760 u97 97),(R u121 Z3132 121),(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2474353 ok2474353)
