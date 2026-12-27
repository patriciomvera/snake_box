import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478369 : Store4 := (node (node (node (node (node (node (lf 1161964988953313284) (lf 117659824472116) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 16040468655) (lf 6107619411) (lf 8523800679)) (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 12416622745) (lf 123709622395033) (lf 3195139)) (node (lf 120409073901723) (lf 12953575611) (lf 134706081079493) (lf 3342667)) (node (lf 55528894341157) (lf 57729259970569) (lf 16980484269) (lf 11543085063))) (node (node (node (lf 9740205138888510980100) (lf 138550948364346) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751766673) (lf 134704738771093) (lf 8523833403)) (node (lf 117110136316053) (lf 35738222026805) (lf 68725718556749) (lf 3326217)) (node (lf 846763051944411276) (lf 9371810785588751483038) (lf 1071984270166999238) (lf 3539287)) (node (lf 11879620745) (lf 647245) (lf 140203773485287) (lf 105563317338136))) (node (node (node (lf 112161730035853) (lf 14362001475) (lf 112161730035853) (lf 112161730035853)) (lf 11363464596172608667668) (lf 8191327264458147414166) (lf 68726792364093)) (node (lf 18143619768341) (lf 68723570810925) (lf 8265145767599913156766) (lf 3211559)) (node (lf 12819095703) (lf 565315) (lf 1908965) (lf 3506535)) (node (lf 129204361732267) (lf 7315628109) (lf 974947) (lf 10469531676))) (node (node (node (lf 5436088337) (lf 15033172047) (lf 5436088337) (lf 5436088337)) (lf 135252682408086) (lf 5973385289) (lf 140203773386943)) (node (lf 88520954912905) (lf 106115557073053) (lf 7181475939) (lf 3350935)) (node (lf 123705863938201) (lf 125908377247941) (lf 68726792478821) (lf 3449251)) (node (lf 130304812884133) (lf 1712209) (lf 2023635) (lf 11543371820)))) (node (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (lf 1071961176731410602) (lf 14698602707) (lf 17114783959)) (node (node (lf 15944596496389) (lf 125359358771296) (lf 15944596496389) (lf 15944596496389)) (lf 94905178124558541550665754) (lf 1794139) (lf 3293443)) (node (lf 1286173) (lf 12953575599) (lf 8707908163813707907236) (lf 3342673)) (node (lf 1315106069726666756) (lf 99135754527527676485861384) (lf 139104127393965) (lf 13422362631))) (node (node (node (lf 13490135177) (lf 12885549120) (lf 13490135177) (lf 13490135177)) (lf 1581233) (lf 9002984002601856041108) (lf 16980599019)) (node (lf 116560313385109) (lf 33539064504365) (lf 1826911) (lf 3244303)) (node (lf 4228112411) (lf 4362592289) (lf 1908841) (lf 3318163)) (node (lf 15637880969) (lf 12175328519692063703106) (lf 16040960233) (lf 13892780056))) (node (node (node (lf 9961593105864873607174) (lf 17046683715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 134702859460773) (lf 9076798001593970114710) (lf 139105000128748)) (node (lf 18143619751945) (lf 106115557187757) (lf 6510338081) (lf 3457325)) (node (lf 18144022470681) (lf 1613893) (lf 7449976939) (lf 3244399)) (node (lf 1417261) (lf 15906480325) (lf 1007699) (lf 116558702215196))) (node (node (node (lf 10805715081) (lf 15436734566) (lf 10805715081) (lf 10805715081)) (lf 4362543157) (lf 53332287234073) (lf 1148555359906676926)) (node (lf 6789122479188201341064) (lf 139100905971885) (lf 1876195) (lf 3547567)) (node (lf 106113677861009) (lf 125358554316997) (lf 68726792429613) (lf 3187075)) (node (lf 8707655931444491223180) (lf 15101206733) (lf 1126035163149254866) (lf 123156845821996)))) (node (node (node (node (lf 73735) (lf 109963645616186) (lf 73735) (lf 73735)) (lf 11879702701) (lf 48933972254741) (lf 2023639)) (node (node (lf 46730922074117) (lf 126459138850916) (lf 46730922074117) (lf 46730922074117)) (lf 105016045559963) (lf 14967070875) (lf 3482023)) (node (lf 85837127663781805736230924) (lf 140200686117023) (lf 1892455) (lf 3473749)) (node (lf 12148121765) (lf 128107668906183) (lf 69826438291503) (lf 15033171975))) (node (node (node (lf 9887797112474236461060) (lf 123158187999296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557187603) (lf 103367511432038939215151174) (lf 17114816731)) (node (lf 47830836387863) (lf 68723570860061) (lf 140202833862875) (lf 3375385)) (node (lf 6375858207) (lf 106115691421873) (lf 7047258185) (lf 3424613)) (node (lf 127555698196616) (lf 1794255) (lf 16040730801) (lf 125354526933016))) (node (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 1098979476296204436) (lf 5973401685) (lf 1139548161054703804)) (node (lf 84628054252200188107210760) (lf 103916399665309) (lf 123709622460577) (lf 3424565)) (node (lf 53330676293661) (lf 55531042086981) (lf 16040960235) (lf 3359091)) (node (lf 59927477723173) (lf 663631) (lf 679987) (lf 126454307012636))) (node (node (node (lf 14027071633) (lf 17047347326) (lf 14027071633) (lf 14027071633)) (lf 12953526453) (lf 119311441764553) (lf 8523849793)) (node (lf 7969822190145161560200) (lf 9298023808194401697964) (lf 1876069) (lf 3375433)) (node (lf 7084274890716363292816) (lf 127008023060679) (lf 15906726117) (lf 3441021)) (node (lf 1433647) (lf 123709085524113) (lf 16443547861) (lf 139649520484396)))) (node (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 1450159) (lf 12544182333624451366932) (lf 1693418338057388088)) (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (lf 1126004373065261210) (lf 51133398294557) (lf 3383707)) (node (lf 103914386137229) (lf 140200551866543) (lf 131407143526599) (lf 3408215)) (node (lf 15369412773) (lf 8560226109437932765320) (lf 16040943791) (lf 85772107743256))) (node (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (lf 11363464596172608782372) (lf 122610110881991) (lf 2072701)) (node (lf 14429659287) (lf 35738221912093) (lf 140202833862815) (lf 3490073)) (node (lf 14966595743) (lf 869299194305118368) (lf 15638257865) (lf 3359079)) (node (lf 32438747504683) (lf 1679437) (lf 130857723297968) (lf 94568469331996))) (node (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 12752191638) (lf 5973401673) (lf 115457101795695841518534718)) (node (lf 119307280507029) (lf 139100906021021) (lf 1013431976446263456) (lf 3309881)) (node (lf 106113677910169) (lf 97926681079912863791333380) (lf 16040943787) (lf 3252619)) (node (lf 90673421238059478307602444) (lf 1712335) (lf 2007267) (lf 102266124582956))) (node (node (node (lf 82814444134824463330082835) (lf 126458065109076) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953526425) (lf 119311441666201) (lf 1024065)) (node (lf 50031738724379) (lf 1564735) (lf 13134568226422340206660) (lf 3162443)) (node (lf 1859755) (lf 1646665) (lf 16980484325) (lf 3441023)) (node (lf 7449468967) (lf 1728595) (lf 2023543) (lf 109963242962996))))) (node (node (node (node (node (lf 872488965) (lf 123157382692916) (lf 872488965) (lf 872488965)) (lf 12819226795) (lf 5839151123) (lf 8523800663)) (node (node (lf 29139004465171) (lf 126458199326806) (lf 29139004465171) (lf 29139004465171)) (lf 12953526425) (lf 1008925627905638600) (lf 3227907)) (node (lf 102265185861787) (lf 106115691405487) (lf 130307497435301) (lf 3178833)) (node (lf 55528357404677) (lf 99135754527527676485877828) (lf 15906480301) (lf 12080021511))) (node (node (node (lf 10268844169) (lf 139650460008506) (lf 10268844169) (lf 10268844169)) (lf 12953460909) (lf 1098997070630109380) (lf 8255266875)) (node (lf 117110136348821) (lf 35738222026797) (lf 51132995575837) (lf 3178765)) (node (lf 846764701413179532) (lf 1581121) (lf 1108013067185963206) (lf 3277149)) (node (lf 15637815461) (lf 876621) (lf 140203773485231) (lf 10201096216))) (node (node (node (lf 647185) (lf 15033172035) (lf 647185) (lf 647185)) (lf 103916265447589) (lf 9076798002144061571222) (lf 14020088513050138345532)) (node (lf 13745439023113) (lf 68723570810909) (lf 9371954918371161129118) (lf 3227943)) (node (lf 14966579351) (lf 581699) (lf 15638241481) (lf 3539303)) (node (lf 12550774955) (lf 14027432133) (lf 974931) (lf 109961632350236))) (node (node (node (lf 9731940489) (lf 15034081376) (lf 9731940489) (lf 9731940489)) (lf 16510337174) (lf 48933972287513) (lf 1148555360443678942)) (node (lf 101715631349909) (lf 139101174472877) (lf 7181492323) (lf 3408193)) (node (lf 106113677893777) (lf 116561924391109) (lf 59930565189677) (lf 3473785)) (node (lf 130304812884109) (lf 12396644407632502292496) (lf 2056419) (lf 13892943916)))) (node (node (node (node (lf 4630683653) (lf 139650057355316) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 1744981) (lf 2089207)) (node (node (lf 29139004497941) (lf 126458870415456) (lf 29139004497941) (lf 29139004497941)) (lf 94905178124558541550600218) (lf 6376104027) (lf 3326211)) (node (lf 18143888236565) (lf 12953575583) (lf 9003056068993060733092) (lf 3375445)) (node (lf 1417381) (lf 114912455614661) (lf 9298226494919463764140) (lf 647175))) (node (node (node (lf 109961364504713) (lf 13893107776) (lf 109961364504713) (lf 109961364504713)) (lf 1450129) (lf 1098995421161226388) (lf 16980599003)) (node (lf 116560313417877) (lf 33539064504349) (lf 69825498701911) (lf 3293455)) (node (lf 6375596059) (lf 4362575929) (lf 7047274597) (lf 3514795)) (node (lf 101166882259080) (lf 1695949) (lf 16040960209) (lf 116558433779736))) (node (node (node (lf 1302673) (lf 13422420040) (lf 1302673) (lf 1302673)) (lf 846777897163456660) (lf 1777753) (lf 1139548161054703804)) (node (lf 84628054144109948558278664) (lf 106115557187741) (lf 123710025179345) (lf 3522861)) (node (lf 18143888220177) (lf 55530505183301) (lf 7315742763) (lf 3309935)) (node (lf 59926403964965) (lf 13758931085) (lf 1007667) (lf 117658213859356))) (node (node (node (lf 11879456905) (lf 16912449615) (lf 11879456905) (lf 11879456905)) (lf 3825639449) (lf 6510288921) (lf 1148553160883421374)) (node (lf 7969822190145161576596) (lf 139100905971869) (lf 15772475619) (lf 3178821)) (node (lf 123705863905425) (lf 1630279) (lf 59930162339885) (lf 3219847)) (node (lf 8707709976289488486540) (lf 123709085556881) (lf 16980549861) (lf 125355869110316)))) (node (node (node (node (lf 188423) (lf 12482895930) (lf 188423) (lf 188423)) (lf 106114751783085) (lf 51132995510293) (lf 860249)) (node (node (lf 46732801155093) (lf 138553766936676) (lf 46732801155093) (lf 46732801155093)) (lf 138001528627387) (lf 1126021967331868826) (lf 3514795)) (node (lf 103914654638235) (lf 12819325103) (lf 108203214782563847118798918) (lf 3490133)) (node (lf 15369412773) (lf 119311039013061) (lf 13503584176538449985582) (lf 15301640199))) (node (node (node (lf 95118293082253) (lf 125357211287616) (lf 95118293082253) (lf 95118293082253)) (lf 3959840787) (lf 103367511432038939215151126) (lf 17114816699)) (node (lf 10256524826167014998022) (lf 35738221977645) (lf 123710025195679) (lf 3408153)) (node (lf 10805829787) (lf 106115691421857) (lf 15638257893) (lf 3457381)) (node (lf 127555698294920) (lf 1925327) (lf 15906709713) (lf 126454038577176))) (node (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (lf 1098981675319459988) (lf 48934106603545) (lf 139104597409980)) (node (lf 84628054252200188107194376) (lf 139100906021045) (lf 123709958062288) (lf 3473717)) (node (lf 53330676293657) (lf 55530505150469) (lf 15906726059) (lf 3391859)) (node (lf 59926403915789) (lf 647239) (lf 13651140118577370775602) (lf 138548935098396))) (node (node (node (lf 14027202705) (lf 117661971955796) (lf 14027202705) (lf 14027202705)) (lf 1515701) (lf 119311441764505) (lf 1040481)) (node (lf 1269787) (lf 9298023808194401632412) (lf 57731139264581) (lf 3408201)) (node (lf 8264866511433774596240) (lf 117661570236615) (lf 16980484331) (lf 3359103)) (node (lf 3288719399) (lf 14027399313) (lf 16443547829) (lf 102266661453876)))) (node (node (node (node (lf 40133852209157) (lf 123157785346106) (lf 40133852209157) (lf 40133852209157)) (lf 12953460911) (lf 12544200349672429617172) (lf 2056315)) (node (node (lf 46732801122309) (lf 139654889193596) (lf 46732801122309) (lf 46732801122309)) (lf 1126003273486385306) (lf 53332555767885) (lf 3178761)) (node (lf 720662262378037388) (lf 140200551866527) (lf 135805726941383) (lf 3424599)) (node (lf 125906229502117) (lf 8560262138234951729288) (lf 17114718439) (lf 94568200896536))) (node (node (node (lf 94568470151309) (lf 13422362691) (lf 94568470151309) (lf 94568470151309)) (lf 11363464596172608782356) (lf 122610110881943) (lf 8389615709)) (node (lf 14429708439) (lf 68723839311917) (lf 140202699612375) (lf 3522841)) (node (lf 10671579287) (lf 869299194305052832) (lf 1908967) (lf 3408231)) (node (lf 58827831877675) (lf 7315529805) (lf 130857723101360) (lf 98966515908636))) (node (node (node (lf 1140957193) (lf 14227767375) (lf 1140957193) (lf 1140957193)) (lf 16510337208) (lf 5973401625) (lf 140204578824415)) (node (lf 88520954929289) (lf 106115557138605) (lf 123709555343520) (lf 3359035)) (node (lf 123705863954585) (lf 117111747322053) (lf 16846250155) (lf 3375481)) (node (lf 130304007577771) (lf 1695943) (lf 2007251) (lf 105564659515436))) (node (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (lf 1515673) (lf 123709622493385) (lf 794689)) (node (lf 102815008792731) (lf 35738356244527) (lf 13134568226422340206628) (lf 3195211)) (node (lf 15167996068) (lf 48933166964805) (lf 15906676941) (lf 3473791)) (node (lf 7449600047) (lf 5839167571) (lf 1040503) (lf 12080242740))))) (node (node (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (lf 16040452267) (lf 14430150867) (lf 7986798679)) (node (node (lf 46731190509587) (lf 138552827412566) (lf 46731190509587) (lf 46731190509587)) (lf 94902964506261946789871642) (lf 977398781112287384) (lf 3252619)) (node (lf 119857371906203) (lf 106115691405471) (lf 9003074085041039229124) (lf 3211601)) (node (lf 55528894275589) (lf 99135754527523827993837576) (lf 139104127590605) (lf 12482723847))) (node (node (node (lf 110511187435657) (lf 12885450816) (lf 110511187435657) (lf 110511187435657)) (lf 11879686289) (lf 972894631594852500) (lf 8255135803)) (node (lf 98966516727957) (lf 35738222026781) (lf 68725718556701) (lf 3162383)) (node (lf 4228128799) (lf 4362592317) (lf 1108016365787996358) (lf 3211615)) (node (lf 15637880997) (lf 745551) (lf 140203773452463) (lf 109961363914776))) (node (node (node (lf 647199) (lf 15301640259) (lf 647199) (lf 647199)) (lf 103916265447573) (lf 9076770979996205891734) (lf 139105067180221)) (node (lf 18143619768329) (lf 68723570745373) (lf 9371950412022486253726) (lf 3309863)) (node (lf 14966841503) (lf 680003) (lf 1908937) (lf 3441003)) (node (lf 15772000427) (lf 15906513101) (lf 974899) (lf 10469629980))) (node (node (node (lf 10805715085) (lf 15301640271) (lf 10805715085) (lf 10805715085)) (lf 1515577) (lf 5973385241) (lf 1148555360443678910)) (node (lf 119309428007061) (lf 139101174472861) (lf 15504023779) (lf 3440961)) (node (lf 123705863938193) (lf 125358017413317) (lf 68726792478765) (lf 3506553)) (node (lf 6936768500368374268044) (lf 123709085556937) (lf 2056403) (lf 116559775957036)))) (node (node (node (node (lf 4630814725) (lf 105565599039546) (lf 4630814725) (lf 4630814725)) (lf 35737416622125) (lf 51132995625029) (lf 16577781975)) (node (node (lf 46731190542357) (lf 138553498501216) (lf 46731190542357) (lf 46731190542357)) (lf 94905178115550791936065562) (lf 14967070931) (lf 3416479)) (node (lf 51129237020685) (lf 17114341567) (lf 9003074083391570215076) (lf 3391829)) (node (lf 1482917) (lf 128106595147973) (lf 1957999) (lf 14227767303))) (node (node (node (lf 1155085) (lf 116561118134336) (lf 1155085) (lf 1155085)) (lf 12953460881) (lf 1098997070629994644) (lf 16980598971)) (node (lf 1237015) (lf 68723570860085) (lf 105785658228184424664121374) (lf 3522835)) (node (lf 4228112407) (lf 4362543153) (lf 57731273498697) (lf 3375461)) (node (lf 127555698294948) (lf 1794253) (lf 16040960177) (lf 117657945423896))) (node (node (node (lf 1433745) (lf 116561655005256) (lf 1433745) (lf 1433745)) (lf 1098981675520925860) (lf 53332287348821) (lf 139105000128700)) (node (lf 84628054252200188107210772) (lf 139101174472891) (lf 123710025179297) (lf 3375413)) (node (lf 35736342732825) (lf 55531042054213) (lf 7449960547) (lf 3342703)) (node (lf 26941055082509) (lf 15906480269) (lf 811091) (lf 123155772080156))) (node (node (node (lf 14026940553) (lf 16913129596) (lf 14026940553) (lf 14026940553)) (lf 4362543129) (lf 5973286937) (lf 9408965512754617893054)) (node (lf 7969822186296669536392) (lf 139100905906333) (lf 1892579) (lf 3342661)) (node (lf 123708011454617) (lf 56630687899719) (lf 68726792233005) (lf 3391869)) (node (lf 8707709974640019669132) (lf 14027432081) (lf 16980549845) (lf 126455380754476)))) (node (node (node (node (lf 319495) (lf 13893058618) (lf 319495) (lf 319495)) (lf 11879702701) (lf 12544200349672429731908) (lf 860217)) (node (node (lf 29139004465157) (lf 139653278580836) (lf 29139004465157) (lf 29139004465157)) (lf 855787295844155546) (lf 53332555817045) (lf 3522821)) (node (lf 88521223348365) (lf 12819325087) (lf 108203214782563847118798886) (lf 3539285)) (node (lf 12148121765) (lf 8560262142083443769540) (lf 16040943847) (lf 16912449543))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 103367511405016791359471638) (lf 16846250171)) (node (lf 10671562903) (lf 35738221977629) (lf 140202833862871) (lf 3424537)) (node (lf 10805829783) (lf 106115557105825) (lf 128108608659657) (lf 3506533)) (node (lf 1044936280432214152) (lf 1925339) (lf 15906513073) (lf 138548666662936))) (node (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 12819308695) (lf 53332287348809) (lf 2089087)) (node (lf 88520954929301) (lf 103916399599773) (lf 123709958062240) (lf 3506485)) (node (lf 106113677910173) (lf 55531042021381) (lf 16040943843) (lf 3506547)) (node (lf 90671650296583557193433100) (lf 778319) (lf 2023669) (lf 139648446742556))) (node (node (node (lf 7674638256168252833928) (lf 123159530176596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416622745) (lf 123709622509769) (lf 1040449)) (node (lf 32437673631771) (lf 9298010295745849426076) (lf 59930430971973) (lf 3457353)) (node (lf 1400997) (lf 126457663258823) (lf 15906726061) (lf 3383707)) (node (lf 7449485359) (lf 15101206673) (lf 16443416757) (lf 105565196386356)))) (node (node (node (node (lf 40133852274697) (lf 125356808634426) (lf 40133852274697) (lf 40133852274697)) (lf 12953460909) (lf 134704738771141) (lf 8523849851)) (node (lf 99516339658901) (lf 1126004372998013082) (lf 53332555767837) (lf 3211529)) (node (lf 846764701413228692) (lf 17114325167) (lf 9076870068535266394310) (lf 3473751)) (node (lf 161631296610310) (lf 8560262142083443769480) (lf 16040911023) (lf 98966247473176))) (node (node (node (lf 112160656195725) (lf 647235) (lf 112160656195725) (lf 112160656195725)) (lf 11363446580124630417428) (lf 119311441649815) (lf 8389501021)) (node (lf 117658348617879) (lf 68723839311901) (lf 140202699612319) (lf 3522845)) (node (lf 12819095707) (lf 869299194036617376) (lf 15638257865) (lf 3424615)) (node (lf 11745468587) (lf 6241755205) (lf 130857454665904) (lf 102265050841116))) (node (node (node (lf 3288473609) (lf 14228774996) (lf 3288473609) (lf 3288473609)) (lf 135252682408086) (lf 53332287332425) (lf 140204578693311)) (node (lf 119307817394327) (lf 106115557138589) (lf 1859683) (lf 3391803)) (node (lf 123708011454623) (lf 125907840344261) (lf 9224444023324234498218) (lf 3408249)) (node (lf 130304812884139) (lf 1827023) (lf 2056439) (lf 11543273516))) (node (node (node (lf 15944596496403) (lf 139652204838996) (lf 15944596496403) (lf 15944596496403)) (lf 12953526453) (lf 123709622493337) (lf 3162371)) (node (lf 120407194837147) (lf 69823216705583) (lf 13134550210374361710628) (lf 3244363)) (node (lf 1351717) (lf 57729259987013) (lf 15906676909) (lf 10200743943)) (node (lf 11879702699) (lf 6107603027) (lf 974951) (lf 13893009460))))) (node (node (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 14698586323) (lf 17114783975)) (node (node (lf 46732801122323) (lf 139652339056726) (lf 46732801122323) (lf 46732801122323)) (lf 94905178124558541550665770) (lf 1008925627905540248) (lf 3285391)) (node (lf 119859250970779) (lf 140200686117051) (lf 9003074085041039229092) (lf 3244369)) (node (lf 1315079681447600132) (lf 99135754527527676485877768) (lf 139104127590573) (lf 12885426183))) (node (node (node (lf 13490069641) (lf 109964048269376) (lf 13490069641) (lf 13490069641)) (lf 12953460881) (lf 1098997070630109332) (lf 17114833147)) (node (lf 116558702772373) (lf 68723839311931) (lf 105181121531399715726917660) (lf 3211535)) (node (lf 2080595991) (lf 4362592305) (lf 1108016365720846534) (lf 3244383)) (node (lf 15637717129) (lf 876623) (lf 9372022478413690945710) (lf 10201194520))) (node (node (node (lf 647215) (lf 16912449603) (lf 647215) (lf 647215)) (lf 103915996881045) (lf 9076798002144061472918) (lf 139104664527037)) (node (lf 31337759301641) (lf 106115557187765) (lf 1843297) (lf 3326247)) (node (lf 1318945) (lf 811075) (lf 1925227) (lf 3178861)) (node (lf 1053944579064430763) (lf 14027432077) (lf 1007715) (lf 13892812828))) (node (node (node (lf 14026940557) (lf 15302516836) (lf 14026940557) (lf 14026940557)) (lf 35737953542169) (lf 6510288969) (lf 1148555360443547838)) (node (lf 119309428007049) (lf 103915996946589) (lf 15772459235) (lf 3522881)) (node (lf 123708011454621) (lf 125358554284229) (lf 68726792429645) (lf 3539321)) (node (lf 8707709976289488486564) (lf 14027432137) (lf 1859795) (lf 117659287601196)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12482797626) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35737416605713) (lf 46734814781461) (lf 2023655)) (node (node (lf 29138736029701) (lf 139653010145376) (lf 29138736029701) (lf 29138736029701)) (lf 105016045559979) (lf 16846151899) (lf 3449251)) (node (lf 85835946946058649289785356) (lf 140200686117039) (lf 9003074085041038983332) (lf 3424597)) (node (lf 1876133) (lf 119311039013063) (lf 69826438324327) (lf 14362001415))) (node (node (node (lf 24740957888517) (lf 117660629778496) (lf 24740957888517) (lf 24740957888517)) (lf 3959857203) (lf 1761367) (lf 17114816747)) (node (lf 47830433718291) (lf 33539064438813) (lf 123710025195735) (lf 3211543)) (node (lf 6375596055) (lf 96716463925156082222497824) (lf 7047274569) (lf 3391845)) (node (lf 127555161325704) (lf 1925325) (lf 16040927409) (lf 123155503644696))) (node (node (node (lf 1695889) (lf 117661166649416) (lf 1695889) (lf 1695889)) (lf 1098981675520925844) (lf 48934106603593) (lf 139105000063164)) (node (lf 84628054252196339615170568) (lf 103916399665325) (lf 123710025113761) (lf 3391797)) (node (lf 53328528777241) (lf 55530236715013) (lf 109412288176133265261609002) (lf 3482023)) (node (lf 59926672416805) (lf 1062963875027648652) (lf 811059) (lf 125354795368476))) (node (node (node (lf 11879587985) (lf 17046683727) (lf 11879587985) (lf 11879587985)) (lf 1405158271937314840) (lf 123709622509781) (lf 1040509)) (node (lf 7969822190145161576584) (lf 7084401006900703232156) (lf 1925347) (lf 3211591)) (node (lf 123708011454609) (lf 98530627489893313900199942) (lf 13429720636300764741676) (lf 3416479)) (node (lf 8707709976289488437388) (lf 15101206729) (lf 16980549813) (lf 138550008840236)))) (node (node (node (node (lf 581639) (lf 116560715481146) (lf 581639) (lf 581639)) (lf 12953460911) (lf 12544200349672429731860) (lf 729145)) (node (node (lf 46731190509573) (lf 138553901154406) (lf 46731190509573) (lf 46731190509573)) (lf 1126004373065261226) (lf 68725718605909) (lf 3547567)) (node (lf 103914654638229) (lf 17114325179) (lf 108203214755541699262988326) (lf 3359063)) (node (lf 15369347237) (lf 7969930299079227113608) (lf 17114718443) (lf 17046683655))) (node (node (node (lf 112711552868493) (lf 138551351017536) (lf 112711552868493) (lf 112711552868493)) (lf 31339638579221) (lf 103367511432038939215052822) (lf 16846119099)) (node (lf 118208171548823) (lf 68723839311925) (lf 123710025162911) (lf 3473689)) (node (lf 12819112095) (lf 869299194305118384) (lf 15638257893) (lf 3539301)) (node (lf 1400875) (lf 128657491869900) (lf 130857723298000) (lf 139648178307096))) (node (node (node (lf 113261375897744) (lf 138551887888456) (lf 113261375897744) (lf 113261375897744)) (lf 16577454231) (lf 6510288983) (lf 8523735135)) (node (lf 84122774184073) (lf 139100906021037) (lf 123709957996704) (lf 3522869)) (node (lf 123705863954589) (lf 97926090784102505085681668) (lf 16846282987) (lf 3539315)) (node (lf 90673421238057828838834188) (lf 909391) (lf 2056437) (lf 98967589650476))) (node (node (node (lf 1543675923) (lf 125358553464916) (lf 1543675923) (lf 1543675923)) (lf 1581241) (lf 123709622509721) (lf 1024097)) (node (lf 32437539397651) (lf 9298023808193998979228) (lf 57731139018789) (lf 3490121)) (node (lf 1859749) (lf 126458200178887) (lf 139104127639781) (lf 3408255)) (node (lf 4228243495) (lf 8265082710607389065360) (lf 1135041811574325428) (lf 12080144436)))) (node (node (node (node (lf 9739988966106397196292) (lf 126456320278586) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1450157) (lf 119311307415701) (lf 8389615675)) (node (lf 117108525703317) (lf 1548349) (lf 68725987057693) (lf 3293449)) (node (lf 846764701413228684) (lf 17114325151) (lf 1108016365787996386) (lf 3490135)) (node (lf 12416589989) (lf 8560262142083443753096) (lf 17114718383) (lf 102264782405656))) (node (node (node (lf 112161729937549) (lf 14227767363) (lf 112161729937549) (lf 112161729937549)) (lf 11363464594523139899412) (lf 9076798002144061571270) (lf 8389500989)) (node (lf 1253401) (lf 33538661785629) (lf 140202699579551) (lf 3178789)) (node (lf 14966579355) (lf 869298094524989600) (lf 15638241481) (lf 3457383)) (node (lf 102816082665643) (lf 7315497029) (lf 129757943038128) (lf 105563585773596))) (node (node (node (lf 5435957257) (lf 14362001487) (lf 5435957257) (lf 5435957257)) (lf 16510288022) (lf 6510288981) (lf 140204310388927)) (node (lf 119307280507017) (lf 139101174472885) (lf 6913040483) (lf 3244351)) (node (lf 106113677893785) (lf 125908377215173) (lf 1941613) (lf 3424633)) (node (lf 103915460010125) (lf 1958095) (lf 2023651) (lf 109962706092076))) (node (node (node (lf 29138736029715) (lf 123159664394326) (lf 29138736029715) (lf 29138736029715)) (lf 106115288703129) (lf 119311307448473) (lf 3187075)) (node (lf 120409073885339) (lf 11732696719620923834398) (lf 13134568226422339960868) (lf 3260747)) (node (lf 29140078338053) (lf 40136939708425) (lf 16980484301) (lf 10469212167)) (node (lf 12819243183) (lf 5704933395) (lf 974935) (lf 116560312827956))))))
set_option maxRecDepth 524288 in
private def p2478369 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c51b4923916e248c51bc6730fa928d61148283146300a40d949239246166c3e8852b0f9e28b62bc85eb0c91248e2948a2d0cca181c3e8852b12461f3a516c5290f8e0c3c188805712de16e42de857907e61f3c29887c294530c3433248b7916e17e42fd85fd0faa1f4451487cd0cf619dc3df87d3061a263e313898e945322dc2ff87cb0bfa1f442fd87d50bf212d42cd86630cd6189c1868a278fa6288633c87be916f1f1c30c844b116e1f5433a86730cde1efc3e687d3145228c43e18a270f32119422d87c90f9617b420284af084628841ad8a2c944f28c43e183ef0896289a519c5450b7d28c6514844b0f8e118422c846d0f921f2c3cc85ed080a12bc0b684231442136c1e18a2d8c520eda514c44b09aa134c0b683ef0f3211b43e148b78c32112c3e388b70f96115c22c84510f9a1f0c3e48a2d145228be1f784d2945b175c2f288a914570d6c2114a298c3222dc3e584570f9a11443e484590f86116c3cc844b09621f1c1f78a210fa619e43df8a2782da136a4b7c22d12dd288e0208074944317b43248573143d22de22587c70c1222dc3e6845f0cf619dc23387c90f7e1f4c3e185ed080a189c51084bf0976288c2b9859712361994198830f0b7628961f98056944717b41db89990845288631384050bda18243e386630cce165c1838a130926192450fc57f076d22de30484b508961f1c45b87bf0cf21f4c31386630cce167c26a84d3026e0fd402b48b788961f1c50f88a90cc6199c2cf8311116e015a50fc44b07d2134a50ec06f0402015a33fc67f0df20ea2206c5d3081a13e250dc22f054208e250cc4df09f5285e3b58680942b0ddc29e8372942704f408149bb8c9e19342a6c5730afe26ea2a4c5490a9a13e2508c3fb0865017e1c2805f0705283e0498463141b08ec2e88418941718841434a09918608e2503c59f043216f2502c2010365280e3b8870f8ec21c3a500c16d067d193e32789ff8bae194a4f1c9e300ae03ec18a829893fb059c19e49fb86be14124fcc277125527de2fa889c93eb09f42f7893293e7070c14b49f1831a094a4f7c29f13db17bc139889c93d713a428346fb8df60ea24f4c27313cf0bac2f7889c93cb0b3c14c49e3837e0c4c14b49e1854620824efc5ef05d625724eec60b04b9276e114833e86370c6418d805693b312d4304866693af179422149d583860a6a4e9c09f13a317b42028426939f18b4319889a92f70c0c4bd49cd8cea1f524e5c21100ad272616c864c938f182c18b825c938b0c4c12c49c38bea028c46649c193320da24dfc3e509b526f631489bb8c560eda4dcc5ed05ca19324b1c54312c526de0b089b587de120426d49b385660a843ec49b1861e26be1888056935b23f420c49ab85660adc3f749a985c6194a4d3c19104a526962c38506934715e428349a18abe19224cfc21f0b0216fa4cec4d309b604e40b8499b8c160c7c12e4999879219224cbc5ef05d209324cac59f00ad264e313864893230b5c40d498f8b3619924c6c2810bea262e05088cc9313234c27e4987920608f24c2c1950361260e26f852b09f92606186860b0cc925fe40a805692fb230c27e497b860a015a4bcc7330e9e1c424bbc1ff026e015a4bac21900ad25ce184825892c717c44b146bd8d2e1af2364c74f0d9125c62f782df12b922be457872e92df085c02b496d8bde25724b5c545036525a63b7872e92cf150c4b2c18f0361258e1af84e912c3063c285495f842e06ca4aec2811139256e16282af10412566203842687370e741cd83c306d1255e228895587f610624a9c57d044625461f785be929f06343eb494d85861294321494b86e2148a4a4c49d08be106a4a3c93d0c31251610f82290fb5250e34689418eba186249fc5eb0b0e192a49ec8bf0eb924ee14082830fe924e61fd85d2926f0fbc1ce493587de136a398c7610e6124ce16f889c926312040b680ee925f08a42dc492d850624ae11481b2925317bc2fa887a924f150c14081990361249611485bc924708a42bc85b8924304fc082491f80920ea4353876b0df5247612d825f028202f248dc6270c95246620284448e7b1d8439e491781420b7c12747738eea1dca48ac1991227150428349118ec21d7a487c4e50a6e147a486c8d10eb5242e202844292131de438dc7610e35241e09e8492920b116c42749038d2e1b5a480c405087d23fe367876f0d6523f647086d491f7142c28383c906c523e60b5805691ef1d442e948f58452056419e48f38092008435287690d3523c607d829891df01b40d748ed830208e2475c15d11d305bc02b48e78dae186434b8766833715f40cd850691cb15f428348e38da21dc2470c6930e25237e117823a83d707bc0ba81ea8edb1dbc3b648dd87ea135a46dc22b004623660c681aa91af09f419b48d58206124a469c72d11a31dd439c48cf8332150411581b500da16fa466c18d04a1232e3af88c98ec21b92463c00100921a043b586a6918b0004342868291871b4c460c74f0e651b9e34b86e6917f1dbc38648bd86c6141245dc00107521a0c3ac86fc91730b7c32548b787ea05bc26c46d18d1e1b4245ac503036922ce1fa822b0b7922c63058662915f1dbc3ae48ad8eba22ae3b786ce915318bc31883b6914f05940ab8056914b14ec0d948a388ae11ac3d648a190e6115c43a489f86be108a44ec18d0499) (ReplayFast.packedGroup 6 0x1b6c3678a1b047605f403d854d03da1fc40c08895148714dc28341ed85da07b2389c62710b217042e18aa5107214ec3138871137a178c2eb87130a6222542c28a42954f024c20c471388c2189c545888714f218b441185d714121c4c44a834d14fa06043f882ed0ca529f64be8a1a8e27189c545888714f221c44de862d1046178c2eb85070a0a05f41a483c314361b5434987130832024c3db85b70b3a29f2552c62710e2175c54cc2e5137528263168627104608bc43889bd0bae157c2c28589145622543f8834d0302282427c4a738c4e202c545888714f218b4411822f10e226f42f185d70faa0aac04c823b0d9e1b5434686930eba1c4c54c8899154a21642308a750c32170c20c8349069a22542c28a7294eb189c43889bd0c5a178c2eb85290a6222542c28a750a0e14140cb83c315220bba552c6271516221c29c8aa386e2178c2ee85229533189c405862d10461f541558099045e2a2c4438a7904761b3c346875d10e226f42f185d70bfa2a8442c8aa30f6e119430c85290a5622542bf8a989547189c4058a8b110e29e431688230faa0aac04c822f04761b3c346875d1542216436a86930e2621c44de847900522a74447894906920f9c2a2839e954317f42308a9f8a5e186254ec87107ca2a340ad857f0a8a291254dc5850a092a661ae850494f3189c2ee826504d629e20f6c039024207b407981b705192a2e22885ff085e18b43138823045e21c44de85d714562a2c03d809901261f543db8a8f1072153432982ed0fe22a6413488710bc6177448986cf0d1a1d7430c85290cf6223c546885906e614bc29188989227178c2eb89129533058454bc67b111d244e11c817d0302244c44a454d8c4e21c42a64a8f85ca057c32783cd02452a2e3138871137a15fc3138a8f1516225254ac3e7152308a42df4a8f8c4e18b4411822f0bae21c44de8a2b07f611442f18a8f0692106438986930daa08fc0be89129517189c3168823045e175c43889bd14562a2c134883904d61edc13283fb08a2177454884190e261a4c36a823f02fa06043f882e3043a097c19f8a9381b606aa548c6270c5a208c11785d710e226f45158a8b04d220e41a6885907ce08a45194a8f8bc6175c0c7850c951b12044df4a8b87f611442ff861b0bc6175c11d86cd0d9e1b5434c868d0d261d443ae87130ba618644ab84f30a520d24282889494570a7c15487f10b12194a37fc62710e226f42f285d714551a1e1d486870dfd2a2601c81ee950f04ec0834a85819a1d94541c72b0d712a062f585e30c91232612f825b015a0be4066832f11921ad253fc18d036206b40ff806b00ad29f6438867b111e23e423b84da94f7063c0d648f982b623e253cc7b714ef02e412f4a758b0a193a539c5330a0929c6233861894df14dc0d64a6d8bd20a74203813b020929ae456823894d3024c12047178eea1c5a533c301053129960b4822714c70a0c19e4a61858e093252fc13914bb01bc02b48b78bca22da52cc36108452946203842a92a70b7c48d492385be193245bc4230c5218ac1b083b686231f1c45b852912461f3418887c30a5e1f4429887cf09ca254c1f48a510faa19d43df866f04521f4c2f585790b7216541db862b0c9129462cd86071152147433184b506e5254e45b83110f8614bc3e885310f9e139449187cd0a521f1c4a987bf0cea1f542cd86070b6e14742bd83731152288e25a866292a722dc18887c30a5e1f4429887cf12461f3429487c70452293c2df87d50af223a633787d28623248c3e688b70a521f1c52887d30cde19e43ea87bf07de23a452787d10a561f3c1148a0712a616fc2bd83b711520c4402b816f14450c46258831114ab182c3334a4f8b36181c2de896f062212e433548e992461f3445b88e908ea29443e983ef0cf21efc33787d50a521f1c52785970c5e0ddc2de860712de0c443324a51916e248c3e688e908ea14a43e38a55149e0e3c528837694ab22dc49187cd11d214a43e38a550faa19d43df8a590f9e17ac2bc86490bc618ac282835d076d29661f787c70a5214ac3e8899f045216f42df859d0afe0edc52c8a5b91d6135a52cc7c70966133452bc0571447009c5114a55916e248c3e685290f8e189c51387cf0a561f441f78a070b36181c45986650cc6051402b4a278c4e28b2474ca27116e248c3e685290f8e0fbc47482290f7e19e433a87d30faa294c26984db097212c450e83b70afe16da529c597149929462b985950b6d23a629487c70b7a16fc2a888e90fa20ddc29587cf0af615e41db87d3095e19bc33c84d90faa1efc524c15d02de2652513c8b712461f3429487c7149e29243e8852b0f9e0fbc1ca839d06ba00a401383b7144e267411485bf0af21f4c33787d50b3e12c402b815d09b1289e2db85bd0af208a45134a49949e22dc49187cd0a521f1c1f7839511d216dc2de83c9076e29443ea860711522922528c67504521efa474c7c70b3a166c3ea86750f7e134c26d813911d1293e49187cd07de22dc2948a4f0fa214ac3e785710b7e16dc1148597139a1efa527c8b70a5213ac2ca851d0c0e1f5433787d3149b15cc2db4a4b895e102421f4a498962198a523c407084529160b589750b7d290e0c78506948315c451fc4e70a09248e491867b0f7d28f6276852294770dc42924a398b36147a491c923146f19dc3e949239246)) (q (ReplayFast.packedGroup 6 0x11120a8c27b04b5042e1408627034a21f42eb898a8193189c43881a510fa26f42eb8147083e03243db868f111e29d43ea81511072042c48b880a8dff189c0d2887d08fe1bfa085c62710e226f40d2887d028e03243db868f111e107c085807b0bae18b44118a2b045e29d43ea81511072179454c84230792194c17187f1152222dc44a4a9183022a44461823e9533177406cc0d904bd2a461a483c9078629fa085c627034a21f420f80c90f6e175c316882310e226f4515822f028e1a3c4478a750faa054441c861b0bca10ac1a483c907860d84329889505c61fc40c08a7f0e5a1ccc34c86910db61b4c11f810b051208a417c833c94ff260c44c853b152129ae535861894eb189c43889bd034a21f40a380c90f6e1a3c447809f151e1d7a064c41f0c4e069443e85d714ea20e40a687d50192202c389c2eb0146093a064c627034a21f443889bd028e175c315862d083e1c4c447838d08f621644f38a75107205343ea826d08de221c2ff844b104617941178a2b0c321d743b18aa90d1a1a4444c86cf0dea0db411d807b019210ac1a4838493cf189c0d2887d10e226f429889e706c2225253ac6270bae18ac3168871137a069443e841f0e26223c0a3838d08de221c2ff847b10b2112c4118a7f0ca629cc14f82df0faa202c045822f04d608ec367868d0eba29d430c4a7f8c4e21c44de81a510fa051c1c6846f083e18ac32283c50672135c0a284c48e27051c0a781530faa20e453982e506720f3408f813d020d107e3138871137a175c53f83c90ca6107c40582df05d60a0441c87d5029a1eda20fc62710e226f40d2887d14fe0d8444a835b10b214c42eb83c90ca60a7c132862d1046186c2f2841f084e112c13d87b703da1a343ae86190bfe221c13b846f1072054c44741ed845e1b3c36e823b0472022c0be818103d9107e1e18147083e136c447871304f61eda53fc62704ca21c40d2887d137a18b441185e50bae108c21580e5089601ec3db8713111e11ec2378859110e17fc4f38a7f101608bc5158a8991ce08ea53fc0a304fa1f540a6883893cf189c43889bd0bc6175c294853115362252389c15304ee20e21c6c5e50bae0e32072c5e50bae108c072842a8d1f17942eb847d071b136c1e1842284a704fc08341a58c4e21c44de8713034a21642f285dd0bae094c225845f08ca114444787b7110e0f94014895d05020bac32282e9151a05ac0c6825101aa00ec22283cf071a06c2129c68f04a524563ad86188ea307f40e3468f8c4e1d4441c81a510b21c4c31685dd04ca09b43db818d0052097c12d81ab016a07fc19042538c4e1d4441c81a510b21c4c43889bd0c5a208c2ee85d70d1e14a42bf83e704a61fc415189e7111e194c2df82eb04161f5448a8a9d0f6e023413988c893cf189c3a8875f8cf620e2347c62710e226f42eb857f0ca6189c0d288590a8a279c30c875f0d1e1b943a888390c5a208c12987f1054621c44de83e70afe1c4c2ee82eb0faa16fc105867b111e245419782f913ff09cc12d49e78bfe2a644434915828e053454687b684a7189c43889bd0afe1c4c20585d705d2065410f895d04a62a2405347518e260b7c2eb868384fa2272206c5ff07f6186449e841687730664121c27d049906963138871137a069444a85850e26178c2eb8914834b14c40d241a7955e1a343ae86190b82170c27e897908310696389818d0e2609cc0d38461034a0d34389862710e226f41dc88490f2e21bc30d85dd0bae279c12889970faa01ec3f882430c3217fc443825f04b602ec53f42438eb61d7434c868d0ea21c3439786830832106c0c185c30b9a17441fe83ff156e10320d3c6270e2609941bc85d7034e24cc41c41a784ca1c4c31385d704da1edc4ae818d157209420d2c3790e2606944ff8243034e068c46c49ff86f227fc38985d70d0b09cc12846838e5e1c3455784fd012e02142e684e10002105434184990d0a1bf637e83a8834b27fc38985d7049e069412949ff8c4e21c44de8ab90afe27fa55cc6270e260b7c41c82e90c8a091417584f1081621c44de862d0bba19ec44783e906ce0f3c01d825b009601341904ab78ac622ea55ac27304992abe386872f155d2ace26f84f89273137c1fd8605083224e438587750ea107b63f881ed0fa92ac624e8a8a955f13f42e68418951711745454aad87d2136a552c34d12a92a2e1a6841a94e70b9432949bf81720972389c62714e61c4c5528838922721c44dd47138e26189c4388a73137a244c225845f08ca223c3db83e502c2136a489c62710e226f42bf87130c4e21c4539880b1516221c53c89bd12261b3c346875d137e14a429e8619155717f444c49bf90e219ec44783e708ea26fc2db85bf02ae287254cc5e30bba17f44a58898922718b431388231516221c53c8a1b12261fc4504c2ed0c9d244e0be85e30bae060444a85430a0d1c4e313887114e6202c545888714f218b4411822f137a186c42c871311322a84297875b0eba1a6434686db0d9e282455288390542286c11d817d00f607b448987f09413189c43889bd0b0a282426f88948e27189c42c846110e229cc4058a8b110e175c3898aab153220e2555c62710e229e44de8aa90c3219ec294888f0afe0fa42db85bf0b3a08ac4538057096e135a554c62d0c4e208c1508871045e26f430d85e30bae1d6c3ae86990d1a) (ReplayFast.packedGroup 6 0x1a2e3458000881b114420648f3802223ca216c465085923d614188f4953b151454e4b1b82da26d258cc407092528662958a1895df09a450d495f84ee257a493c029124d067600a819c8167004c059459387ae164a1acc34106b112b61ea84ac86af0d041ab40218022008200fc011003d0dbe00b836e87c70f441f1419b8be6066a554c53b155119b618b866c943b0f7c50e4a5f87ba297a528c5ed14a10fde1ec83f691432bbc45044c387ba130a262c3dd098913061ee84c08b4f0f7c2d34b1787e2015a58ac81f0a5e20424dfc611137d285e25a84d48a3b18341b8851c8d5f000450b86ae8cdb182c319866c8d031a04000477580f604720e2c1c503cd1d8e3b188c109fd1b6e3ba86da92ef01bc4bb474789d205ea37cc5e30a3d19f62e784fa8adf008c0d541898002062433e87690d7d0ea61d486f90ed21d1c2b74b138626096a588c4b5161f0fbc23a84d291ef1dd447b49cb844a272a586c22715b12c2e113821706722c260aa8056960f015c582c0b504b12c0e33787f08e1b184405d825c8daf1864329c7670eba1ba43b786d70e1a194c11d4b018c22096a57fc59f0b752bf605c844095f7165c3324af98c1e096a57bc31713e52bd611683f50b752ba6298861891e30b2c4788ae8881f103c20a48f18c660c1c16588f112dd2bce2cd85b8921f183448743978afa065c28441a983520e5a223c5a10cc9110622085e1088d2bc622f84650f5d2bbe22f845110fd2bb62c185ba95d70b24574c30706752b9e29c8ae58b3616f2571c5970aea16ea570c283067d275e30484b508ea275c333440f8b9a103c27e4adf87f6105a56ec5f90bfe29dc4434adb95b2096a495c2830a8a00a44954aab8bf62aaa56cc30b0612015a56bc9b1097219a256ac7a115a70c34568c27704b52b2e5658056959f0c7418f8056959b1c5c3ad466b804601d2334c66b0bba19a2565c0b504c12b261ef83d90b792b1e11483070679143e186833c8a13143c2ec8508958b0fec21a4ac3957e1eba560c53f0a092afe1418abd861a2aee305825a957313945394ab784ee08a419e49af9152182c33186670b3e26ba559c80d107218cc30583170ccd07960c581c303c92abe0c581c302f52aa62ea85d90b3a147a54ec22b1537009c0d94a99845e0ab411f4a918baa17642914a7f8ed219f40004a79815a10d249ec93d082929d618f866494e7181c2cd851c948b13b42f44a2b870610c438b86f0940717742ea89e78afe19224b9c27712e5038603480e10055267611d88fd082d250e2f082628ab315642dd491784fa092a489c2b71071237e04587608e031c041d448b78aa216f23b0c0d311fe08ea39cc22f054208ea397c5e108451bfe17c82628d9f022c06946bb85ba092a216c26b0126034a212c4250bb610b235cc5dd04b51ad61fd844f069a10644bc84f88d4f172420b43b98be60ee234cc2ad11bd1a5e13382408d1b0d3455946538ba2105a2a6c6431406105a109c36d0a2d07b6110821300ad042e289858d0b7503963b086b48193189c43881a510fa26f431688230bca178c2eb80e50f6e042c44780c9112a16141b088b70a0a1434329842b089611bc294817d053e091c443880b04d617fc1178a6a8193189c085888f01ca1edc43881a510fa26f431688230c3617942eb80c9101628ac2a6868d084e112c23d846f10b2221c13589e70bfe250c0f6468d8c4e21c40d2887d0bae153432980c90216223c07289bd00f61a341c68693822e0292346c6270192202c2eb862d104621c44de8a2b045e042c44780e50f6e069443e844b08f611bc42c888704d6279c2ff8a888193189c085888f01ca21c431481a510fa26f431685e50bc6175c2bf83e90ca60b7c17582e90192109c4ce8247009a071c0bd40c98c4e069443e810b111e175c43889bd0afe194c07287b705be20e413680c90bca112c23d846f10b2221c1b989e70bfe18643ae87650d1a1a4c39786b90d2e10ac1a485d70d0a178c2ee817d1306226429d85228d2f09b42ee807b048a0334056825e8d231a5c35d468f84ce20e22e0c6a70091107e47f80d28217189c43885d71376189c085880b05be1d7a085c62701ca1edc43881a510fa26f42eb810b06b60f2442c89e7083e022c3ea8a730ebd042e11a86270216225443881a510fa26f431685e50bae10ac03d841f0a5214c442c857f13760f9c1e7899f0b7e046411482ee883f032431380e50f6e09ac235862d104608bc2eb8871137a28ac11d86cf0d1a1acc06980190eba186433d85fd1072226413b82291149042e31380e50f6e11ac43881a510fa26f431688230bca178c2eb858506c21414329842b0a1a14a414f817d048e202c117826b14d617f4299889881cb189c43881a510fa26f4085889506c2039448b410b8c4e175c43889bd034a21f420f88390d221fc437f88590d1e223c23389e70c5a208c085880b145608bc48981810b8229e444385ff122e0d241e483c314fe1cb434c8739045216ec2df858d0a7622641b689a989be144a48bc5e50bae1cce2118a9908551a462c489a88b8317942eb82390da61a443998a6b0b8217fc27e8887069211cc211468f82da1a3a489c627083e09e441c441f8bae189c20f86451225107e37f862710e2069443e89bd0c5617942ee85d70cf6223c1f4847d0d1e134c21380d502b62914262853b06ea))) (q (q (ReplayFast.packedGroup 6 0x16342cf851311d613742e684df0862207425485f10a82135c1f085ab17ba0e0a2d7c81517ea2e342db85af0b752e3640a8b8c97eb12c43348bf509ad2ffe40a8677103619e4406866f10461a8c40b847b07de134c26d84b911d625bc2cf8bfd8a8a16f25fcca1914b722bc30c4a2f8c1212d44d7c46f120228bc1ba46a38cf2203411486a30cde208c33c880d0cee206c40a89af097212c425a8a5b07de2b9c2de85bf06ee165c2cf83b700ae0f2456bc0270731296e25a881907f611442ff84b1097212a440a881114b6293c2de881f0b3e19841b688eb067a10c413287170eb62a8252dc81108a220541f083f507d226c402b88a9076e167c2dc86650ae2181c40e881f162a0d3426f836d166d26be351866f104619e440686771036205452d83f507d226ba52dc66f104619e44068677103620542de859f14b51a8e33788230cf2203433b881b102a16bc3518545102116be116896f0b5e2b5a351c677103619e440686a30f3e09e40b6866f0a1e208a351cbf90d462fe433c827110192fee3b688bf082a172432146a384ca1fcc2a0881d069a283c29d875d0d46207a5fcc66f104619e455e880c94930cf4524866897ef087c2dc4725809a00aa35bc8c10d6d12b639284ac97eb0c3c4754bf38692108a5f8c08101221a025f7c09f08492fb60c087d8966f13e459b838297d722fc20a4a2b869a28aa5f4c6ad0e212e662548b9897cf099c045814d083e1a5a39fc5c10d121a0439f807f04752f9633e8238816704d412e407780ee02ca5f1c34909f12f86307826297bf17bc55a46a384d62a82018c6950d4600c25eec3490a092f6e1fd843097b30e0c28988d10de12f5e202842297ab173428946ed91a2144a100c5bf0b6e08042d3435986b21a2c3764bd3902a26ea5e8c163044e0cfa5e7c8bf0e312f362bf864e979713e44bc8414979304e42624bc791ee1b325e2c62b0c992cb62198b2d01992f0e16f83b8978310142f44bbf84e624725decb2d08692eee0a780cc933326641b24b999732198a5dcc4e50a452ede0cc8684976b0a041284bb3819228b25d8c54113452ebe15b82a70fe52eb647e823a800f023c00380d30d6622ac45f823d001a2a9a5d5c1850479001e0028007175525d61158974941f22ac45f8a0e975726b411e4ba987de0e7a576c365084524c613c80b915da24c258bc4d509b612e458b4ba7896213525d2c08b055608ea56dc27915b52e8e200840311752e8630880b91231231e05880af118d2bb613c816d004a2b6419e43ed844a0fb45764b9f896a240257dc635062e182c57d4b9d8bb2179c21445a38b4619925cdc431016212b25ccc58d0a252e5e11182e106752e5611182db067d2e4e27c85cd08292e0e16d8b8297231eec17087d692ab114c4aa4b8f88a62b7a5c6c57b0ae20eda5c5c5db0a092e264478859110e0fbc23a84da970f21441b8887e970b0ffc20c4b8386720cfc11089b0970308cc1ff86a496ff138427c4b7d8b9a145a5bdc5970c5e198a5bcc53916ef183c5bac4ed0a3d2dce15382ad0fe92dc61fe841496df11b442649dd861a27725b6c2dd05b61ee2422c345068210523c9c865108a1e4c48f4b6b861a27625b4c4090bd1248e2f7892296cf00740694b0d84e20cfc586833896cb17243118625077a1c025b1c5f311252d863058b5f84e20c3412d4b5d90da0eda5adc85d076d2d66314862b16392d5e314862b10cf15e44334b558afe2c72433c867143d2d4e2ff8a1096a30fbc26b4b4f8af21faa5a6c5790f9d2d2e1178b18937b1ea44de44a7877a129a5a4c2df05d61efa391c271049d1a1e17482eb0f710ef620b83bd0831129e3438723094d2d1e1a283410831122e1fe848b082d2d160498738968710641aa86808ef71dec3568512967b0b8c59e4b41815a0332560c35d158114d61ae85350a0915de31485770ca12cfe175864c967b0cfc19c830b03d92cee056826289870fa42df44458986111259cc38509fa2cde4b486f2966b1c4446084fc96671cdc27e4b318ffa0eda597c0ad019d054e0a9814d0f992cb638b86b0965722fc20d44c38176130c21f4909921210c2594c2e314292c9e09e814509252c961718b238b02193a590c7e3143d2c7e3fe89ba963b20ac1db4a15902a285258cc09304751dd6079877494fb041c08f402d805a076250ac64d0c9e18a43158589076d278e0dc88c6920b175c2f28426913f0fd426d476f87ea16fa3b5c7b708d6223a3b4c8a310fe116c3d747598c6e124a3abc7b708da21623aac755120a1e923aac45908da1eb23a9c7530f5e11b4428475388d6119c3d2474f8882110c30683748e8b17c444f473f8462231214ac3c9085503ee07d831505291cae18b85258c660a5a286c5f10a19148629085df0a491ca61348a7c8e3f0b544f146fb8c562c62370c3db14290dde1ed837686e70f6c1b9437587b60dd21b7c3d306860dba345c6e10d151b1e37086c68d431b8435040498e520122000c72900011a7e394869e8d871d6436146e98ed61bea340c76b0d011a563b4869480f31ba403c400f8dd2003a365c6e90d951a963b786a48dbb1dbc36e46f78e561c7a37ac72b0ded1ab63a7873e8d571d3c37a45d38eaa174a354c7570ba51a963a985d28a9f1d142a740798d5a01e2024c6ab00911a5635280488d131aa4024400f8d2a003a000c6890001) (ReplayFast.packedGroup 6 0x4cc52e4a3b8c1a14f451d42b190460ac43ea491b840605ea2c3c587123528a6318860916d1287e1578288941b0264206493588f624d20e2c575038925fe186833692d710642e684f88dd717142e78a1f0c3116be506880d0b5e206c37588210ce60324411896b08d6115c3cf8819061a299447a86090cca167c4bf496b941a203437588210b5e206c33980c9104625ac551881f0bfa14ac30c875d1596205c04c849d17fe194c0c0829f16461f624b5c229102a0994135879f061a182c2878a2902d225aa565c6eb1042283440685af103617b45e982e30fb2060433980c912d2268450c4aa3941a20342d7881b0ce6208c37588210192295e303859b14512656307825e89c3138445d42618506089c10b8ad9159505ce11482770c1e229454e802915b20cf4130813502e525ae47a89948dd716bc33b881a8b5f1bac2d74931805225aa375ca0d101a1bac135879f02da0994084823509e2205459e87d9126212045518531102124c60b688151262143c19e8ad90616295a551c181057e1bac135879f08ee120423e88191022205c1a68099180e1c5438889031182302c11f4a57804603c407780b9015617b426d84d507e20fac2628365148d24c640a8227042e2b6458346eb941a20341148a0d101a16bc5b58c1114ae186440a8aa3103e137c375879f050605b46188a01067a1f6414f8181162e205c2308451102224c440c4b178896307c26a8405080e0514262830f162d1bae506880d0b5e2dac6088a570c32112c232845b102e20642f686eb080a2ca45f68c1e95472dac30c8c33186a05b43cf846d08ca116c4088817103214f455181f4986b205429d85b90b7e16541f48c35076d30ce5b58c370c312c5e40a88eb08962c5c50b8c32986f205429d857f0ae60edc61a88eb02da16743cf8a4908da204261ac44b09b613541f784af1867204422c881894af283440685af0212205429485310a56204440f83ef04522544524899f0afe15cc2ce83b711d62d442598a56982330442d7c5af104130463b38903141a203440a8c110a5214c42958811103e0fbc114899f14921f642ce82bf030223ac12084db013211ec40b4c11986630443cf4c33941a20343ae89690ece240c61887d9057e060411c82410b9e01ec04c84fb102e157c23e85ed120a1922618c28305c608745004c11941a203440a808b17fe06043ec8b290baa09dc12d8b3d061223aa5ffc75d12d21d9c4818241047a0a7c2e784fb0abe193a5b5c5ff0bf6206441180c916d516be16185ae95b7183c56d49fb8b2e26024c7c6270d46181c4c7896f061e2892375c29f057e27ec3ec435794fe1bac1ab4a1f915e13ea506c2b5141a304440b8099143e207c33d881b0cf220841f7852b04d215144cf87d90302090436988ab11821d744c18bff0692112c2328ba900521e7a50fca0d0a7a19ec50f881a985f2d041314a1f8cf219d441083ef143d30b613d81b098571d8400c81ae985309ec4df4c2784f602d40774c2584f62292611c0f1026a03b2610c27b036603c4076813512e9304608482351821307e2f68c13884e108c03d834912fa0902608c3230cf219d460f882105de303e2f680c90c99283650688110a62304415a82690cf6206c6078bff0ece1d744818969048213f403d809901160d2440b879f08fa1092607c81108c2205c22c8819080a11b43cf844b0cf6206c05c8c0f0e9d283640881810fb2304c5068817183f19e433a88211046189c2c081f4974311cc5d04a0d856a09a45508099069a11843b3875d120622fc50641f58bda19220f9c1f503e61452609c1810fb2304c40f46ff815a1bfa60ec60f02a1306e13d8a76982719e433a8821104614ec2c0821f15e5304626e84df103e30444108c130cf619d4064881b1046166c3038a2306e6306629d8a729827137c40f853d1826305e33d881a982b181c4c74c1387de137c40f8c11104219d450fc815104603242cd860714a6198c2db84b1143d304615a85ae981f12d433a8822981b08e4605c5cf09f92ffe30c86790bfa17fc410881f17fe2062604c58105dd300e2998c02980f0264602c34d12ad300e27285eb0a092ffe30686750cf6208c064881b17eb166c5114b0982c62c225c6c59509d6147258ac22904fa06b2570c59509d6147a55cc36b17b52ad60ca8ab494eb17bc3414a4f84ee06b2524c3ef0b7928be2f589ba944b2b9c3518a24943b15cc3274a1582be2b824fdc5ed142902ce186860b06720cdc0598a1c915314cc55c47858be227ea351c59b0c0e29d22d7c6790cee206c33788230b5e1a8c2af880d102a08a413b8784901f03f42494785867a292447584cf15fd1a8e186880c8b5f19bc4118679101a19dc40d85af103e0c34303859b102a199445483e90a76293a2d7c66f104619e440685af061a099455d45af902a19dc40d8679101a19bc41186a3102e1444517881917fe20441b68459162a17f430c875b0eca1c5c37a8b8d17ea12a421883f90b5e0f841fa83e909960e0c4d888a9069219942ea84228b5f1444517881908b217f430c875b11a20db438b84310b9a144c28b81f908061d744b48785101e16bc40e84f9069e300634086c103392fd633788230cf220345eec30d0cd12e36351881717fe1d9437a875b11a21c5c40a8677103619e4406866f10461444517881910220db422c8b150bfa)) (q (ReplayFast.packedGroup 6 0x13c5c14a2f809e28ba56dc04f15b525d60278974961b013c5864b07809e2cf20f6c04f03d90ede02783b695b3013c56c4977809e25da567c04f159d0c6e027831a9363013c4d848f1809e23c24e5c04f139525be027896e91f3013c47c48eb809e23aa4bdc04f12f5015e0278056914f013c4534a758fe20b0444d4a6f935620dc16087da94032c1c3e982b70f7d244e489889a932f118c4cb8b1893db063c53749998a7a0dc454848638a6e218a42ec53d10b9265e47e87e292971b5446fc26310e32a0c5a0486d85b21c7a434c9990845218e0c78c5490bb13b44a5482b88e21d1240ac29f04711ff65a7857d0fdd1f8e1a68aa68f530b5c328476381321ce2391c34907311aee1b684308cdb096c62082588c8b027435d43d9829e237a0edc1991761013e02781db07b221b231ac5df02f50f661ec863487bf0b6432743d98c1621720c8c19104e6265a027c04f07b20f7c41583dd845216ea1edc5f50d050ece0ca89168763090414f864e875717bc16f80a70e450a3e180833883cb11841a687630c31013e02783b10b0232040edc3dd07be19e4337882b17ba21c202ac0a11889013e3f1804f07660eac2c581db10d9014e2a081991629013e02783b10766219c0f28645102a0a3c41582a307b621a42af805500a619b43d489ed0ffa08bc42e832104b6099411c8c990da521763138c068f5305f40c08bdf0ff919b630586348c8b0a3c41586450c6a182c603428f902a0f6c43484df0abe0ec41d983d907560f7c49282290a5217f4147829f05ca0b7c32386450f8e1ff4117818109f61cb439b8903047e2e9403d80990f5221744c088710c4223dc1fc8673084e11f4431428f902a137c33680c914ea1ff41178181055213ec39b89030472099413587a914020a3a336c8150cda29d43fe466d89be0f7c1178181055213ec39b89030472099413587a913022804438828f8ce6218a0f2c28f03ca20ac3168301052d0a3e166882b03cb0f741ef866d0c69013e02a83b3009e16040e383dd07be0794166828f105619a431ac67510e1079631681e5105619d44388c070baa19320f2c62d0762014c1ec83dd07be0794438867310c618d40828a66959317bc62f404f87660eac436804f0b16076e0ed86791055076e2a082291591013e0e1886d00aa0ecc0e3817503b6077433c804f10550f6e29d83da809f09dc436804f035606b42a2802b067e05b433b88628c6b059c26b41e5860e19a207dc2d5038618d407d81e494ff21dc04987b08d5f0d340d346038c06200234dca7f0d3501de04d80870d5e01da654c8ad0d2d329e45789828e3f18b431bc5ed0c9907964e581e48c6b18dc01c8033076e18d438f48c3918609024eac11d0242019401f463785aa03fc31b89d4994b1bac11e4525860e1492651c1a50c9932863198c10993f16f41e285b8993b0dd42244c9b9222186264cc8c114312b962998ae4992f14c464ac34d08c225aa4c3c9870ecd324e2cb86688e9701243a54c91867e0ce411689b0991f15a41a68c4691c70b042b4818111c52a662b8850691c7187c54c88e30c85323631b80ff0531322e2b9864a9913314c12d817b04060c82643c57b0ae22d72642c4b508ee1352557c4ed155d320e2cf85b89903160c2ba8b5c8eb303fc3ac4b8b8bce2e2a63fc0c903e931e613b8abc974b09ac5d24b4584ce2d121edc3db07be1482610c53b1841315e3028c78918f0d0462b40138026231a5eac60517a92f4613b8bd098fb09dc6194b0b84ee2c2a1abc34106ad2f9e15a8be697470d145d14c458be20942222c61108892e961178ba4947f17c451f468d8a5a1a32601c60b1889288e3048a22948713945214bb18bd62ec229ac4e50a692b062bd8ac096a711445a94b218b022c825c6c53917192e462bc8c0296db2db45c845778bd615da5a7c581169d31ee3f183b693770b7c4dd4be989be0fec1b6844f069a145c5f4841898f3113c1b683fb09be14b41a684fd0e5a1cd438b86f511c210d41c28419015a006403d80ec98ef23dc3964c75841a247a639c34f030a13f2638c871076d31be26f852d09f52f5638b88d117aa10d2636c5df0baa141a5dcc60f177131ae1a6841898d3184412f4be38abe2f8a620c61116d52f463078bd1044e085c631439188920e442214bd18a7a252c2ef853d188128fe1af8543147d2c2e5858bd115b12ee629b8bb898cf0dcc2914c65809a00ac4af4c6395b21c3402b4c6185ca193a585cb0b066d2ac60468ab098bf0b4c44e4c5580d6315262ec18d0359316e0c687f498b3087c0d642138a5a137c1094c5786960d3c45d4c55805606c2629c25f0282096a628c43b04bd313e2e385c91795313631983170cc9174e21a86f70ba5312e1fd84a5011a1532624c6f70e69311e32187710e1e1cc45c94c45863a096a621c07b02fa09425becb7d0869310612d81b3004e2b6261fc4f311ed30f61e485be934706644d14c3b873230e61e48368986f0d544794c35862e096a619c30104b5307e180833698230c3c605c59f0cc91a3e347880a84970b9c1254c0787be0f743314bff8aa2169a5f6c02903692f4e01381b496d704ec05e4b69896218c43334b3f89d61654293467d8cfa08fa594c4a5171d01ae0d6806b03612c5e04c808b0f552c1e16182b5106d1f1e3e383b69597101423785ed15d92a8e2f78b3e94bb) (ReplayFast.packedGroup 6 0x24de2a2893695fb11dc57e424b832a092a69bc343068e144a69ac3fb089e1aea699c57915022ec25f4c52d17d127ae1fd8451082d064e0c989ea9a6315f42df4d2f84e62c02253c4a70d4d33ae6298cea9a5b04240534031800600c2102c2050b4d34a6175889c8a2b28046948b7283ef07dc28a47098d421c22695c26b0f4134a60278a6e9a4f18b44e44d258ae60eda3f1c5d104621f8c340883f8d3a00821a0c345068220fc55387a2849702741254bad810e2eb45c24d238bda2562690c5310a91347e14f889c934714ec4d14d1d86ca2f5a4d1c4e513452eae1fc843e935314ac4d449ad81360d544d6809b17552e160438b849a170b646854d1b930620d2688c2971a220a6a68cc4ed19e1345e3f782a70fb1345638584149a270bb45914d11827a0412687c57316b52c862b98b209a1b32bc2154d0b81fe0472653caa1069a329a684c34d1305341e62b88949a0b06041204d0380522b4a680c27b12ea02d412f4ce99036013c3f449ab809e26aa4d7cce9135d33fe2f6809f084d33f65a9843706da213267ac54519e933ee2a2839a99f30d340c081a692cf00a44b34bc7845e2f1a67bc3f9086133d61f9839c98370a9460d4cf386be14fc1ca4357877e0d5a678c62d0bda17a265bcced196d33be0c589cb035533b63398675106133ae4ba81aa99d302d40148ce78a8a25d40d94c69817231a2672c0b90c2226ba5e3cbc714351ea631687a8941b12745064ce386da1f0a60dcccb0fe512ae2558b5295bf127404c8ade951716bc40e49ab9356202415d87d6936726cc3f982a30fad103e1a68969117e103c5454baf975e2dcc4044b778c5a192a06fc27b0c1e097c62980de955f17d421349d184e613b40c68c888c07028c4e845f987b2180c40543d9955e17f42fc8cc507b2306c3d94aaf96ee2aba670c38500be007a25fc4bf0ccd337e417867b10fd33760c087e8927f0b8c49f4cdb8cf219ec4464cd98c5e18c41db4aaf8bf617fc44383d9155e1eda66bc3f315cd266e05a899a888f18bc22344bf897e015a66ac261036533360118ad8998705a40ac8056988b14ec5fb4bf58c6212ec33149a58bd6065c4d249d388e6274a5c8c02300ad2abe05c8aae81bf037c569c97511492abe13d85f904bd26be13d825e80e716dc03985b8932f22a42bc8b9106e60e2c631476b80ae2b3c38645c3959e0542231c4a90cd10f96567825a87b309ac1f28ad30bfe0f941ec85fb017e17e4555888717a2118c43e846f080a14ec5708c6511d6170c55685c5895e31c22e1cbd10a76319447582770e9e02ec4b788a5005601b426c44638bf60f9413b85f9155630cc41180bf0bfe221c5e8876b08c6225442c85c30b8a265a3b5c29f05562c2c3ea446384ee2f4443143e587b2170c2e2876b07ca331455585fd155e22444d7887916321b544708463162221524d7c3e507b22aac66284b50bf226ba557c3e50bfa20d45578b6f8cf2225a557c5fb1765292e31386628df3166c37c4a4588ca2dba37cc53b0df11b8629386e10a3d0f965bb83e4947701ec21246f98df2288a472c53b11c90f961f285fb12c320e4489c67911350f961ec85f907ca189c5fa863919850f962fd80c90bf617fc443876b07b2170c2e285f9148a21f42328b190daa23845538349122619241f2885908c6225429b84e512c10f9623a853d06e228ec1ca8a4b0aa20f9463849138bd6266444a846310b11dae2fd876b155633141ec85f9188a17f441a82a1199a207a3b5c3d90bf602fc2fc8aaf122631143b58b73199b0c5c4ec4b73846a33345b982b71019333666688368ed717fc41782b70ed52abe1ec85fb017e17e431c8aaf188a2fd43b54ccb99960ad415087bc955f20e415982a10fe22abc4114cd38c4e02ca668c67b1069333e33d882c988b08d42f185d70bca189c3198c45106e2dcc4064ccd85422082665c80d05561efa3b5c5ff0ed620ba664c2e5161533162fe85ff11050f6666283d915a717e45694cc78a6e139451c4cc58bfa0f646628b77106933162fe8cc50cf6222a662c3d916ef14ec2cd8b76998714ec2cd85ff110a189c60a85210d460c741b9897514491dae2ff85f90ed62212660c31704c51dae31382b505421f2c40c83170ed632e265fccaf0a1532f62028caa997713942f44cb985b20a624f6c2990ed72dac13143d98bf602fc555876b0bfe221c65c827717a221641ec887d012614ec11481ad13da05f444a85310d5d0f662fd888f07b232b633b889a87b317ec06485fb0bfe221c5558cb917a209dc05f876b111e14ec11481b3195a0064015806907b20cfc17287d4997317ec65bc75f111d32d60c78bb0996710242494cb188ea13622c2c5eb0b0932be1b083b68b0b16144c94cad8bda0a7c3264a458bda10145224cab89d217a264cc59b144532461f78c638b3614e42db4a738a7229ca62fc6330bd1311615b82a11042273c2f44815920620525aac57316a9310656786670cca12fc610c59f00ad0f662e283d8816702cc4c048fd91fa118a603c8890d1a222a231c4630fc52f7e3178b5c91cb166c290482b832e1394472455b8ab605ea07dc4051055013e02780fa97a3013c5e849bb809e26ea5eec04f192129760278a5c84c3013c1304b83809e318a585c04f161505ce0278172944b013c5124b41809e3082584c04f1611263e027898e967b)))) (q (q (q (ReplayFast.packedGroup 6 0x2a146c98da388ca19d433c837d113615fc2e2c5730b8a157c2bc8895161e216429889471b3314c430c88af19292a161be86750cf2226c479c1a50c910d661508235064607241778109002223cc0ec818106b123ce02e88f291bf15fc3e3437d86522a1446f837d05f219d40d2826701260fec1ec84531b7d337e3758a6a985f36540664a8588ca0ca4617867511be06941be809304ce0f6417c83230c16337c3328b690b2e166c1db88830b0a2204131852b015a2a1430c4c2f8cf630ba674c2b505660a8467487cc985f0be433a88df034a2764304837d0126099c60a888b185e32ce1ec8a830eca2aee30c8bb30a56222246fc37d0126099c33c82f908ca2aec2ee8dad168a1b5419488de957719e4232837d0126099c1ec82f90c1632cc3e98abb029a0fec6de4cb38cf20be405f8d991577336c33c888505f227624ffc9d919b50df61be826505f22aea37fc4bb19650df64ff837d0dfe36bc4ff837d0dfe17fc3058675034a114c1fd82f9017e199c2548da30f7605340468dba9b470694305840b0cca2da42cb8da916611bfe6d982f90cea182c2ff81a508a60fec33384a90dfe28441948717165a1d6c0468310922b17bc1758ca286fb27fc33c88090c16114c33c82f906fa175c2f988930dfe17fc33386650952166c48a8a108dff182c37f437d8cf2182c2ff84531b72178c318862f16ba368c3e9808d0dfe353435886b315061c5c45f8765158a255430c836b06fa215c560889314e614ac44b4da39b7219e422982f919b618bc3188b5d0c1617fc6d184a90cb612e413180ad14221c5c3ad86190a5225d464f4db98cf217fc22983fb05f236e43e98dc1829a02346dfc60b1b7b199c2548dbb96762cb26dcc67905f202fc6ccccdb1a5f182c217840b1b3a012c0b283f50cca2da42cb8d9916b9245644b87170a5624524ffc2f913fe34bc40086750c1617bc0d283230cca165c66f8db796d20edc6dac57f132536ce2f782eb198134be4ff8d2f05f219d40d289d91b5d36c61fe841693ff19e44048679110a0be430489fe9b5f19ec4014b2b96561d726d6c6270c6620826d5c13f09221302098c3d51b4104960988124825b30145e78d34824b04940968b2c8f1f217c3c74da987d219942cf8667097227646ce88a71b3300d46cc889e9b4f272c2dd4da5896a368e1f4866909ae167c4534c9d914e23724ebc4b50bba17944eb8c9c9b430f4c5ed885e9b3f15142424d9d8cce199425c8c209b37098c05f80bc9b3312146c4c9751b1129f601a8a7c9b2f199c490c491124136560568a3c9b273574555478f90821e3c48f4d91809e1f526c7c60b177d36363ea87cd0fa232643e54bb78be62eda6c5c34709f930de3de87f31a2629a43ec817d030234cc40e41cf80ba073c61b4d89804e01d26c3c18d1b0b09cc6a34d83827a098a320c6410835347e68989b29a2f09cc68f49e19a2e0aec4f044c3898622f24e1c62b14590d761ae89c2930b0a042a289849a8b21340c68d449b0318a41db4d7f89f20f0420a4b71892e2dc24dec9bd0c9d35f60568d5a839f1a340e78d08930b00a44c24c1d8a5614c460e88549af709d44df4d798dda1d6a3c2c53f0f0935de1228d75848e351a6b9c41f019a0cbc058805d041a23ca697c2f91a5d35c62118d6f86b60eda6b3cd67145923f61fd88fd16891b3e13989f682a7054c36787cc9acf1794314862b1acd107e20f8240938715ec284470384e6270a34ac6950e060f8a282c57b0a092a662738a989adb35541b283c903d135ae0ad80e319cd35a60ad8c26972302d45c84d4584f635124b2c02912c91a6e34d801e9acf32bc2114d659aaa046a4dec57f13791c4e2fa87129ac706346a34d618a5e14ac4294017802e005428b474d8e761c64289865717b51b1e363874c9abf159c27c4d2984e634a26aec27315f1356e139899499fb11d41ba4ccb8bd617bc40249a599961eea29bc53713491dd63ba828881130b6416b87b8801f0224007440f88ba103a66ac60f19a907963088cfc806314c40f24011802200c265dc5f119752b7e2268ade8b87182c2e14d598c1e247260dc3231835355e31389b88b0f17ac2c343c5878a193a3f1c0110fc5003e1a7800e978f0f645e34cd584ee335267ec5ed178121a62f688688063016c01844e18c0a33f21a3c34709c1274630789d09977183c65d4c418c16310242ec60f10b929ae1ec8a6a975b08c45d642618c1e098237cc6090df12fa63028be89a6b181469a49a38bd6268a67ac02719e9084e30282129837042460d4cc18c4e193265cc62d197120ae299882a98bf182c62f458785c6161a0c9c5f303252ebe1918bae97eb18245fa4a3d8c163302223c607088d1ff63078a3c8c8b13c43fe43b385b60eca13fc27f0c8932062c08c80990f15e46434d5587960d924d2c4e51349354e0438d51846208ea6a7c0bb00ad35360a6808d019908461088056849709cc12544a78b92129a552c3fb154a1c2c53cc36d0e2e29e412f4b338afe0eda017c6290c561f1a00dc5bd0b7e15cc2d3400f805e060c00d800f1665351e2a28d4697a715144ba8bd300ad352e13288cc9a930ddc1cc4d4792ea06b22c7c1991a65153e2c7854e9a8b151401481b09a87008c0784d4185de193269fc5eb0a8215e454085049a7b128c1a88414926f120401489369a77177c2ae4d3986ee) (ReplayFast.packedGroup 6 0x2a843ad871706fa134a02ec5ff07f61194046814d000e137c29586190eb61d9c3ae88d10dce1a4445f8b81065e353406985f900ba07cc05885c0883319e4318862f16ba12d407986790c6218bc5ae84650c16225c2fe88b50832157c6438893162214ac42b8619115e1a3245ac4b5159e275c334859f1a9d1dbe008867908ca023453e88850bfe2a5c02583f512ea1dbc66b8ae510ae224c298894718091dbe008814d0c16119433c8a7d110a17fc54b804b12ea0fd41fd808d112e0ddc542882116861dbc2a3840d0a5216f433088b48a8f02342328679110a0fd4003814d0bfe012c4ba876f169a0fec24c84a3116a19842a385bd065e14a464d86e4916b0fd444285ff08ca102c05f8663024a134c2d48069090a0e641a489570e2a22fc481875d168a1864404852b04e622d4449454780b217fc423886b0f2a12c41938b5d190202c42a38c750fdd2d362af857b0792224c26f852b0d6a215c2a28ad68edf0fd420580bf0ede16ec3308d9f09a52d0e008867914fa22142ff83fb08ca370254bc60b159e3672542c8850c160c5c33384a91b2a2cb253ec0110cf2182c08484b513b232646208b7b063e0c5c53e88d516b929f633c88970bfa119404684190abe15ec588889310ae137c295834d09f225e46cc44198cf20fd444b84b508ca023458888dd10ae0dd40328aa1079e1d9c3ae83490d2222fc6a68419015a0fe42244a5393820e6237fc6ff0891235620484b511a90e46224839106e9232e2cb857314a616ec294820b0c32232c19749f386aa35ca4a5c68f10ad1bfe67e844281e70fa42cd853b193e19a44bb84d6802309b4008408980f62332008c08913e60224232894b01260f6433a80110c72102c05f8d27182e2d1411786cd0daa22ac38b88e10eba0d0407981310cf61864253887f17660fec4ab8c3f111103ce05f840b011211944a580111a4e305c5a286d511c20d0436686db045e264c33a81a5012618e4003867b10c2129c6da857305120edc07986fe811329f44a58675002206941888767120629a45a2864d13261ef40448181169929f653e8010894f188c31284a694fb264c2b98db50c160edc6db8acf0962059446e49ed846a2d1461b494b929636bc4a587bb0022182c4c98db50ae62cc42588a4b0b3e16ac45384d69297252c4f689f38cf61f32433c57310cd27b600886751229252e33a8011122a0c443ae8969034a102c4f6807b12961f0c3058b1107de09cc2c7854504a21f3c529817d138227cc64885bf06ee06841cc49f38abe15fc50c87c70fa212c42cd8a4a9297182c33a891506221d744b481a5129617fc139858f04a21f3c0be89a10061252e26381a50f96363425a8b7b12961f3c4d0868c93db25a445f8675122a06944f683590f860fbc305854514a62c443e589570692264c2bf87c716d20c7c567897519ae009c6a449ed969a19224a5c58513861f1a1acc53113423252008c3590cf21f4c66d880901260f6405f801116321b3436a88ab11671c5c470875d08ca186429488b310ae0fbc50388a70d1e22141fd89550692135c25484b90862015c1b58ad69167182c5508531112e331c4494011845e36b441083171a5e0044442476b897a199a347c3ef096a32c21bec4a91a690d6633c82730c1602fc3e9835906f917e65f88b4286fb300c442876b19b6229c25a88dc86b310bc5df4329875a29f2193c4a90cc210cc38b875b0c320c9629488b285f71514459412596a2121426a40118c1227645b48da517bd001e19286750cf20df444d80070baa17bc2f58895129619d41be80070cf2226c2f58895064617bc347880b13e6114c17c855f002216041ac87f0802319d433c837d1136001c323855f0bde202c04989f307f6114c191868f085e17e409285eb112a17540d2886f05f202fc3ea89ed10460bec5a286d50da622ac54188e10d921d741948327085a2a9c1de8619002213dc68981d90fe1016e117899c800f27cc22986750cf20df444d82f904da016c4058007150a157c2c085790fe222541acc18114d21b543698a831182353450c8da8800f0df433a826d13e60fec22985ff00b6202c0498125109219e444d886f0f2e1f54542855f19460b6417688230fe20bec5a2822f0daa1b4c4558a8311c21b243ae8329085a033455383bd0c32001c057838106b1016e4f9837d0cea09b433c889b034a0be454b814d011a328c169882300b612744478bb30c9222542af87238bfe114c2178d5d11320ddc29584df0c321ad43b3875d10b21a4445f83ef0a8a034c4aa80190e45016e17d826d13e6114c046814d0cea0df4424886f171e1c5434886bd1a9a034c088800300b6004a651c6750cf20df4651889a952f0df433a8679113634a43ea49f386fa19d444386791136069417c8a970bde202c4f9837d0cea19e444d85ef1016024c1ec85eb112a0c8c34786110cf6223c6d1894b86fa19d433c889b0c9e0df433a880b01261194191868f0cf2226c17c8db30faa05344a58a69168a060441182d70fe1252e347894a9b67024c23286750cf20df444d82f907be0bb441187f1168a08bc0c086d514d62a0c194852b019a36a644c8d93815a2f824f9c29f05660a843f889f310452a5e33d837d0cea2a5c405809307b20c8c3478887111e368c5424a978cea0df454b826d06fa19d433c889b122a1f5404682f9110e)) (q (ReplayFast.packedGroup 6 0x23444780bf009a014410381710e462e220a9c273034a2164298834d01e6069c555817d0a763152092c52b0c3103ce29886190eba22fc4b483588123123c2624021891a1312008c26d024a02441ec867b046a119400885d70baa176420580f309e217dc01081cf1116166c60a8663062e12a460b8b4511fa1b341938850804303cc33c812507f602441ec867b012611940a98011081602fc17d805903e62d1411788fd0d9a1b5445589ad0e2e23843ae81310682255c30c84f309ee2f1c5b284a70d4200845f341f38022024407981cf03e60c5c17d8235081613c42fb81530bae175405f85af103e1ef42cd81650cc6227c258848519220c962bf8d2485f7175c54b41cf8022024411a840b01e613c42fb812507f60f64232852b0c321d6c3b381cf12060c5c5a285af186d03ce33c867b002203cc44485eb111903ce33c809107b208d423280110bae175420582fb064a17ac0f98891062e2b3c2cd881d07ea198c5a284b11156219c3ae80f30b6d0c962eb85d50bee225c54b85330b360fd433185b70962321a17dc1250122024c1ec846502a600442eb851106ee0bec2f58a9707ea07cc18b881d168a1b5445588e10eba255c30c8aa1069214a456b885285f7054c28883770cf204941fd809101260f6423280110bae175454b81f3062e20845a2805b0a8e1b3436a88ab11661f4a0f9c0110bae2a5c02581530baa366a092c09107b219ec0a9887f08ca00442eb8a970cf222142f58881024a186429585311106213c2cd82fa824b054c0088679110a17ac44080910cf621fc2eb8a9700b2210404984650ece1d744818691117e2c645348b45030a20643f18b2f1479024633d80110122200c2f78cda8123147420c85ff07f611940a980110bae17542ec840b017e19e404880c10b36198c33284a9063a07cc04681250f762a5c4538325113e1864242875b064f29cc38b8ab8824b17542eb859b0cca198c2ff812483e717542eb859b0cc612a42ff85d903e62a5c19286190eb61d7438b88bf17b630141b58a730ff107ce2ea85d70b36198c33285ff07f6049654b8d7d064d030644b85ef100d024628e84190bfe0fec23281530022175c003840b017e14ac26f86190eb61d9c38b88d1039e1b9c098831d0b52023404881f30bde1fdc3dd8a97114e016409284a9018228420f9c091011a00442ff83fb08ca14ac26f86190eb6073c18e81530e2e04c43b386e711a219e42eb8007081602fc42387d3152e016430d8327018303040f9461b914e04922d4c011083217fc1fd84650a3a14ac30c875b039e054c38b81310eba22fc3b386910dce23442eb840b017e255c60283550c3617bc3fc8a9700b219740a385a88cbb22fc5a384df000e03340f9c32f03e6004a30dc5ff0022119429586190eba22fc4f58c0507f61d6c0e78317063a054c28883770cf2175c2ea840b017e208442b8a970a8e1f4c45385a9824a198417d451d802219e4275441982a6004433c841889d7332c5b18808883320042f78884839f175c2ea86670952175438b8b3b0865073605f8bbe82a719e400885d908ca07340e783d90cf622342f5888902a6166c60a8317182e2d14455875d0c3214a4298851d10a1054e0e783d90cf607340088679111a17ac444884308ca175c33a888b196614ac620861900b21d9c3ae8903117e2c64534818503021f8c3f48d1302a50df602b831b1815073e0e681cf1b5d07362328679039e00442eb85d5096a3264511866706fa16342cf8141015a015c02c84190126073418b84eb103e2d1436a8a83019a051c46e44eb81260f64232852b0c321d6c3b3875d11a2240c34888bf1a6e2c6453480cf030a1f8a0e6c4b50bae32641be80ad0baa199c232831709d617ac0e6881d1a9a23fc5a244eb8126119444b8821168a1b544558a830eba03345508147129510662328809100e17ac2fe88050a5618643b386911a9a32743dd437d8bb6175437f41cf802217bc33c85f31126176c2eb85d519b6119425a8c9914462a5c44b858d07ea17f426f852b0c321d6c3b388d10d22144c1b58449015a35343e9816509ad0736511859f096a1f3c45388dd1881049e4868618821f0234594401184da004202ec3f314650046008805d19b6119409386e30dca19ec45580e51a9a02b40878c15062e206c5a28d5b1005049e008805d08ca19d466d81a5011a0534003832f041619ec42188610c16043c60a859b063a2b3c3318a2500b212a44288a2d132622242c0857f1a4a0d3429887e917ea069c106887f03060fec2ff80131659043e66d8675021e1b9433d8911111617f455d410f8022336c046814d000e0cbc33d8861111617f41be855f0b0215e43f48889041a14ac30c87670eba1a4435e88bf12d235340698a1912d607340e78127021d0df633a88f319b503ce294861880bb19d402e81a50c16004408489e701e60df42cd866309620edc2b984eb19220dcc293437d8022042402e8675034a03cc4f384650c160534003840b017e33141bb8a9707ea232c1db89c30962264c26988dd0cc616a4242806914a503ce4f3860b096a2dec1db89d9062e0c7c46a405d802219e43b785e30c3618c43178dad16ba1064442805d112e0df432e80f286fb166c2ff83fb08ca02340a686690952364c596405d8cf222141f4884710d61e5420580bf00ba224c5608857090a) (ReplayFast.packedGroup 6 0xf6403d817d04821d36455875d0e9711ac30c419f831a1fd40c7883302ee05d40c5849f08420a7c1ec807b02fa067c263874d048222ac3ae8759013e1e84339846b0e9620e23acc4c70fea0f6417b82ef196e1d2c22b882f080a1824678474b8e9618623a6c7f504d61e840f2c09f196e0bbc3198a3d0c160c5c536419f831a1fd40c781770316127c210829f07b201ec0be88310e9a1cb439b8903048208fc132826b0ba208bc3d0880d013e11f417b862d03ca20bc3b7883506ee067c413886908b2178453c419f831e00a41ce81b307e2170c0cf474d90621d3404f82f70eb20bba3b7c9950ffa02d468183728eb318b423e88330c92157c50c88350eb221a42f0840518cd1d660148d6b13691d363fa8833053e0f6403d87a1014a09ac08b824111561d743958935104d1cae2368ae88d43112c23d86190a62209a24fc5f1106617b42ec8421031a1fd403d818b05ee027c3d0826b093e1caa210c6a10bda1cac21086a10bda17c441985d9031a1fd403d849f906e05f40c587db14de15a412086d3118228643ac44218d4217b441b85f1106610842ea818d0fea01ec132826b0f42027c3df818b02ea097c3ed80d5093e1cae3918838893f170c395880d11c6127c44f88308d431a8441c874d04ca06343fa818f10660f6403d817d0f0e20a4695809f0f7e062c0ba81770fb6182c2e181530e560afc12f8a9d106a203405680b9104e08bc417823f08b20db436686d30e2e230421a8a190b52100c2008563118d1d360c687f5031e20cc03d817d0d4220e40c587db02ee303c53782410da623043a6474b8a5214ac3a588348d431a84391474d8caa1d343acc15310691d3650c855f0ad220dc064864a8e97181c51c47238cde20da37fc62d0c991b8e2378bd68d5f0eb41da858a8d43193c326862b16a918064c18a190692157c2b488370bda1a820cfc1a1033e05f44198839106a32dc30086af0dc5180629584df0c02112c23b847d090220bc41688271a120db44b4874c8dc7308c4ba46af906a32dc0d0819f02fa20cc295807b043225d447c86e30d5e309a372c4590c311abe225847d090220b435788268dc705f441988350dca32dc47c80b51ad203a423b847d090201ec41786e310591b963d0826b18b51b8e4138d0912f23012354c72d0d9a09042088c0c8d4307d42f284228cbb12c446e461b8a6209ac2368a6a88bb1504698440f8c16098c12d80ad04ca10dc566861882a7182c29d8a38810f0f641a6845d0a6218640d3875d010e026c4b48153081d17e605185f513e1171609a80bc8b53346c419454784e6233228ec6310925041e20381068a1715040da45058452143c60188ea89ef05ac6618cb6894f17fc1b6852f0a2d126e138825a824f11642fe812704250a761eb874b0b2505e60bc892105390d0e1a183450869125630480e516221be41ba4419800e104e33c887a86b315ec2df43418c1630d2194c407076d0c9e25d86fa842311bc50b406b80d608440d641cd8c16073215eccaf0a090aee2a0850a854f198446e42a58ad204960c08c6e81cb11bc5cf40078cea0394003812510160ad415982a10faa1fc40278822839f0614462412581ca001c33a812510460a9c152889b13d21f52092c0e5000e19d409287d5057a0ae444d81910fe1049633a80e5024a27a444d41258cea039400382bb009e1fc2072c0070646049407281cf18362692112c4bd101d0396112812501ca347c00342fb8bf220fa112c675122a0392092c67501ca0694003829f024a0c5c14c860b1b2d049600381cf01ca19ec6898124839f03944f78006824b08942ed81250fd20acc4014125853e0f7c0928a1d0afe073c5904225853e33020e7c2b31661039600380e50c6627845d785d7053e2ad2072c00701ca073c1128821054a1f4a112c2bd054e1ef20e7c0070646039450081cf0fa60ae43f78809062e279405f8273138e27fc5b541cf800e0a7c15e82bb15ee1ee2072c007053e03944f0867919b62a5c0258165044a0fd41948ae316ba12c426b4153893612542098d8a81cb001c07289aa824b12c43ac40e581ca17541398c3481cb001c07289aa82430484032811c81cb345c003401192ea16ea003c26d0cea004407281250bde202c1ec867b111e17ac44a81f310b20fbc00381cf0faa0534049846510de15144cf87f1030229a436a86d111562a0c47086e50eba186429588991332054a0f9c3d908ca14c41a68619141e1d720e7c88f0bde202c1ec85eb112a119468987f1030229a436688ab0e2e1d7430c85290a5614c444c885915520fbc45384d7171212a45ed836b152104960088675122503960088675024a1f540a680e510160f6433d888f012619e444d81a508ca21bc0038a2d112a03cc42c83ef0a8a267c3f8818114d21b5436888ab15062384372875d0c3214ac44c885d02a7221c4f98954824b004433a80e510160f6433d888f012619e444d81a508ca212443781091a4e344c516812510461fc44f68895110e08bc36a890303020fec4708a6b154e129c27986a8824b06944f385c50c91039633a80110cf2226c0d28465000e0c8c05f867b111e163c48a88950faa0534046815306f20fbc2a2864d039e082c19786e501ca24446a680ad1ab622645558124839f0b4c139858f112a24542df85bd0abe073c00d860f1aba314c19041cf8faa))) (q (q (ReplayFast.packedGroup 6 0xfa41f783b706ea270c49b88908ab714a45fb4215842a320a1adc21713de222c486845111f2220c181c59f1445085e1ad8879042e20d42ad8303112d156e10b86791069081e10385a68a7b27ec1db44ef88ca024c1ec872b03e60d343ae88bf0c8236621adc7b3000e20d410bc277042e20d45b78217106a13bc181c5ed144a1ecc044880706b61d9c4818303103e349c37f862d0fa20b5c516808b0fda22bc448435b8cea24d2181c089100e28943d98ba514361f440be8d131a6626aa10bc4ef0112201c10b853d0bda162210bc9ef1116197c47582170ab6225c18185790a821c0a181c303103e13bc3d98089100e27bc445865f02ce156c44b8b250fda17b4475821702ba08bc44881810c36215423d854506b629244a88551076e229c691493593de222c0448807144a1ecc1ec885d1766215439588908cbf27bc445865f0606207c2778089100e28943d989ef11160f644ed82e50fa22e94455875d045224d442a846d0e56186444885290af21c0e69f8a2d0b7e0f0c4be430389de0c0c38188970bda0b3437f47038cde2b1c44c430393de222c475821706060cdc166865f947a225a277c87909de063c32f44c38bd615e454089510985197e27787b3000e20d41148541035913be3d98007106a02244038a25112213bc0f98855140a1fb432f817d043a15140d6465f8f66001c41a8a050fda08744e388970112201c4488a2509de07cc42a870313de222c53486d507de1514541865f0b7928164e388970112201c3d98891144a13bc0f988550e06001c41a846513de222c2b4818119be29a429486d504522a0c524865f940a19bc19e865f1131271e04488070f66224451284ef03e6215438185dd0baa001c41a846513de222c1ec89c70fda060453486d511562a0c3ae86190a5208a41f78a49140a0cf432f82070035271e171864c89df1ecc00384ef10691c0e3d98007106a294c277c29f13de222c0448807045213bc19f870311d61f4418189c694a722443d98007106a2894044880703e6294c42a4a05828e23ac21680191409294e11489ef111614144f28a4b95b2096a4f9c089100e08bc4f94a3d8cde28e62828898871b27bc445838d19b128963d9808904d6201a50bc60b0c4e0c343334a15951e0b944be864c81bb330c06e897287cb182c13d802307c9283e014828303691bf60e786fc84430cfc19c822112f516260448807053e193437f864f12fa207c2c482a90fd919b6180866d14cd0df631985d506f9280614188e2897f18244d884be93ff0b9450a49f984d614c4375861a93e7278440f49f1845e060430d49ef8cf620d413b8673157a22624f2c3f3009a15144f249ed84ee27a654e8ad893cb16f45ff805c93c72b6401189f893c30b3460f49d98046234a4ebc2290a8229ea4e3c2ab103d11ce2028473084d0a36117828c936b17b43284999862e18cc30582d91972199c6468c29133126ae3f681811121269618b8c28926f14c449b8854933304fc260498b87de11ec679497d8c563602381c167067d0306304866481131c0c0448271112e0b7c11a80c111391c0e04482710ab719bc33b88990a0a222a277c3370672086c475443389de156c2f4409d84e22332044c835046a022433c80c0811320d43818879000e1ecc4be8cd11116022431389e7152e0fd4025816b0cba0edc2b985970021022641a870310f2001c3d98275011202744664089906a225c3818879000e1ecc13a897d0c161f44252898b0c660c5c4e38d7b015a220c662845107f610cc04489ea88671c2c38b84330952199a4c5c99913160bca4ccc8350e0621e4003895d0f65262e41a870310f2001c3d9827512fa251e2e1804b004633ba381c83516de25f438185f519a2222c313864d0c920b4c2bf8573076e182c258894716d125f647f883492f317bc4a5c2751315251e18f81030df524562e1802304ea08ac46c491184f615bc2e1490d88a2118433a888310aa1a3c44c453d8a7a225a484cb0f095e35bc314857303e919b613b866c86b70d6c1f3839517ae0dda47fc675113114f616082c3055a1fb43e8804f103d01fe03f8d50836300a429e81b084a71244129436987960da247ec3d9045e188447b48e3867e0cdc0b4897a8ef71dec32c85cd121123563108289141603d407b89e291a72b6419e48cb880610045d188c71abd22d610988d318dd1dee3bd8658854f26c41538af4835306a41ca472f8baa1cba376c58d0dd9168e31785a291670f642ff8800915f0acc682485d88f603242f681f513ce15cc1db8d2308f603241f784d309b604e42f6864d1aee17b423d80c903ea0fbc32684db13ce15cc42e847b07de136c2698139114e09ec05248a78a8a25d40d980290149217608b8d23076d21062f2883f88560a541b2480f853e08e4120822f0116203416c87be8fc71994101855c887310e41b9437d86360df4333813f05311dbe59a8c048eb325f411f46a187e616f2300c2cd16ed127e1178181055208e2210c4b114950796305825b153a2b3a0cfcced019105d624f8421053e06343fa807b02fa063c0c588330fb6067c0ba86010f420f64135824111561d7435081e48c03027c23e82f705de18b42a2864910d2101c5aa41e58da62304300853b106905d60c6817702ea062c24f8421106207943d0818d0fea09ac3d0819f0a5206343fa8421053e) (ReplayFast.packedGroup 6 0x18ac3148ac1076d294e13d81b094930a7c1718cdd0eb1290e155823e947b2e1404d834688e702842394a3986da18145628c490d191dee481849e85fb188417e85910ef5289638b88d116f9288e113866a942b070c0278d1091ab116454f42af855e2352371c5ed0dc52816232861893fb0b944dc8b570c9d27c615489f093e711c421f49ef81162eea37fc2d30dfd148e2a283f315ad118e29d85390a45103e231840e93cb12a432c430f8b3e0c3c33446a7894a02641618511047e1b5436888e10ee2153635386428a23172c2e8854c840f144410349d18a222792102c5110409022660c8088836306c4044415382a602222d4c5110b510e46288839091cb2394044490f921e02224e3cc250111006e288801a936f2f8404449ab96ea02224d1cd5b0111265e6ae8088932b2be4044498f9772022229bc5370111254e68c8088926f268c04440df81be022249ac995011124864e8808884c30984044490d9ab20222484c511198923762888c069173335c04448a9988a0222415c82b011122965698088888f111c044489f98c6022244ccc910111225e65d80889123265c04446f98df20222445ca5701111ff63fe80889107335404446e18dc20222431c863011121e65e8808890ab2cfc044417382e60222100c511040120d65a08088903f2e34044480795c202223f6ca4301111f4660a80888d471a8c04447b3931e0222381c8a90111197656d80888c1f2e1c04445358a6a0222306caf30111181e5bc80888b4f2aa404445a595ce02221b8c371011116762ce80888b431694044459b8b4202222cac5950111146628c808889db13b4044455b8c0e022229ec60d011114ee29d80888a73183c04445338a720222293c5270111148629080888a3f147c04445238a46022228dc59b0111139628d8088892f139404443778a220dda1c6c5110b4d0dd6288837486b7229404443078a660222060c3070c660302182c5ef11710a9e2f78952842f15c42db411d845215042df40e7892e36c2044c35b106a085c4f7888b01121fb40738c31112d039e1ad88350cde226407389b10609039e08e835b106a02243f682230cde22644f7888b042e05b41fa88dd15c612c41db8583006e0a9c03a80e706790c164f7888b042e0d6c41a816d0f650476337889901121fb44f7888b042e0d6c41a816d09b6135440f889f07d212c402b83b719b2165c2ba81c11a763042044c089100e047444b8305071a21e404c87d113de222c10b835b106a19bc44c870305060c344fe411d823a02244038305071a21e404c87d100f60d6c41a82170bd6285208ec089100e0c141c6887901321f4403d89ef1116085c1ad883502da047423b853d112e0b94547864f09aa12bc692453d924204760448807112206041c688791106047444b82c10ad214f44f7888b042e0d6c41a816d0112201c33784511132207c44f855b12de26c466f8265067914f61ad8835042e27bc4458089100e0f642408855006219bc1328a38823b02244038181060a0e3443c80990fa201ec4f7888b042e0d6c41a816d07b20b94547864f023a048c50a855f0baa14f42408855006209944ed453d93de222c10b835b106a05b426d84d500ce124409f8057076e131418785a2871b14f444b890d071914f6484838c860b0224403865d112206044f7888b042e0d6c41a816d126a220c1c6887908a20c1444b82c10ad219bc44c855b19be099428243058cba24d4441838d10f20224403889103020d6c41a821713de222c58d8855180a1c541418305120608fc11489f2871b0e344f7888b042e11f41ad883502da2ab458d897d03ea21a42b98328871b085c4f7888b08fa0d6c41a816d112e19bc44c838d174e2ab429e4935842e27bc445847706b620d40b68935126e13641f7837515f924de4f7888b042e0d6c41a816d096e25bc5314935842e27bc445847706b620d40b6889f06b62b6441a492193de222c10b835b106a05b43378c85113124262a08908921b17c410b89ef111611f46b34909842e27bc445847d06b620d40b6866f11322e9c55683b70ae2165c497465d86b620d410b82830cb923fe4b78331160923ae1db88a78ae6192240fc4b909a91ece531870386b608a441a465f843a0cfa182c21706b620d4141829f13de222c0b68089100e0cfc19c896f043a0c143f682a9103d19761ad89d7106919061148a7a8b1330842dc455b842e27bc4458531126e2154347837688430c5c319866712420a621adcb6f08420d6c3f682d716450d6e1ad842113de222c31681f50bda085c23e89e7145a15cc1db8407084621a401489091a710d6e43c867511321084316858906b6022440389ef1116156c3e880990c5a085c54b831715f605ac32e83b70b0a2a344488855183a33e22adc55b07bd108621086750c1622622adc55f042e27bc4458089100e0f642bc89b7112221540c08030884310844f7888b0c822154044881f0b12156c0e48323042e26dc177864e8c830224403881f0b12156c320889103020a84117853114d6118433a80c903ea21e2320c5eb132623fa210c21713de222c2b9857f076e23fc25884210b3e16ac47c84d68b13022413488068ab719d444c86270fda02244038d130b021f440fa887901321ce4455875d011227bc44586270b0207d443c8217100e0f641ad86190a52156c2cb821f0b7e)) (q (ReplayFast.packedGroup 6 0x238e33888eb10052336466888f91c6223a475c18d0a762c52471c66f00e5233633888030bea063404e8671100609f411481ab162a1514070850e914313b40a9488d84fa245c12685f5014d220e0b48d4290ff2f7419b816913611c3e16388e28c8701cc321861f0cf2206c16388308c3b187465b8671122a200a30ec671100609d4039870f0c3e187440d8341111d1c3e338880304ea1c3c4668073110602d4338880304ea0354337888f12de143a387c7e900e622343e682c50ce2200c44180b910fe02d42fa85f310ea228444484a507f615a432187710e1e10541a68d8710a12236338880304ff063413f488380e619c4401827513ba210a43ccad904b119c6039867110851d4e13d88e5114a00a41b946718ce201cc31c8abf0f2119c63f488790ed21d4c578887511061b4c460867101f62222338c0730ad2060450c886106e220c44728671111d220e30887af04d601cc31c80fb1112127c40d8c7d0f2121e63d7826b00e61fa416086390ed622242b4818113f2337c428852b0f22218613b8a9d15b22652421c66f111d1e4666d88308ed715040398679106209dc32047339822015a32ec55b0a3619922bbc4a5191d0c9e0a2833882b32a34090c15912dd041628d866280e701cc401818d024204144188675111e067e3058d01122105ce29d8520824301cc4018273020a20c4090888d00e6200c2f7889d05d60b4c08288310f5e001c43a8d8f111a189c03988030bde1824324857f1a4a0c9c25d8260820b223403989f5100501ce4468073033e20c44d281050c5605cc132826b0f5e28b444487e9030218ac2f68791108621841148abf0c9a19244dc8a49052e223c14f855f0f9a206c2228a190e5a1cdc36d8903047e01ec04a8d2301ba0cf417c8ad900b20aba222c53b110505ce3f4817310610f764d8876b00ad05ce203862b0bda19343248a2d13720a7c166855f1112206c0c0849f0da6230450c83cb0a6205cc42843cb99be13fc2258bf284c3284c3334105934a067c039888d04c21ebc13587e910620f6413b810510fe1da466487cd01160f2c36a88ab15061d7430c822914fa235429588511112295c516429784ee0a5a1e5c7af07ba20c2082c2770f5e09ac2f684050c220f2c3b38903020a1f341728c7d103608bc154849f0476222403d85771a1904160848ba5103618b4166830114ce1c3408243dd84ee08a466489e10f9a2e9440d43cb880a09dc3d7826b07b208a466489e10f9a206c0458ba50d9a1b544688a830796112c3a983c310f215143148573147e2a4402e85b9111231042c684df088a0dac28943cb880a186453e852f0a562144444886708e228fc1e1c5ed1ae109864d2819f111a01cc3f4883107b21ccc47583b7195e35bc1e483cb078622240c088510a620d2413084df13063394396887f11a20db4289858d07b90986130865d02d219aa475c629075e17b44754a918a5e14ac4288a3f1111278e29d89e29413166402b49e3845215cc2ca85b88e6720c439985ed11d620c439985ed13cd272666180ee8e670a0c2f685e50e6526960cf8831164a22324ccc4ed132314e42f448b98c1631321bec2d91369067e039888d033e0df43f482b304d20c8c2f68cb70caa22e444484df030214ac4c9855f0afe349466f84070896304a45cca27111d0df62c085ed06f9183e5d28411915a1caa1cdc6270ab62a3a0cfc4ed02a6048633a888e80e722344f18831033e0484039839b082222842af887507b219d444782690b0215e43f488890c1e060440d8cdf006214ac42887d10d460c6c4ba88b88823157c43a8675111e001c3d78269082208ec36988c10b021fa42bc857f1a4a22245fa81811432146a1cdc9e319d220c2039c64f07b220c433a888f04d2067c14f860b151e27242f588890a5601cc45086190ece0ec448181810e7226443f4407390ea0f644188675111e2a3c44484df0a56001c3d78269082208ec36688ab11a21d74550861910a2112c014854500e61634289836b0735104611789a51035048643a89e3111a02643e68121141221d404c87cd07b220c433a888f000e1ebc134819f0fd227242ea85eb11120604547852b13321b4c45588c10eba260c208861893330604577899910352a3e28d853b00e52726418837d8cea264c447412190ea02643e6807b13c620c433a888f111a067c2bc8889151e206c2bf89c905b228741db80ff02420df2547c60f0b021fa2307c55f10ea0f6433a888f04d2060424f80310d9a1b4c428871711822864299855b0afe146c33184a90a4215cc1db8bf506d6183c4508bda80e719940398ace87631d9c48183b093c7278c135887508ca024c1ec888d0452332413b87cd13c2206c5d286d511562a0c3ae8a050a5229f42958a7b111129f629c835b04be00645974a5d92f60a62524c277045e206c14bc62d059a0c0414b8a6713b6307c0fe8a5c93c722343d7828310ea08a44ff8abf14fa278c53288f5067a265412c805701ba02e406d887f12be06ac2a0854502fa222462b885093c70a0c1148a8d150a206c11789ff0f9a026456c8023138e274442889e30a82222426f834d14912a3653183370612330a542c2cd140129f6141852914fa2144297888391062a06666899494fb08a4141802902e6257c4e88cc311a529ce15f8d0494db09e42874a6384f2276a52bc5eb0bc6) (ReplayFast.packedGroup 6 0x19d441443d787b2039425f8073088a14143ad85250eca1bd43b389030e2e14ec1ea83d307a2278c26188650a620e1c1c18349069a216c1eb86e3164a1e9c42f87e1086210dc0c085d1018608f2261c229098634fc4e18cae8a0b14ec30c86750cde14c4414886b10ca140e1148d3f1386278c65784c2888b0394132826b04d21e9c2228828897f19cc43780e50a3619dc33d886b1052189c4c043d787b214941eb867300e50f5e2f683d507a611f4371885f19ee108a181c3fb14550ade1eb83d307a2137c296834d17b108b626f852d0751084638b88d1086204c62e683a881cb039403982110cee21aa072c13109be2194072822d12c6216a116c13109be2194181886f01ca0adc11685cf097e140c3d344bf87aa0f6458c84650d9a2c4438b8da0892b001c42d40e58262137c432830310de0adc11685cd0b9e20f4021878b07aa0f4c1e883d906ea212c29783df10be1824072885b154211843b3876514d6240c37a823b1632354c1c380090d350f7e1f38acd11a90ade24a87e1056e1f1415a82c307be20a215bcd1310d60adc15688291026059c478449585820aa415f886b10261f142f58d2687bf161c4354303845a149409884df10ca173c26e849517621d9c0be8815145d08b609884df10ca099413489d71051084609884df10ca137465a413187b204c4432852b075223443ad822d105209a433c867b0cea1864435807310de0324108830310b617b442e89e710962b2c3074303800e11443d3885f060623e2108c86f0422212c42e868f10b6114442f422d87b204c4432852b07521cf43bc83d507ae08b4132826b0f4e08a455f886f0a4a19cc5428073102605b4310833d05f21962116c22d0a4a0f7c59287e087bf04c4432852b07b20ea4468875b0c321cec4b487431206060424f8a191026157c1ef86010f8a17b415f86a910b508b6437822d10d619dc2828072845b0f6409888650a560ea4468875b0c3221bc320885b0e7625a4064867100e61d2c22b87a710be18246088cc3097e08b45364671819207d442e8b250abe212c09287e08c83117c550845100e6212c588885e84232a8446a885b0422217a307c8d510bd04c62a0813104ca09a43208828826315041ec84950eb61d9c4688903075214bc42581310caa14943078503146a32da307c7a70c1e20a43978cb68c1f15e42f58671145d1496337886a826312543ad871707b221bc30785030f4e149442d8465162204c2307c6d100e512562a0860f0f4e1254039867b0cee19cc414886b10de08a4141830d0af20cf42dc859f1985125630787a707b2140c4258aa111aa216c42f85f108fa1254437866f1ace21aa281c541090200a41f78ba9073a0ddc37e886f0cea20a411489510a06283a37ec3ef140e23e4347460f87b2183442586fd0c1e01ca397c0070a4a216a37ec6730da319dc4378a2710d519c630082e510262e943e2460f8a4a150442d8007105208a4261886b0cde21bc282c2770a0918362368a9e8a4b262c07d837687cf116435d43a987a60f5c289435b9042013c3f742158dfa0ea2104c26b04d21e820dac22f14d503860bb8a28813b176428f4073813a03840da87cd00e61ebc135826d100620c41738b0a80e703841328073042906d610481b4843b330c5498972836b06d40708265042b02744a38cb6841306d4039c073157e210a0eeca8106b506d63d7810901c20274135826d100620c40ca83e681c302740c5876b111203844188525103619c43e6809d043a07740da827d0506200c3d7820910a2151401381ae836b0774025804d042a1dac444888f01c220c4292881b0ce21f3404e8bd310a206d43d7820910060f9e16d888c84130f6430741b5843a21fc0b4802303c606d42d9807483bb223c04e82150ed6222407088310a4a206c33887cd043a26c43b6880307ce0a0c43f88f503ba015c2cf820887cf02742ba8583076e18c44d8865d09be14ac2fe855f00e6187c3d78ba50da61b4445588c10ee21d7427c894d0c320d2443a844b0ed21cbc60884be842b223c305888f01c220c404e821d07ce085440182db04fa07bc0328b3c842b08542a288510ed6222429d85fd01c220c44478525103619c43e6860f15850f9e10a854510a214ec2fe876b1112223c07088310a4a206c33887cd013a08744d8876d1006183c3d788f500ae167c2dd860d07cd1db610e82db11ad18361e383f687cf223c07088311362085429d854510a217f43b588890a4a206c33887cd013a08740f781e905b6200c30787af11ea06f402b43dd915a2e9210ac76b1112223c07088310a4a206c33887cd013a087430682150b7216fc2fe859711de26c402b83dd11ea0edc3d783e7078e21440f7872b05b61d9c401873192062e921eec63107b90f6e16d83da8a4b027407088310592070c292888e8ce30274070883105c22c2a321c54517d9187621d849281c301cc31c8cda813b01cc31c809d0f21029e29c8c32813b19c4401818d0ce2200c053827d045202740d58b150a8a038419f40a7919a19c440182dd0c3a029c04e454d8eda22fc16284a50a9902764718671100601cc3f4809d0be622242b488cd10ea08a432188dd143221440be85451629190e3388803013a17cc444827100e61fa42b488cd10ea1cc43b8864312fe210a321c073053e0b743e684a50c850276338809d1005))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfbc37cc16f02ba1be239fc5f1153232fa397c4070e890c0e202853d06e227cc2998302878703242f680bf089611ac3ab845b07de221c32484d3080a15cc25783c28e030ec430c42178b2a085a082c55b02091bde31389228dd312c41db4215809a0e342dd40438086085234ac04314791a2602188ca855f010c157467f808622ea301c0430d290d1e02183468b83010c463458780861cfa009c0430025140e021891e897f010c33f449580861ba2247c0430e01111602185c08093010c024444180861a22218c093130e28121f5c04b07d6135c26d8477098910a625b84d687af0fa426d43d1831e0f421eac16f15b1090e16f824287a71f2458c879887a3178c5d8415982b2298a1dcc79b000e1f6a1d4ca5f09a50e9e25c8668874b0fbc1ca43a1860e06641dc8997066206b2193c48f091a17a2181c3ef08f612bc1b8881f1ade0e5215bc9750b49076e0cc8a9882630fa426940e58cd2031e1fa89b08087010c43586790cde20a463c886e808f135403884d280871cbc4148131018e010c25a8502808b0f0c26c88a6808704c40ed872f018e0c0c07287fb0bde1354269807107de0dd42208135008610143018427014205c2021c13103b6134c1f7884b060617f43978829074e0e941d08047008a010c42d8461056e1e4c33a8bb283b71cbc4148131018e11dc237849482630c0c07287fb0cf627d441440c7818e161c063830301ca1fec16f85ef0ce6330443740c790be031c098872f105104c6181860507aa0f4c098885b000e0fec22887a708621c7435681db10960fbc24084d2826304c419342118422134a193c4d3060603943fd85ef0cea21bc064899304230fbc2bc85ab10d2178433141318606112c23d847d10961e9c297826d04221d6c34740c7818e21bc22280c7060603943fd85ef05be09f4326809102720c9a063c4b109720c0c42f80c710960ea41e882110eb604c2108c60507aa0f4c10843d18c4e0c0c07287fb0bde112c228845b10b61e9c0508649084a15cc6b741318c4e0c0c30280e50ff617bc1ea83d302621cec3a089690dee2f6c218885b07f2173423d87450c92108c5f1886487530c0c294852b10ce25d4116c3ef0b7d04c618180e50ff60e9c1d283a1008e011402186190752137c3c98131105209b449387a68263189c18180e512461fea063c4b910be031c38e86ad03b5031e1e883030a5e217c22c83d302621bc41c18349070e1d6c30283d5086e0f5c3d380c70d1d076e181852f0c0a03943fd83a7074a0e84023804500860ea411684dd03b61e4a1ebc30310be181407287fb0bde0f541e9869b17b60fe442d80a1085104c630283d50e2e2344098869a86070e9c1d283a1008e011402184bf10961d0c43786270ab6146c331830308ce116425a878e860712fc42583d70ff61d0c43786270ab6146c331876905be20a4181867b09690c0e25f884b07ae1fec3a1886f0c4e156c28d86630d461dc43d385ef07a60f4442f88910bfe2194298830310b602843bc83f90b9a10a41a489a1166d10a65288429098211f23bcc4bf10960f5c3fd87710f4e217c3a1886f0bfe224443285310606216c05085ef07aa0f4c21887170eb6352c30c430387aa0f4c1e883028ee312fc42583d70ff61da416f8829000e216c05f874310de156c313851b126e2a3c331857f0ae60edc20384bb0962121c434476b84e202ca3b4c74310de189c25f884b07ae1fec2f7864c8e8712fc42583d70ff617bc33a89bb10511cf6586815d02de25bc307cad9066d12fe30784bf0889183e450886e897f12fc3fd82df0bde183c29983ef0c821cf2397c4bf0ff60b7c2f7872f0e7b19343158bcd076d1cbe25f87fb05be17bc3148c8a8dfb136432646f980ae25bc371c59d0b791b46240816d09b51aee3028a788d53181455242fd8c0a0bf2043c3d7010d0f7e30283de802b005460042bd875a0af210ec2830439056613c8158878711ec1e1469b8c0a1aea347c60511a9049e29681268ce3012c6c445058506220a0b4c169144513de13b89da89b311ec28244c7809a13da1cbc541072d120e2638482890f131c24343f7898e0fda260c4c7098101ce26c807289af135c03944d589aa01ca269c4d300e5136e26d807282d705ac039416f82de01ca0abc15700e5056e0ad807282bb057403944af895e01ca0b6c16d00e51336266807288df11bc039447788ee01ca23ac47500e5120624080728997132c03944d189a201ca1f5c3eb00e50fd61fa8072899f133c03943f187e201ca1f7c3ef00e512de25b8072897312e403944b3896601ca258c4b100e512d625a807287d30fa4039416182c201ca0b2c16500e511f623e807282cf059c039447b88f601ca060c8f102ce2c2418786330596058c52e859f018236aa320c5951499140e33a886e897f039425f83d71096183c0398503105219d443785791131140e30780730a66140a307c67b105219cc3d9886e8c030b341148a00897f03941eb884b10c212fc03985878cf620a2292c3170fa112fe25f844507ae212c07288608a0b1794314862b078512fe1eb884b10ba216c43780e50a6612fc41480070f4e1204014889918722ea225fc3d7109621bc07287b287af12fc039837901ca14ec1eb886f0a361be4261c3730a41125624a87a687af03941eb846d0f4e11140eec229050607721ebc3d7088b) (ReplayFast.packedGroup 6 0x263443e82810e5a1c5c076807b12ae0f2a076c02907fa00344c6887d0502143c44383fb082a127424080ed015a2b141b58cfa8a1f00a4140850e8497092c2cc87d48497003444a824b0fe215a4309c9df11351666014898d10fa0a04272841508360fec03d88870a1f11e405c80ec8a0715ac2b1867e89cb157c4c6887d094a226c2f788f289471184298834d09f2325424cc4ff16fe17340048085082a1a2c24c84a3091d104e4c6887d08c2003444a85310502104c41c8971113619dc114816d0e1e0cfc5ca8823053e0b743f8861f0aee1f52121c5ef0485104e006898d10fa118414083230cf2226c2f7895d05a62484209889518d2097c44380ad1471104e0d289a087ff14ec40343fd85022b721e5cc69110d0ece45f841508360ff41ff80970cfd0dee45f8969172509564ae82550faa0b7402a425592ba0a7c4c6887d08c2003444a8531069a129412a87f10aee15a4627425592ba0b6c02ac679107100361408199001a015443e400d8502150420581990be613a44b288fa801700340058240834f19e444d81a7176622520d3c2550cf2226c33d826906460dec43e80070f6e0ecc42c8481034d0ece19182690cf619e444d825506f621f41ec8531069a18643b3875d120625a41d987f10b02344c32787d505ae026439c85ae876706041598c0c834f21f41f785450052267c1cf87f10692060426d815b098e05844ba80570faa16f404c859d0a56069a1bdc0c9046a17b43268649053e157c2bf85810ae61fc46388181080e337c294852b0a6221641f7847b09a6136c69184b3022e25d417785bd0b3a015c67a84e512a5095633c889b019219ec225837b112a09540c087f1043e1604116885908c2116443e8887080a21a21bdc6791766226a12ac613089619e444d826904aa21f400384510f6e33944434255819217b4324864d0abe15fc2b9829f18e2101c69183cb00f6230a09ec13d04a90a863bd876684ab19ec1d98412827b00f43ff8269102e0a8411783d90cf619e433a887b027a1f9412a858d176621dc29584df093e06043668a6b0e52234422583490a260dac1bd884d074b15141d242558a0619d443e867910f6189c33d82550cc612c425c878b0021140e33a860b10f9095633a887d0cf221ec33d860b07ea21f43138acf0cc904f633a887d0cf221ec313867b043e1604305813d0b7619941fa8ace827b21f43058581043e08b44268627007a1ffc13483d90b1a167c2cb8bb3132621dc2ed84df027a267c270887318821da425a83910096135c12a806919dd1386297868f06da35e209ec3e907ea2d6c02b84b1092604f433343d582ca015a01ec3d5105a00f427085790825138601e81930a8200f21eac053007903862588104807b038401e87a6874f25bc19883a686a70d4c281403d807a23aa1d9c67507aa21f2070c92910f60ecc070803d10f60f5443e82df0f890f5629d86270fa2041435184b10e8a25d42cc43b38512333a095c15d096e01ca01ec12b007a213413981e484c308ac4e8412b90fa04ac1308675076620b2130c67310f904ae01e8d4481c31934315878b0c9d00f6139812b105a19e401e887310f624a41ea887d0192038417582d30c9218443c584bb0812098424940e1849a192c070878a87ab1f14095c03d10e604ac1ea887c851321ec49489ba8257277405d896f12fe143c16f887b0cee12d40b7830f170500f63e6887d0c1600f45af882c807b1f3443e8877007a1f94139812b04da1eac46d85c2825721f4305836d08b20de429584df0bfa1e34093868f0eb60d0412f825b0db61c5c4688817015a0be456785130546138421a805903f217442e48289050e04ac0dd829c8f9b0f543e2c67510590f563e280bf0ce60ece337887b05be2c341ea83b28f8b1eac33a882d02b20b7c3d9c66f10f51ebe0c1834f09f91dc656c816f09ed1db607b80f90cfd1dae19b8339078f05744b743b384e20ce40b383aa85d3167428d8320840b0654139853b18b107be10f8a3283d712d421f403d85d221ec01e87a68383146c454403d83821dac01e411583de079c03281ea807b088c16d819504fa0ecc0f78b9500ca045401e41eb826e1dc20e0c1c105d221ec16d87a683831dac3b6821f03820f1c2dd41c18a520ebc174887b0ed607ac01b819503ce14ec10287a70cee07023b6c76b043e16fc1e3c3c703d50ba6174864f0ed71dac2c0887a89f713ec50c84dd13211dae3b6866f10fa18c43b587a78cf220b23b5c2db0ed51e4e0ca82db02b222323c8c47509a51e3e0ae816f00ad1e2e2bf8d0e8ef30b3450e439d87de0e722ccc3e907ea015c5ad85990ae616e22d1c2cb02ce0cea268c3f509a2234a267c3f50b750a0e0b384d68383168c4d881c100ae12e4334851b1926088c267833d04ca2e5c3e483e907de2d6c42686310ed221cc141868e8b4726c40e080570972088c267833b05b61ffc1ec833d04ca2e5c3e4807308960a0c30c41c18446167c18784b10eda16ec1f48b5b0c5e168c0e08d3a8edb160c2ba8b5a899f088c0ae80570b3e0c3c25884cf15c616ec2c18b5a85071d9c48189b104462bac19e88170eda0a0c3ff8ba50f551dc61018056845b151411647698c1212d43334745897219844ba85bc84430b24110833702de25ea13cc3d1145909d613a8a76804b02e413c816d01de009456c89be8e87)) (q (ReplayFast.packedGroup 6 0x17f411d88ab0cf619e43ae88850c322a84313844b10e607d42bf85730dd20842090c1f90029046611581b281eb14a4297852b10a6037613d818f0e8e29ec0fe8975043e02d462982590baa0c5454c81c681b709ec06e877b0242068406d89d881bb09ec634827b02d225bc0d9854504f605a44b78121031e077455f818d01ea046406e8129015a05f40b680f102be05dc339888682ef05dc3398d0682ef1fe442c87c309562f3c56f416d831a063c205817d015619dc4ff889310ae315c442411981ba09ec0b4896f02da077a06ec0dd04f605a44b780f5081604840c5818f031a05dc4958abf09061264268811915b2095c3358553008227fc2fb84d7064e131207ac0f5125905a61858b0481eb151407a412984f61e2a07ac0f50242068c13d818b18d22afc43e86730cde05b424c887b15b233241fa870f02d103d607a835303ba0dd45d0840108b214a42fe812102fa0c8c0c5818f031a2afc3cb88490fe222544058159053e089c411822f025206e4535872d0faa0a94158889a844f04840d1827b060230cc12c833d0baa178406e80d5084d06e60ee84df08b20db42fe812102fa0c8c11781290d9a1cb411f8983143231cc03d80830696158c113867f015a06e2094c22f09be0db436d88d10426144c0fc819d0d861b7c3a485930c4606ec143828d02520bfa200cabf110d0d4e339847d02da04840d1827b03bf126456c83f509b506e631284010ba503d64268121031e06343fc81dd0242068c13d8853157e216407a85d50bc217740dc8227084e095c06e833c837305f403d809f0f8619bc42b86011022077c36988c11432157c0fa40f583ba2afc42c885309be0dd45d0884f10761e24090852902fa09ec6198811045e18840c5825b0fbe0be456c866f0552016442b8cc90f861e34282807b0eb208fc36686db11fa282c50f82af080206ec0dc80f506a51e36339847c8f1725cc4e4422784f625cc66180e883bf08bc521411995b2089c0908973198609ec3bd80e90826134433581df02321c3a3bdc27b004621e2387c553008108762a088048243048427b827b11fe1c3a090c12104391dc62d787bc8e1f09ec0d5821d13b11a8e23784050c1207aa336c16b02b6015a31ac6750349184e0e482ee88831754107cacf0ccd0836107820d0881180e09b80568b33135c26a83ef0909156626284d68aaf11ec2aac3ef09b5154e1d683e909ae051426245498df2135a287c79f101a1ef411489fe89cb0b4c16f880c893305b419e441384ee08a43b8833687fb06042b489f8814f09dc053436387d20d8a156c639055a0b0c53a8d9110450c1e183816f0df205741f780570b3a14844878372873312bc638406780ce018c1cc43cb801a202a1e1c1810a6229aa1d1c54111790a766648839001a0a721d0c3ef02c2120426d42b1801a202c1348cc910710a760d3880a852b069c41c427f81160b0c1ec84a508ca09263298a04836311ec26d40ed8a5603b2029c5f10c2232f2006c1db113600342c78894801b076c44d80c900a600343db800710fa17d469487d5029a09cc564819113ee0a7c1368649078615cc0c6868500f606c410587510c6a23220d8c053001a1edc003887d09e219ec0ed889b0bea0324324857f0ae631c4203818d04e62b240c881ad0a8a21a423781b083b719e4029c83900a60b7458540ed90c22162029c83904e603b444d805303b6175c0c68a6083b70b1c006866c81db27d441c405390721f5441182b10cee187c13982290f261fc4076805310b20924443861103b609540b788cf07ea0cf444a85bf0b7614c429d82070aee15542ab887d0bea2f0212ac6111495076e076805304e600340ed83f50b6631945c141db81da014c1148273001a09542f9854103b60e84632838d0b79095630888590fe209cc44a85310aee21f44fb846f04b60ccc26d4249904619dc30f80ed00a608a4217818d036309cc006891d0bbe06ac0bd802b009a0fd40e385530ab1014e114863904e600343db854510c20fbc11685bd0abe1544103838d066e01446a3825b00a6091c12485e10c22162c4438295189621f2076c273001a1edc22584650eae116c43e83ef110e17d44fb812b1aea1edc225845b084e1014443400d879603b42ea81b110b2095444d897112ba0b4c4c6887d08c2003444a8531069a0ff43cb89210c22137c443836d04fe1cec38c86f30426144c69a8ac500be0e0c0fc812f0c060e8c14e427f931a21f40768611110e0fec2ea81b110b2095444d897112ba0b4c49089df0faa11840068895069a22fc4b4841509ca1a3213ac36d09be0d343ad875d0eca1c5c46889690dea34d456282130a26017c09781f90a920a720d8c27f01da14e44c681b1005200341bb8cfa83631844076c98d10fa03b42288275110d03b6209885901da1c4446081b104ff0f2c24041b1879626143f881b10052003444a898d10fa11e41a4827f0ad2226c2f781a5138109fe2a2802909fe05f461640ed8826216401480ed069209fc1e584798a8a0fbc1cf43cb995a25c43af427f882621644c6887d090211e4443827f0faa12744f5807b0cee226c2f7854684ff277c65640ed8826216407681b1801a22542958281031a06c2125cc53114903b607687d504fe20e433c861281db104c42c824b001a22544c6887d10921e5c07684f9093225aa076c41310b2) (ReplayFast.packedGroup 6 0x2ce35c809b066e02cc19c87f10ce60f1a142c0db0135090e04d824318f21fc2121c09b04860d2a01ac09b006a1f5c3f286cf05be1fbc1428271064619bc33b87f1128a0efe6018286850b00d412bc7d703d7026c18687f1061219cc337878f0fde0b7c58640358fca026c15880350fe207ac1848ad904ae1f7c14286730f1e19bc3f783d907ea09e426d87eb08962ba2142c7f101360c043ec8ad906160c243b3834b120619cc3c783f5077e136c23e846f0f3602445d2828487bb14ec2de43bf8f1e0eee1fa84d6850b26e43dc42578136042e1428533021507ae01a87f1013608d43f2832303d61fbc2f683bb01b6251413b8cc9067a095c33983bd88f607f21ddc7df05ff026c15883d901b609dc14b8cc90f3626543ec87b907ba1832128c1670aad08e61df83bb071107ae01a8b0282f3026c1918945149d03061ec842b084601ec2258a88806b182c04d830d056208d43f281eb0fde08e417f831518f619dc1f4817904a21fac657857b018200d41e7417987d20c3c2f2863307721f642bd83c902f21faa187c30f0f1e135a1dcc65b097225bc2dd42518136182c18682b107b21974608898109be1634128417987b210ac211807b08fa11ec34c879b08221f7a01ac667182212e43c7896f00ae0cec01a82f48183182c04d830d0cce12a432e857b056203043c28c5f0fbe0fe420283df0fcd030604d80c10c160c340bc866686df178c0a943158c5e27ea17fc1eb0fde026c305830d05620f642eb85f10cba30444c087eb0b1a137c33b82518cba1da43c785570fce13843ef42398fca182c04d830d0c62199c25881eb0cee1fba0f5c09b061a195415883d90c4e17b450b87d11982260414f858d04721fac29584df03d6094463f84bb097a157c3f3845709c2337c3ef8277073909462f68b210c9107ae31382ff03e907362378bd68137073412887ef03d60ee43f2809b0fb618b433a867b034e07d4305831706290d5e319865c86a31a0437786c106de0676289851703f206721a5c66f0fdd0d063088caa85df01fc00a42398af231fa005c239181a2f94118800b06ad049e093812109c107ae13d809b0fb60d040f5409b8fb6073413483d9046a1e043ec89b305de1f9433a83b90fe20464217845101360d2c3ef83730a62186413a88e486970ee408c8451039a08bc1fd87db04d226b41ec87dd0f0200a41a5861914d61d6c3b3875d02fa240c45f896914a6354c26f868b11ee1894311848f06a235fa04dc2ef0fca0ee413d87eb12ce1fac17787e507720464228842f039a1f6411782350fb626cc13487dd0f021f7c1b9898f01ea1a3c535876712061ce46a9809b03110e760be8d46869714ac2e1822b138d0bbe0e682350fb60d2c33a867b034e032431b81f50c160bbc59084b10cc61bec2d5811309ad0c5633382ff89622c82128c6790fb507363ed83150fb6073431381ea839b1f5c17f87e5039a079620285e10bea09cc0c68251014224720e6c7db0fae0bfc3f281e5039a07ae33a87f0839b17d40e6894b0f3507360f581cc86a717d430585e90c6e07d42fa84e9123a091441f41eb8c160d4c1ba867b08de07aa1a9c5f5133107963ed87d704e619d40f287f0854b0a9412d434b8fb60c5633c87ee85ff1f5c1dc87db0cea24543f8402588a211843cd87e7004a1f7a158c26b05190a9630587f0854718ac2038868851b036c3cd428b82c211f426a42878f1e0cf2142c26115b109761f9867084af178420285c504b9089e15481810eb1010e2b08567008507f6052842683c315041fa81df8b7a16fc2a8820683bb09dc12c85c5067906f619e833702ce0bd20d9c4530ad2312a0afc0bd12e504a609d8492821709dc1858ad912de2a6a077c21f082607842df40e994a21aba06ec5450365036625884d6816b1a1c3e940758cf6057c0b580230096037405a86751016182c08c87ff07f62014217827b0ea625d41fa83770c0a137c03a83690a461fe4227852d06da03bc06c80e9015a10d451c871d0abe1ab408540d984f60362077c16b09b502d633d80b501de03540af83f508fa136a077c1bd016a027c33d847d01b609ec09480ef04be170c0ad85dd1016015c67789c50cde0bbc31b8808837b008c0afc5c302d902d633d847d04f60774011815f00ae02d40ad80ea82bf0774014867b08fa03740af81df00a2272c0c581bd02f635b45ce415f805211f413d816101d610946aa83650236057c1d68a8683bf07740fe880b01ba19ec0ef821d8cde20220fec27b1805077e014847d01b617b4482842502be0d9417783c90ca1077633d847d01b609ec61180f102c205ac02b8cef0b86202c33788090bda241421385e1162635020dcc3bd0916125425641b3805212041ce40dd89e2087406e41a18a8203720bbc2850b960a2a0b6c675101504a6011816b01dd0466672811902da036c417827b068206cc40c82a30fcd04660b6860b01b620bc13d8177110204641a483e5068220640d084df0a5633ac0be818d0e52200208cc1190a8a213c0bb88810a76137c294816d01b620bc13d819f068205f40c68819100208bc3948269025229ac1a6807b0896109443941b382da09ec4a3411982da170c011827b023106860b685c300961d4a0bbc16d0c1609ec0c783e519d505b606d882f0cea221a0b4c53b0ff9057e13d8b130baa1784213412984d2))) (q (q (ReplayFast.packedGroup 6 0x10043d8857b077216ec60883f3050e173413283de88030db4186852f09be103c1f9c58d0b3e1384132828686df0dbc1f987b5111619e43d043f386f20fcc1b988e487e7146c5fa832507350fb61f6802487e312d408241538bfa13b42fd87b70bfa054a1f2c44b09b6155c1f48d1d0ea90e96225875506ee228c1d243d5880a258c1b943cd8afa0092127c5f5049a05d41274387810a140a19dc5fd13510b8e1f78386856f09b415b42c98bda264a111c22305920cea08ac22305c6160408a8336878f0fbc36843c58dba1ddc32c43c3900e165429e84c28767001c3d8419b833600921d3c7ad000e21ca0cbc19700490d2e240847b06950e4e1f784d2870f19b4039404587de134c257804486fb17b45eb8609096a24041c584d286c72c1c01243478c0a0db438b88d1173234d2040c08109420d1a1a5c7ff000e1e721a2c22300490d0e1648024865b1ea401241ff83fe1992195c2e300490a9613580db0f3107665a482e30f76127c01241d5974a2a2a038c297082609dc66980db001a1edc411880b07b208a414e84f7066e1f541848ad900e2006c2948ba504d61d320cec08b14e5018616482e31041005e3b286f50ece1a4400e838700c20342001c36d08b2137c2fe8531002e060c17a832d1672026c396873700062344365819d0426144c36181f90cea0cac3a481d503b2152c2c9401786da116426f85fd0a620d0c00b871d0e2e1aac3ad868f04da0a921a1c36d08b219ec26f85310e761d0446889690dea1d6c27c838300be1a3c2b5826d00930f8c3848ce0802f0db422c84df0bfa14c4109851303f2005c02f86f312d2348433a85930d8e067200bc2130a62137c1b685fd0a2607e400b8459033a07ec362834506860124097869a865b11642fe832d01350ce64be81f48663137c3ad88d1002e19d413a42ff88de240217ac5310f5d0ade03a879c8563100c00a41fb8bfa0db428981f9002e067400a86c50806012421a812f07cd07de0fd81f6854b0674670869f0d890a362b58563117e0d3442283b28517055c1ea428587de0d8a129c175085508f627685390dc108963b3875d120625a433e411f804a047c11e825305ca209c11284d903ea11ec17282851a462d52142c225022e155a112c2e505d61fd414f85ed0ce620e45d989931066157c0c08225013e1e84104846b19be14ac450422585ca19cc41c80c90bda264c5aa8407044a0bac3fa8bb3106606041ec8a511a460d241c9844b08fe082404d82b684a708f45e6897d0c6d090e5aa864e823f047c11eccc91059047e664811f04ca08f438987f4847b047c2f6837904f2349c104809f047a19cc41c8db513262d541b28a50847b027c145816108fa094c6b28bee823f009408f82e5047a090c3d0809f08fa348c482825796aa07d2121c025023e0b9417587f505b2090c406423d85ca0bac3fa82d9101a0a7c11e87a1048727c413c8832847b08bc4e9882f08aa09e41e18832823f0de411e811f0bda2c7c05185ed145e193c42089b8823f08f408f802513fa355c43682430a62127c455875d07b229c2121c673104508f608f80250bf21fd41ec823d00f6027c3d08469145e20cc29881810e9627c43b3880d120618b41be855f194908f611e863716b20f24327423d8bda294421585e516aa26d208fc11f0c6e2f345ac411f82ce18dc38f86290c560edc32783c5079a135c129811e83d71cac3ae88bf08da024c6cc413f892204fc26041a58b9a1a220bcc7430aad043e202846f084d02ce23d872e811313e434684dd0111026e2958a5b130500d6186822914ca23d42c44025813609dc012809b02f200d43f880b305f20c241808ad90f1e1f640f582570fae0cc41a540b3806a1fc408787df013602cc33787ef05be0bfc3eb403582f2026c186876b050a1e6c04d823d0fae0ac41868655021e1f7c01a829f03e60f1c1d387eb05ea18e40d285eb0c8a192211ecb61013505e604d8673157a1fc2087c09b051a090c12c80bf054a1f9c087802502f205f40568b6b129e009401a809b0562024c33b87ef067208f4120822f053e1f643168a6686731b3436a871715062d4c26480cc854b2c04121c9e90135043e04d824315b20fc4184878f021e11d426d42439602043e142879b004a05e40be803501361f9c2ff83fb021e1d74121829f06720f9411a82b114d218641e383a70d9a1b543ec82f511c22a9c15288fd09e609e43f542a584860ce415243e58486026c3eb82df0fde19bc5b087f08673009404d82f9061a0c0456c8331066607ac3f887d906961f5a087c7e7050a1e6c012817902fa090c45f88ab006a026c14f810f056229a2087c03501361f5c5b682df021e1fba121c09b06720c24185824286731dac04d425781360f9419c4025806a026c225846508be00920bcc09b02f20be4186830115b21fc43ec83f306620ccc12b834b853e18842fd803501360ac4117834b0ce60b943dc83f5013208ec36688ab0ee61d7430c85290b7a16344f284d687e7026c0bc83e5861a1fc418583090ce6090e3c7896f067d05e601a82430fae02cc1d387b9013205e21d3c3c701360b943f7866f0cee1fc40b381bd074e25bc2d884b909ad05e612187d707b2026c15880b3053e0f1c3ec822f047622ac3ae86190a5205e21e3c09b059a1fbc33786770fe2182c4ee8ca10c66199c143814312dd) (ReplayFast.packedGroup 6 0x94402a41b18d22240c035826b0482034c0be81810032087c0d741a981f622541f786790c3220e4295823f0361034623d83d910921e5c1ca839f14760dac00c876101a6107c2e882310d62073c06887170e4e2e6a01cc03901f6225423d83ef00d609ac1ec8377072a0d246b7809b030211a4095c21f045900e601c8d6f0b2a08f201cc0fb112a11ec1f7806b04d60e7c00c80391476107c0c0843508d231c201cc47b07de0e7c07d889500d609ac01c85950b6d00e600c8235017e31c421283cf00f6029420f8181007103ee23d83ef0be214fc1af8cf3016603ec5208c7106ee15ec29a406b817e116c2328757110e21f407d85d3017e1d5c235846510fa116c4438303112a137c29583ef0896069c41c812b04a225bc3ea85e90d9a1b4c46888c10a8a08b42de855f0b1a286427c833b02fa06041a4836b035201aa2f4c89504d6075453982770441174e05f875708d6119443e808b0faa094414e89608847108c1b283ad07d204c45e484da851f25ec0b7828e83670b140d945cb8ad21a9a22fc499080616fa227c7b5000e21ea1e0cc3907290c6e313840303e906e63d28007109902264bb85ba80ef198c333859f06360a2c1dd405f80ee06e2024c52d069a137c227836d08be0d1c04483c10de2017c02483828b87017461c852283bf077c19e426f8a822a62000c099011a025c042826f00021b622d8c3d90f42082439542cf859e09321d9c3b310ed117e1fd84df069a0d1c68a40d1977a03421d9c3b31065088e1a6876e804b117c01241c98446009208ac115004903be077802481d30724074411f8392047a0dec1c90379018603080248b27369c0124221844200920f7c1ef00490816102802483830704012458b942a00922c4c65f00490f6e1ed80248b0722a4012458183921aba2bec1c913a9117622e80248aeb269c012454b956a0092035c06b00490e5e1cb80248a6f344c0124505930a0092281c537004906460c8802489e707244d944cf99de0092264c1c914dd130e415802489833204012404f809e00920e2c1c5004912b65cb802483db07b401244ab964a009224cc9cb0049123e0e487508917267c012403380660092020c1c90081078e0f18024890f07242c541c383860092176c2ed004900ee0e4803a807f072401f41c78392071a0f4c1e9004900e601c8024806f00dc01241e783ce0092179c1c905e511a62ba8024886b160c01244038b02009216bc2d700490b3e16780248317062c012421f843e00920cac19500490b86170802485ab0b5401242e785ce009216dc2db00490bde0e482f685e30724178423387b209ac5d280f7915a281203cc23301ee01f420180790e4210d222fc3d1127d06fe0df802484af20dc313825688ab028408744118f7e0e84413440f8cda0f5a0adc3ef090202842ab84d31a46056c26244018af207d21f9c03d0ffd01162f6840500890ee61dc87b70ce602521dccad50cf602521b7c4af0812124c26a815d0205022626f8088866717b4523423f87de14cc37c4095803e1edc33a87a106de1e74592802504f21ec40c083b9059a1e7c11782e5053e025424f86d3118208fc3d2853114d6112c23087550f5610142f681fc847f19d43d08125845208b42af8a1910c1025600f87b70cea1e841148265024a0cf40858094824b007c3db86750f420ccc1dc40958f4a007c3db86750f422c941b7827904ca1e742008229004a1ec40c083b9059a1e7c1728799053e1df43d184d709b60cf417c8ad90616016404a8125087205a2092c01f0f6e19d43d0836f0f3a2c9401282790f62060468481250f56157c237809103e90256117872d0e6e1b6c48182af012a08fa199c22902de0ccc1f9440184520fd456c83f384aa07721dcc01f0f6e19d420987a086df248c16f89bc865322fc3ae8aa0844f0c7c33440898d1a0d1c396401f811215fc2b983b709620ca426980d90c4e041451682270c16007c33387a5159e11ec23a806906ee30ea194c57f0ae60edc25886270b5622c2044c32907de0222194c627044e264c2ea85bf12ea12e4333897709ad0a9e02b8975099d08e61f48010844f15140444153873e11d41bb40898f4a007e1bc836f06ea0fcc3da8627044e1e8433d801f0f3a289c3d88089069a1eac0fa86a30ae615fc19483528113182c1f987b5044e1e8433d801f0f3a289c3d885ef0c4e0dbc04485810ae615fc01283b7000612c455187ad0cce1bfc2048a130a3902262f78992803f0fcc3da801f144e1ec200fc3f30f6a089c3d082690cf6189c1bc836f06ea14bc00f834d0f5607d435186370abe16043aa829f19be0604012401f87e61ed411387a104d219ec313837906de0dd4297865502a61df43d182a7004a16040fa87ab08c2329c55081850eba1d9413a88bf12d21bd43d68b85011231040e7868100b21c1c34e801f071208e41f142a784d20de41ba81810006329c3d686a30f55089e313836f0a5e0de450b8315130216341dc8227076e123425d87ad090e1bdc5138b2506da21a43ce87b1004a0cec3d584df069a06044c4422786de14bc2bf8c61054e0b243cc879d0f562c5c5138b250c9e1ec401282cd09be0d343cf822f044d0ee61dc8a1687e7182c33c86770f420c3418a83b90cce18c41db83e9061d0ee618a830d06de0de43058153095212d425884b90f5a1d541db896f07d2)) (q (ReplayFast.packedGroup 6 0x19bc3ea867700aa08a42a0822d023a00d41fa89b1037d02d605a82790fa619bc3ea867700aa15ec3e384b1061e16ac07240b584f21f4c33787d5062a0152048c28f0ed501ae0358055054a1eec19180250f9209942fa889d169228da035c05504ca01ac3ea8c03061a08a4143406b91d200943e48055054a1eec2fa8265126501563df89cd0f7e19ec03587cf00aa137c2fe87bf004a1f2433c87d30bda189c4c980a701221f2c258821108fa11ec3cc87c304da13842c688b0814f1a8c237837d06e9024601287c90bda264c2b988de80d71efc33c82790fa501563df88a11399009602a87d31442009429d822901221f5428d8c9f061a01aa048c05511d101ae32e84470c621f1a02fc3e90b250156012805500be015401286750a4a1f5202fc0a70f7d015631c802500be01543dd8b49016a001c33a87990faa156c08c842f09da1b840c6891102f6166c247405580be009411a80550f9e01ac309850280d71ef402f82a500d60caa02ac05f0f7a0154152832b05420c4202ac7bd046a1efc30980070cea09a43cc87d506221d9c481805480bf1ef402f85ef0bd61eec3e780910f7e001c33a82690f321f5418887671206127c02aca1b02fa09ec02a409180be17bc3dd8025054a0c443b3869101b61e64232809300f9017e02f87bf09561ef404887bb054a01aa048c05f0f7e056420583aa80bf19d466087d4804b00943df86750faa017c0038799033e06343dd405f804a1efc33d80250f7e19d40038799023210bc1bb80dd004a1efc003879902320fec22880910fa61f5413483110eba22fc3ad87170c1618d42fe87c10efe1f0c67180f507be0d1c562812f09c6017a048c02514410156601899b00ae12642b74025804a1f4c3378c790fa900ce06680ad12e5009614b87bd00aa1eec152806b004a00ca035c2a9045e102c18887671206036c1e94055978600ce14b87cf0a5617f43de80db0f3209dc02a80330f750156135822f086205f40c0811506c500ce1918b49082619cc0384021804200cc65640218066226c02a82290066226c0ed880b055a09ac1ec806b112a00840a380bf082609dc19e810b060221643ab882307fa1cac17087670e621f52035c0bf00d621f407d8091107208a413b81bf15b2078443140918066244a035c007107200840a3806b10b20fbc29f822910c209dc0ef406b800e20e42328033113602fc1bc800d10160f64135809300d61b544558a830eba183403ec22904ee29f2035c6990392208a01fc4db09ae12bc2424033819200cc010829d0faa053441c814f082601ac43e800d101609ac010829d0faa053441c829f059a07cc4118859007e08ca035c021053a1f540a7814d019220e40a380bf0bda12ac20085570c6e0f94491889510b20a7c0d4880a804300841e5402b815e01f4066402180420ab444d829d0faa0aac41182b5052e20e2010c021195a00843af829d0faa01ac0158ba5052e208a015c0c904d60f64455875d0c3200ac019ca2d112900ae13583d90e5603b2010c02110fa001c41c806b04d60f64015889503e6216401988ab0eba186401fc52b10c100ce135889503e621642a283ef000e20e4114809314d203440c0848b113500ae010887d000e20e411480930066208c01f802b032d00e61a18412805700fc1bc80331046008443e8007107208a42a080fd012601ac13583d90daa22ac54188e10eba10b430c8aa1070209e4183802b0836226c25287d50b4600e44bd403f8066208c2a0802110fa001c41c8229012601ac135885907de08b42de855f0af215c444d803f040e168c3ea84a50d4e14440be8c2a807f2164010887d000e218441c403384d601ac010887d012608bc3b08019000e20e4114803280730fd410b839909ad00ce2a0818f035d0086035826b07b200e442c81b1112a00cc0d38839039e208c11782290a8203f4010823b0daa22ac541875d019a1834056802b08de101429e874f095e201c638402b86e6263a010c2290a8203f42f880bf00f6022c3ea8167021e00ac08d803f009a012c1fa84d70b7e16f401080910ae20e3444b40fd87d20d62015c541005603f4274818f0e7d00ae2f8810f0a82059c11481070856079c248828307ea063c01581ae83cf15042628caf09ae15c41fa8a09125d073e0d388390362225401c80bf03930c040dfc2290a8209dc6328286832f01ac13583d9048205f40cb8a830eca1834053419781a6006413b850a80670a540d88895079a17c401c885904d600941a2889b00661f5404581970d320904411817d060207243c78343037e079a0cbc26b07b222ac3ae81798c1a130a019c02511360f342f8826b07b2013c411803300f61a6445581970eba18343f6403382ce12b40bc803315b106c601c885900d609ac1ec84f10e561d6c3b386db1206069c41c81a909560d1444d81b10faa059c170804f095a208c17c822f0c3e1dd434c41b1811617a20d4c53104d627c40c083fd1046337c44d89cf059a157c4da417982ce0b8409140d184d61a642f488230faa0b2c2094039881601ac13583d910921e5c1bc80fb112a151401c842f060614ac26f86190eb61d9c3ae88d1120625a403f800b030a0d4201cc88701f622541f7806b04d60f6401c848901a20d240d4889b18fe100c0c0809b02f20a520d4c0fb112a01ac13583d903521d9c0d8808b0faa) (ReplayFast.packedGroup 6 0x7d42f281a3022e18b41f48613043e16ec1c6804d00a2076208bc46f021e24641eb811701aa07f20d1c037003e00340df83b70afe06e43e281f50c5a17942f185ed07d20804327819105d6068c2dd838d009a01440ec847308de073a0ecc5ed006e007c211847d02e215620d1c1a30393123c0bd41b9806e007c00681bf076e15fc1f4864f1ac2102c33a8197104e06e43fa819105d6072421781d906ce0f3c01d84c707d5076624281ce839315fc00f864f05d6280c1f4882f0232073c0e484d7096e10ec4ba85bb040e098a0e4c01f0bde19242f2864f05d608042668391026a07220e7c3e90afe007c1eb84d3027207264ba821502e106fe00f800d1ac20ebc2b986290672065c3e28675104e06e43fa85ef0c9106e600f800d033e14dc012864f034f0264230834d05ae20343108233045e025449c8118833f00342fd80ab0302025410480c6832f19d44194037806e09e40cb852f0a56219c06c8852832f08a401b852913c62ccc2df83e9076d00de00f800d006e15cc31481f5033e00942fd8413059a036c04a89e301b2065c52281a704d6239c0ea41a783ea0364522830507e61fe4402808d0c92175413b86a9100209541fa816f09ae314426d419f85ca28720cbc573075e139c2f583a282d70fbc299864081b308a411640c7940a024c1d840379666007c1db83e9140608a42df85bb0a76081c568401f834e00dc2bf86e9003d01ae0c085ff08b609ac66f86eb086201aa00fc01f061e031c0b540a7811a09ac15f8248806f036400f8037014e0c3c25c896f00ae16ec3308a64814f007c31381f501b200dc3c7830f014e12e44b7822c81b3007c1fa89b10c4e264c0b585d509721cca053c30f09b612d4242403784362bfa00fc627006e03640fa80a70b0a0fa450183d71326067c0cb81b90272297c2f784b50b1a146c33680570b7e0ddc00f8cf50a520ecc0d784df121219540df8787105a1fd441785b10eaa09d20dfc3a704da13820dcc59f03fe16ea0cfc0d9006e189c023844113250126295804881b315fc053c037034e189c1db84b1008e0362024c5fd17f100de0d380a709622ccc31380a7145a132c25a844b03ea264c32785ef053e00dc00f84850766227c4848049000e09b41a5813d05b20b5c2958025030218640458ca880931fd4416852b0126082430c83b1030207ba01bc39b0902029c4c985ef0c9e189c0fa8a2d096a12a431c803705ae067c024883310ee214c275826907f60f7a024c0a7096a189c51681f5132617bc240864f006e0b5c0cf829f0952112c024882d0ffe2134134852f03020f7c2e88a6a8093029c25a8627145a07d44c985ef0902193c01b82d7033e0b640128909017e12a42258049104e1fe4295826903020264380419f905e2204427880110e609a40c08ca6806f1204053864f053e264c2f78627145a132c26684b1097212d422581a7037220bc440884f076e067c40c88010a5e09a42cf822f14d6015c0c08037093219aa0dcc62703ea04f424080a7132628b4254863907f606e4419885309d609a41ef41b98c4e07d409e80a7096a242424080bf0c9e0a7c4c985ef0952112c0248811104e1fe42958269045e29ac30c81810ece0bb44818763004901262ea812d1a6a1c644b4804900123422053c627014e0fd406c41b189be14b41a68b3682d7189c33386690baa16ac4c940d98c16083a053c62714aa189c0828639159e013406c84d702d625dc14581b9105a0c6c12b81b1014d06e618b840b004a007c3138105144e20cc295804b101a08cc3fa85ef13262d540dc8409020614720dcc3770b86121206ccacf01b2001c0dc809481b32b3c06c81b982d6135a06cc0d905920c5c09e40d9959e01343138105034e15fc20183b701b20a2c18b80a6836318dc14886fa814f189c09e8637014e11ec20383530c25069e3138597034e22c20d7c1b9104d04f609e882c834f15cc2cb84b9002212e42b9862707ea264c02b85d90baa1f8a0cfc1a7033d06a61d3882e834f12c425c81a7076e15fc11c41a78c4e12e42b989930bb217542ae866504060a9a0cfc6271161065e2bf85bb07ae280c0ff8a5e831f19e43da41678126114c1fd85111339028e051802482b30db451240f388a217fc30c875d12d222fc25180f305ea0e1a097c28d09450476228800d0c161aa208ac3ef0b49041e2f686fd181207d207dc0e1001903b60c085ca8157003405580ec81eb22b453940ab8cea026407a8109081608d408c842f0ce600a424080dd06ee02ac41a40f58302209c2988119085e088c1b980f081db003433980250cea03b40c080bf02c20e844138531069a046421783fb06e603c427e82230e5a01ec47e850f05b2342c12140f189ba137c23140ed8cea1c8a075c09914e503960b08024813f027c01240b585c20092035c2b3057e047c0124055931e0f5444b40218cda03c45c880ea801b0034405829501b600843db403582ce0092017c52b0a35009605a87d5005e19bc012402f805e1ef405a87d500aa0b34474402f806a1f3c03583110ece240c02a832301ca1f4c0ec80258fa600943e485ed0c9a1f4c5e6802e81cb02d433787d4816b02d407280550c1631f2072c7bd0cee00d43e7806b06221d9c48180550fa61bdc255849f0f7503462a286a0816b015405a830d04ee0efa05ac22900a900d605a82790fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x9e40cb809d0806193c086803c813b02140378001003e003413c81070abe02741f784d30952040401287c50abe02740cb80bf0bf619d423287f5105e0824075806b0d9a14a438b8ab90781041e0378001005a09e43158649021a076c2ec837308c5040600f800d04f2065c042806f000200dc04e83ef09b60a2c33a882f01c601ac3fa40e38a5214ac371409d832e02743ff8873109a0356298806a813b065c05f85fb0cea1fd404e8826810b000400f802d04f20254042848d01aa14dc67f811281ab00b404284a9012a01bc000801f04f218ac012810107de136c336810d0806044c2f6810712b20c4c06a80e304b1044e08b800c821b0fbc0008037005a09e41d6833903be14cc2df4101801a09e431583730546065c33a87f5105a20bc4138099015604b420186490bb2118a042c09500de000400f800d005a09e431584d509a605841f7802506e60a8c0cb86750fea20b441380ab0a62100c324864f0bb2069c231406f805a12bc204861100de025405c8477088501be01684af0c5610242498001003e00342fd8279017e01bc29b80ff010a11bc23a8101032e04f414f84f30c9e1fd4413855f013b08240f54085805a12bc31584090926184426a84d3087e0a2c08983ef06ea1674327864d0b660272037c0bf005a12bc3158409092601bc26a8133010901be00f800d04f201bc2f68197004a02fc0008475021a100c327803d8f8a0a7c33a803d104e08240f9410d82020ae415f87f4820311d40068197017e00f410487c50cea07cc413406f817e00b4257862b0812124c000801f04f21924326855f08060a7c3098101010a11d4037408589aa011c0b8406f801a112c0cb803d030227e433a8826807b05b43fa4001805a18ac5518001095e10242498611007a02ec6c1403d8bde1bfc081401b8c22112405d8102800300b43158001017e01bc25480850b32171413c801f001a00f433a882f1546009404681970bde19242af8037134614ac26f86b5003501be042802d04f2007c006803d0cea20bc3158001154600940468197017e00dc08685990b8a268c096801b904e0fbc2a289a300360984037410d803e00b413c800d0bde065c33a84b30dfe00dc139810d0a5214ac2988995104e0ba408fc3ef0b79043600f802d0c5609e400685ef0c92157c0008085032e00f433a882f091a09cc2598aa3004a023423280370bf60ed4086871917b628441b580ad01e2268c35a882707de15142de820704b1043613988bf12d2301427d839d104d021600080bf005a18ac2f7864d0c92157c55180250dfe064401b801f04f202141f7855708f6134c4ac84b3048a091c0b8804d17a502160068197001a19d40068373017e1d5420385ef0bf618ac412882f104e14c404284fb0e5a25a438b88d10eba1864132890d01e222d41b6833b001e164432b82b107cd02161da817d04e624742ef817b03561c940e340018bde00b413c801f012a0004203847d08aa056c2114001812a00b431585ef0c92157c55180250dfe064411a8037003e003413c8489032e19d401e88250f0e24ec086882f010a05f432188270a620004079c53b0359000626f86b5000203ca086c4af081211dc24984d50266040a042c235127600b431585ef0c9a139414f86490abe2a8c0128191006e12244178085104e03741bb810c810b1e1c41285310109043629d8a30812f06ec2a7408587f60d3423084ff0e6e1cd436588e112ae34f420a8097010a04340eb81bb0cfd00de016862b006e047c2f781b90c91047e0168037023e06e4327411f803e00340168279039e065c08f80bf006e0a7c0d187f5105a08240f9882707de05aa0e7c02d006e0eb419c81b98b6a05ae26b84b312e9047e01b802d04f218ac04a811f080e11f42ab8868823f025400f800d04f2065c33a87f5105a02ac10f4117832e19d43fa80ab105900de016862b006e25d4099813909a6124c2da85db0c9100de016862b099a25d44bb8133026a250c249402d806e00b408b897712ea04d44db406f80a205c2016c325005a07d42f1833907d2047c08b84db09ae10e42314037864a00b419c83e9022e00da01dc47d081d00b608b816b076e0fa401680378a7616fa016c27902d60edc0168037012a193c175819107d208ac10c803b033e0f3c2408366806f193c17583e9022e14ec2df803712ea10a40dc4037806e02fc08b806f02e204d44d141b9803e045c0dc8553132d06e64bb8996833f0fa41d483d6805b00dc00f800d0f8a00dc00f800d02d60edc1f48279032e045c33a87f5005a112c232846107ae134c04a8827027202ac299845e805b00dc13c801f001a19d43fa816b0c9e0a7c1db8a0307d2065c08b853b091616fc0cf81810156082c4ba8531012a08244138093101e1b5436988e10d9200b45538955105e0dc423a84b7175500b61a484f5005a0f3a0b5c1170a7605aa097c461117e25a4097416b822e05ac1e1411784f206e408b83ef003e003401b867516aa073c2f786290c9106e600f800d006e07641d785730672065c29581b903b215cc095811683bf04ac0edc01f001a065c29581b883b3045c1f7801f076e15fc0e7c545040106e63e2800d032e19d40cf87f4823f13640fa4117803e00340dc81170a6e19d408f41bf803e068e33a800c822f0dd401b801f001a06fc1db8a030afe193c0dc87c50bda) (ReplayFast.packedGroup 6 0x13c4027812d1041001633c80a5108e1e5400f800109e2099c08883d9004a022c0a6801b01361d9c481869100fe1a5c06980050311026e00380a90be219ec019817910ad006e33c80a50cea003400080070152099c1ec867b0066215c2a0809b11561d743068497017a006c0808bde813719e405280250cea08d419182f7001a2e940838820811f0444047817f0d2d00be258800c803f000400380a908da11ac019802c80030c8c33c867b0002007c225846d08b6215c08981a2803f0c8c08a867b0002007c0128007015219e413383d9005e22ac3ae872b0c3219d442b8529001a0fbc2ab8a07051500be191802f022a19ec000867904ce0f6424f882101361cac30c867510ae14a4295800d139e037a04dc111005e099c08a88ed0b9e22bc03d83230cf6000400380a9030219e41ec875d12d2045c442846f084a0d2427e809b0a620c0c42b41178eba25a4088802f04ce045447685cf064619ec0008679093e20843ca8181000e0f6433a800d062e0d5c45c852b0b1a138400540bb8c2202ec25b8442805f068c08b8123005d04b639c8aef011e0622093c6771125048e33d86790346045c00f802506b619e40d18117003e009400380a904ce04441ec822f0246215c30d872b030a1d9c481807f024e006c26081c0824f211c1ec885709be0dd435181271109048e23d83ef0726155c25c84b1051612642608afe822f001c18d80a8822b0c8c33c867b0002224a00fc323003e19ec000401f803e00be33c8892803f022c00380a904ce0f6419186790cf619d40068001022e22bc455875d0e56215c23d811308b6186408a802f003d045e191867b000219d40068679029a022c13383d9022e087c08a876712061a4461781d4822b1cac30c88570a56045208bc44b08da116c01681138cf2221425a83928223029415a802505660c8c0278b72821b12cc02b410b87d230f2083c60b08410416046814f022104062f883af057903de13482b681d7231410640e185aa009206fc65d07de1d1408240d585a2009205ec70307e20dca059c0a5083102ae01184ce815319e443d80a58cf6004a019c5f1016611ec1af853f14820edc15e85e70065007e00f8974813b12d400640978ce619bc0098892812717d42ba409182460092042c59d0a4101f6138873c80d7004c42b4067858e0242020c19904dd00b601680bf0eaa29142358041001a1a8c66c837507e10106020866f10ad010601680bf0eaa2914202844b0bda34741e88340805b11ac1d6802d008219e44134041817e112c235875507d2136c0b7803784ee0952016c02d10ad00ce2f88a588057113c41b401f8972089a00dc63101c1004e009801f08260002009c01300d600ac00d848500020fd40b784da803f006c019800115b2007a019c02b00260004016896f066a12cc2cc401f803600ac0ee80008037000414b801f0002006c2da802d0c5601041b7827709a1006e0358041005a12bc204862b092619242ea80010c9e0b3400d8375003e0fd42d38057007a04ec131401f810a01f4000806b005a004c015803f0f1e051c204862b095e124c0208025003e00342fd80950a760dd40198265006e006a019ca451246019c30c87670d2200ca042c00100d600b4009802b007e31943c7407d80d600b4009802b007e000413c85291ac21be2035c02d07de01ac037c4af0f2101ae0158001003e08a408581dc80cf023404587fe808b03dc534404180020b94209403d8966241a01bc001059a0242015c0db0001005e29886e480270004016827900260f1c23e82a28027004c2f6802d04f20eb423780451a39004e000802d0c5626e420385ed12460ef400f800d005a18ac00089230c6e0b3404a801704d61fcc3108229100209e440287830fee185430b82650bf626e401281f50abe12ac15183730ff2021426880f112e600ac007878f05f22b6426b80590952004c27c872d0db61c5c3b982af0cb217442c6869b0a762492009c00f091224d4310836d05fa004c21b80790e36025c2e04017805a09e431580011246007c00685fb012a07d42af8037089611ec1b9803d0fee20143fc88010e5614c43b3875d0d2225a40208349069e294403d807d01e20db4395875b11a2084c38b8531024e07ec0578016808303c427c403d805a09e43158001003e00342fd8637059a26e401281d501161b544558a830eba18646b0807c806f00b43158001124626e42f680a512b100ae0008265045225cc1434001803e003433a801f001a09e404e8197007a112c03780010fea20b4417802b080614dc327810d004a0b5c242882701321dc41a68621045e24e406f402b80de20bc04e882d00021fd400f800d005a09e40cb803d006e0eb40558095090a041c1f7855f00d614a4071852b0b7a14e401584b30922133402b867106d2019c28c8041064e191c054857c8057007c0068279013a065c00087f5105a02ac04a806f105e041c2af806b0a5600dc01e848507de038c1bc8093041206041fd8787104a112c2cc81470b8a0a2c01282bf01d6107c36a8a8311c200ac4aa8355136e04dc02b805905f5027601e806f005a09e400083ad067211f423d855f080602540df88330fea20bc06a8826810b11f45b5808509661bea042c47d017900f60168279000218ac04280bf007a17b431b82a312b21a4c2ab403d810a02fc000801f001a)) (q (ReplayFast.packedGroup 6 0x15a07cc13b04b502262eb85d500cb05b40d3406389aa011c02ec15700ad00f62ed85d70baa19bc33b8089001a069c0ac814d00ba0fa41fa8b1d007a015a02ec66f0baa175c044800d02b219dc02e87a10cda135a02ec66f0baa175c044800d027a01741ba8159034e19dc2ed81e7105e11240a080570216016433785d50bae0224006813d00ba209c297806500aa11840d382f90cee2094252808d01821fd42f98833069a137c20d870b0e2222fc36d86ab11821d742d484f9154205f42af863f0ad2159c2b0826519d6251409d801900c620341c481e907c606dc382817701f212520f3c0bf00ba02240328677085e1214269405d8cde17542eb8089001a04f40ac81a700ca015433b83ef01861e84232816d00ae042c252805d0abe054c417837707f6148c1a48501106614ac26f8bca82a70fbc3c8410b82ca135a013c54507de015c4ba81f3004e042c0a940898cde17542ec81e7011214cc09e851e8113079c33b866f005e022458e83e90312078433b866f013a0ddc0f3802f01122c740c4815900ae07ce4ba85450216148a0f3c6770cde00bc0448b1d07d2019402a809d105e0fec22881890952209c0f3869b06da1c6438e89690d5a25d40f9858d067620cc2a080fc83e7327c2dd85410abe07ca0f3c6770cde02741b985d50bb204f4293408980ca015433b866f013a17540f3882706e621540a6809d105e0fec228818909521a6c38c896912ea07dc2dd84cb011107de2af857103e71a3441941e78cde053433b818907de07864ba8bfc83bf11a42c940658cee19bc032803b83be17c441985f50fea175c2ea800d0b1a05640a6813d163a137c098803b08f611bc3d0826b104e037c41741df8be220cc2fa87f50bae175401781e7001a11ec23e846f0b1a04f441387a104d6078441741dd82b2068a032c6770cde0274417818903ba17c441985f50fea25d40ef822d00ca209c23e81db09961e84135859303d7163409e81e189be037a0efc6770cde06244ba809d005e07742f888330bea1fd40f08b1d086a077c0ed8a3a83c3157c2f888330bea1fd433b866f0bae17542a8846903460b040c081db03c2015c04d83f5104e136c068866d0f410786337817883bf157c0ee85f1106617d43fa86770cde175c2ea8435058206040ef81a3193e14a42a28225104e16c40bc803a83bf056409e803b0f4209ac1d2804880cb06240178089163a0fa41eb83cf0b7601940ac805683bb17c441985f50fea19dc337841d03c2077c16081810ad207720f3c5d70baa003402381a709aa056430140898bae17542ec814d0aba068c101805707ea022426d41e18cde19dc20e83c90be20d9409cc3ef0aae15142698139005e25d445b8d6e83bf20cc0958945104e0d9408583e9026214ec2dd809d09be16340ac882f007634ac06f41dd83ba209c1f7822d0aae134c10c8a5e83bb20cc1bc80d106ca1e841f48131007606240ac801083b70b04225847b08fa209c1fe87a083b304f42db41098212184a0b8c10905e5046e0848170820704240814025823600920ebc2e70049073e176802482af055c012416582ca00920aac1550049058e0b18024838f0b6401241c1859600920dfc2eb004906ee172802483730b7401240ff81fe00920d8c655071906b632a84c4801b198c00641a78cce00320d1c6650019065e334800c831312e4006417f897a00320bdc319001905e618e800c82db0c7c006416b897600320b0c5a10019056e186800c82b3167c006414d8b2e003209ec51b001904ee18b800c826f156c00641338c620032096c62f0019048e304800c822f182c00641138c660032083c4711215031e1ec80c6820b181419841018c0a09d2053c465014d03ae1628576815f11846cc4079815e01e200dc01b10c5037e30284e081a311b44fc40c5893a0412010c27b0041030e24082e2818309ac13f40bd84e6092a058c5fd0c1902a613584ee814309ac0f9409b84560342047c21f08b90176115805c80ff14fc1ae40778a720ffa016c46d00590156054882c809f099412785dd02ea02845df807700aa013a03bc5dd0bc6096c1498c8880ab189c029c677106d013e132846f080a02ec12785dd0bc62abc0ba825b12360a4c1908057096a011a00fc5e10baa132c576401d906e20bc419882707f63584228834d06da06c41c186f30c7a2faa00dc119131e10bc1b9400585160092000c0070152099c1ec80010be219e405280050cf600cc42b801b039a221400e8675001a02f4306875b0ece1c5c481860b003e10ac2f383f9080e0f9c64384a90a1a01dc0be8aef1041007e00d8007015200042f8811100f61a5c274817d0575007600380a9000219ec01985f1003607341b980a50cf2215c1338111034617942f88dad0e0608bc29780c08037001c054800106920d8400d867519b2003200dc0010036001c02a80a88037029433c80070152000433d803310ae007c13383d90c1a14bc3b286f500a622141b68385014a19e400380a9000219ec0198857003a006c13383d90c1a1d9c481808f022201fc373875b11a214bc4238795009e031406180b1047603ac2e7832f03ee161a027c01b04ce029433c80070152000433d803310ae0f6430687671206023c3ad852f108e007c088815917aa07e4177401b84ce04441ec80010cf2029404d8767120601fc00288470f2a) (ReplayFast.packedGroup 6 0xec3d08209128a011c021882f08b618643b3890303aa044c08b80dd0276025c0d3814d03d604f40c4802f163a009c413403b801211f402e8265022e035c01d405d801211f402e8139104d017602d803d001211f41bc81ed105e07ac13d80d7004205e435c8224808714a42958531027a047c413401d8fea002400e82650412045c06b847d00770914010401d80121fd41ec805b0f0e00743d08115104e14c439587670eba240c4b4803b105e0dcc0f58117014e03c40b1880d18e6068c117861f0d3200f42f286a500f610ac0d283490ac22dfa01dc09d007607b200ec0fb0013016c02a80090086017400e8195007a34b4342401d928a016c02a8009008601740ca8265094a18e432188270a620d342308239007a0b3c4ae880d053e187c623855f0216137c08c836d085e0fec00e841507c21c2c37685ba80bb09943fa8241013210bc4a280c1104e0dcc08e81e8808701743fa80550012129402d89450086209c2a283ef025614142de8469086a1e8409e8b1d011a14ac017840d09a611d44174043894a0d3423080c30f4202345958042818714c42528461069a088c08c405d80aa0024252805b058602644a2805d104e03061f78545025616f4234843502b204f458e852b005e030406187a080bb0f6429884610dad0026004826500ba075c01e889c80bb0024132805500b61fd41208209022e10bc1fd845101ca10440ad8531069a0dcc078805d0abe18f420a870b0d76042e09e858280bb0d341fd83d90d6a2f2c27c82370c7631da004c05b0012075c01e854a808702c41024009928a01543fa80090f4202a4413854507de04ac2de8469086a056458e802f0216017426b400987b218e4412878701ca104428a81e70a620d3430c8bad0ece1d7448188bf12d22dc46068043069a22fc5b88969001212845fd416382f205b402b83f502ca00bc0b1412d802605640f5866d0aae215a05bc0dd00be06d42d7405f8026017c442845910ae0fbc0aa817e80bf04b423b809d0246086c2f28133088613041db80b700bd05fe2c9816b898200bc269413182da015a094c569069a323c2e38bca823704746218c56808f0274083840508de04c409683b7026604a426a8047023504b6096814d043505960ef83ed076d058e1078197026604b40b68593086a0eda0aac05102a9056e2408554812b02543da401f87ae136c26a83f50312007c04b8056822b155c1f7847b02ae05942698057005e05640ef8593086a2c72068c7a1104e00b4068804916e604f406e40ff8bde06fc32640fb88fa03fc072855707ae0d92070c0b911650026230834d0a62325c27f84f916fe002434a84bf0d7e061a06ec1130385024609980fa80b7024402d4097822605ec0ee405b812e016c41980a582b609dc125405b80b6058c40280010f62046421780dd06ee04f4303405b822e016c0b18115106609dc0ad80a504520a1c58981bc814b045441980db0f6200b40708163100a022c0528277068a08ac11081470f1e07544b988710da905860c484d6827304ac014813908f105560c480c2817302e408340e1812e0382093c11701f10386048812701c104fe010817902a1049e01a815b156d038602d88930cf220ca053c11301c102960b182031009024602d812680e311f404f809080b7016c052883280b7004c339801302c6016c40283d90192036c3d8826b08d6029c14b8277041a01c440e81bb045e053c04581d50ec222ac00c88670eba082c0bf874b19ce3582038c15b019208f4106827709ee01c40b08a5f066d029e0b1805b100a029c15f8b4e814f0a7c0b18805052e09dc0aa82a9103901161ec804480b7029c02d862903e9029e06d887702c6016c40283d90f6229fc135846500260804053813f140a194c1548779103904fe1148013027e016a053c01310ee1ec40b1880504d6016c1958345014e05f4063813f8ce614a40a685b8814f0d140e2405b80b621dc2f6864903fa032202dc05b076e07fc0b1880507b2004c24e820b027e036c3d880a7095504fe2948a951ac1016e009862b03fe058c40281fd02b6083463f816b027e21dc44081fb0c9e026424e83fb089a207414f820300b5058e0b18893022a20cc16f823509d61a0a128c0190195092e08b825a83db11bc04e81311a39058e33781151066056c08b849a82ab16240aa816303da183a124c11702760542123c117177d09160bc825a848704dc09e853b1355090608c8208847b056c08b81a2847317fc08c4231827a068a115c15b0679008e01189c68123024407f41c78bda071c32640938146075c04940919aaa0242097c53108c204bc4a04227832e0fbc0b681e0844b045c0bc81a2844717fc1fd893d0c31086e04e81230019085e04e812305fd070e08b81c280fb0b6c03e42158332121c0ca41b9806a06e419f42138a8a0fbc492421182b2065a107c1170019083608b815b034d082e0fe8137019204f40ad81a282870e2c1c783328253050c09442078bda2f12101c26b01b61ec2100c49d03ff06ec32741fd8ce6004a0fdc2cd053107de009883681af07cc13d8175022e097c06b8cea83e719cc009872283d304f40b94107880a11bc091809d020e1d3a005c7670eba240c4b4800a83cf112c22884d5013a20ba0e1c13b034503fe04f842481c303840e1858b01fe0a6a0dbc4a9013a34d4417414182f2))) (q (q (ReplayFast.packedGroup 6 0x8a4209827703820cf441089ed13e2215a005c6730005001e06d80030cea07f441b4003814a000c012800b104e016c0038027003a00843fa801f00a604f429d81370192005c006814512ea010c64f83f700da02f200fc02500b6000c01380070016209c33b8837003e157c00e80210fea17bc0648648803f009402d8027000e002c413801d00421fd4001853108ce19dc41b87a1004601540a7824700421fd42f785fd0f42048c00f873712d21a443ae872b04ca029c4ba854700f605d412f81ab015a094200fc4050246032400f82d30bde137c29884f9069209cc053825f020619245eb861d16a9008e26f8ab1069a1c5438886bd1182342427c81d303a20312010c7a10412022c07a85b0803b000c012800b0cee20dc064801d002e04dc29d813d001a05144ba8043193e008c1fb401d804a001c01380c9003a015400f89790492042200ec0250472002c41388250f0e001c013800300b6102c24e812f04ca00742f78119085e120c08d401d84ca1fd408c80990239002e0128003001604f409b8677106e032400b809b001a05140a0400b804a016c01380070f0e0de401087a1000611ac00587f504e60074123400b8bfa14ac0c0826b057e1864022800a804300841408068804300940018053000e009c0648021026e04f400b809b001a051402b817b0b4e0424326402180520084132811700be0542010c02500b614ac00380270fea0afc0c0823906f21e1c001811908ae28340058618800f0084012803b000e1fd201dc00300760094010802700b61e84135818108d6032402e80550bda071c324880d0abe2d544f88049080e209c29d813d002e026c59381e100ae050c042405d8f4209ac0c0846b0f0e0324043882700ba04f400b809b044a04c202ec26b0a5601242af80c68077008402e8025004201c42f68027013e03243248b550afe15cc01d80e880e3015402d8027004a1fd40c08003023209ec2178071104e0dcc2418c5703d101c613d8069822e26ba02fc16d19cd01760df896c80770d9404f847f12b235ba013c0030cf60084001805b0322100c3fa810b07b214ac01d87a1041211ac3a5876712061a4408b802703aa27bc09d8b3a807706443fa8403128a032408c8031007607d402a403b84f6042c04c811d1262209a018c403004f073c32740218042009633d80028043014c001401f8bda192c1038b54802f04dc1184009822e0ee2003c0c901fd000e0528013000e002400b800100ee202413981170d9e00ec00180210076079405f8247013a041c23780bb1a9e133c036806900e5000e36781e50bea016c05181d7003e0354002810f085611ec44283491aaa0d9442b8003004a0eb454389a2804303e40b8401f8bea028c21340178012063c003800900b6017407b80e100ea008400f8679023204b406e85af093e22ac3ae8017004d0086004805d00ea044400380e101ee11f402d8077108e09ec08c80b90042087c018812d10ae0dcc02f80dd0a6203c42d78619016e1d6c3b3817d030a234448180f30e72129c06f80830241008613d847d013e00ec010405d931a001a013c05d10ad007e003847d01ca155c00f82f100e1001e0098006803b029c6c340078012007402a8007004d007600e805519ca016c0048077110a09ec01d866d0102215c2408029184e339a040c379069a0dcc001816880ef19e4004405d87de024a021c13d07b9007602d800900aa001c00e80278cf2025200ec05504f6046433c803110ae009c07b8195040a00ec08e807b176a010c00e40278a6211442ff8026808706240444031843e12041f7816b0459009e30c845103d604142c18091098100260098031004e01740238031004e01743d08009105e116c02187f504e6093c031c12702e1010e0048027106e0b1402d8569006201743d0818103b608241fe8cdf0092209c294804300ee0fbc0ec8219033e121a018c02700ba002402d805503ee1e8423280ed0fea09cc01880a712ea010c04b8d87104d00c63d0882f0366187c093880c804f004c013811700ba1e84018826504d61fd42fa80a303ca10ac0878427007611ec0028d55004a2dac12f4031804e00c404e846f00c605e4108403180b60024013805d0f4220bc22d8031048e1fd2018c8370ad2060406880490101009e009803104ca009c04e803b000a029c1dd8056814f05b4386403b822e0912013c05d0f4200c413587f504ca015402d8009106e15a441780a707de02ac4ba81e11b0a08b40a68159027a009c10a4031906e01743d0800900b600ec04e803102a6209a018c09d00aa1e1c01880a90bfa1fd44d18997027a05cc21e817900c500ee02a805d001220bc2ff803b07de02ac4ba81e1045a05340ac813d004e121a055c15703121662040c13d0aae0fbc0ab81e080631cac3ae8969117e0d3429884650ad22dc401880af06f613e40c1808080bb017423e811701ae04fa049c15503c101760fb805b001215a4049826500aa0464228805d014f11441fd842f022e016c41383730a620d3407884f90e5a1aec0f44097894a0b1407585c90251024e0fb80550232114413d82390012016c01d805d80ba03b43fa81551ac501761bc841080771144217805b0f0e209c1b985310c3204040f58172803b02ac02b400983ee00ec00e8009131a011c123403b803a024c004401d8012016c3fa83d9003a) (ReplayFast.packedGroup 5 0x4ac25281af0652106a007c04b011a007433b8949106e1c540078191065a240c3fa8ba5101900960258031106e00f400e801b0049008606a80210392317200fc021003d0136026883680c3012c33a81f280bf006c005801d004901762e780dd0b1a037a02dc14b16cd0096010818b0049012e13b801b0452012a003c035048619d43378007106d000e03f8002806700cc001405981fa000a02bccab000501460d0800280830104001404d8b1e000a025ca7b000501265db8002808b023c0014043872e000a01dc193000500e65c58002806f31b4001403584f2000a014c5710005009e2bd8002804b141c00140238a12000a010c4e90005007e0cd8002803b0f34001401b8a82000a00bc199000500462f98002801f17ac001400d8a86000a005c5f10005001e001886104ee006a001c00b000619bc001867503ee003401a8007016a13da006c003001e003400987b2801f003c003807d002e001c0078011003a025402d8015068a0fbc0f785450982007c03081e3046614ac071823f0a920974086401f8826003a00ec011012a003c02d801500d6028414f8412802b004c404401181b6003e0018675002e07da006c0030cde000c33a81f701b6004c3da8013000e0f6c404826b000617ec02d841304ee00e405a81d511561d74395885707de11ec2a280d901de13046a384b309a5001e001866f0016000c33a81f7000e23ac00580030cea07dc003800f12520a2400a800d017e0dd400e801102ba057c3c74011800e002c13e82290026000c19e8ad906160c241fa8011035a135a008c003076a16040d88010803b0794009846f0c220bfc01b84af02de06341eb843316b90056005801300060fbc10980d908f616042a8855709a635bc0ae81cd0359003e0058007000619d40fb827d0452003c0c680f2801f002c001867503ee001c13e82290372003404684650026019c410895b108e1e542fd805b09be14ac00e8857001e007c01b8ad9110a0a1c1b68be903e201e400a401f80b60d3402c804d009605bc1fa828705f2008400f84a909ad0086001805b0e5a1cd436d88e1055e1744635401f80b614ac26f80030c4217ec27c89830abe15ac2b181cb00221db42c683c502ed007613e82290372023423280d90a8a27b42af8287067a01444b9895f028e3614056801902fa032c35b8a18801b000c005867503ee036c04a40078006002c00380130439001e00b8007001a002c001867503ee0254135805b000617ec0ce88ab0eba1cac36988c10302004c42b812500b5001e00380178cde000a006c0030cde003400181fd10110036001866f000e000c33a805b0016004c04a8837006a)) (q (ReplayFast.packedGroup 4 0x14bc550840d0eb61d9c3ae81a911a21a4445f854d0246027402d841b01ce105c2b6856507f2173424a8449015a033c066837f0292144c28b81f90889000e02583ef058a1e8402a808d00c2119401180110082005c00183b7026600bc006855f0a9a135c359814701a6089c00c85ad04e62362006c00d045a00dc03289748047012c1f7800d00aa12943d087f5004616fc02c855f00520edc0b3806f0351008e1f7806112ea06240b684d7026a045c13140058096001c030801d00160154007801b004a00440208023035e2a843ad8717036e00ec01383b70266083c03081590b56001401f4025800e012c030801300aa1e843fa84c9004606bc550875b0ece1c5c48181b716962aca011c06107de00942df80590b7a00a41db8159005e01bc00285988017001c025800f0f42018401a8837003a00cc1ba8827042e20bc00582c500461fd4016c061048d008e025800701621d9c481808b174a08ec02e880c8017012c00387a1003a00cc41380b10eca1bd40258061022e1e84019802d0016006c011802700520edc099840700ad008e02580070066209c1ba8217105e0db4297802306920e0c1f085bf004b08644ba800502c1008e025800b0072094c011401d809600d4029400f8096001c012801d0f42010c02f834900aa1194046800f03ee) (q (ReplayFast.packedGroup 2 0x52002c67b0007012c030800304ca082400d87f5022e004400b824d000a001c005801300c6010c14280448017012c00182090fea19dc02640078096004402481e5009e015a002c017002209340208021003d000e02580070bfa1e843c3882500c2003c005805508ca00740fb8005011a129400181af06ea) (ReplayFast.packedGroup 1 0x28804b0002000c0598061000a002401540058cf2000a000c04b000a001c0308047005a0002003c00101460124000c0030cf2001400180950002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478369 : (runProg 6 (evenMask 217) (s2478369,get4 s2478369 0) p2478369).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h81 h84 h91 h110 h120
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u83 := (R u91 (R u84 (R u81 Z945 81) 84) 91)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have good : Claims4 f s2478369 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4026,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u71 Z1165 71),(R u57 Z2076 57),(R u57 Z3010 57)⟩,⟨⟨Z444,Z4141,Z444,Z444⟩,(R u84 Z1434 84),Z2267,Z3319⟩,⟨Z641,(R u91 Z1580 91),Z2584,Z3670⟩,⟨Z882,Z1834,(R u120 Z2794 120),Z3901⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4063,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1222,Z2159,(R u57 Z3118 57)⟩,⟨Z482,Z1501,Z2346,Z3359⟩,⟨(R Z703 u110 110),Z1603,(R Z2643 u83 83),Z3724⟩,⟨(R u84 Z1008 84),(R u37 Z1873 37),Z2843,Z3945⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4087,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R Z1314 u58 58),Z2218,Z3178⟩,⟨Z547,Z1518,Z2430,Z3500⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),(R u120 (R u84 Z2686 84) 120),Z3791⟩,⟨Z1053,(R u37 Z1913 37),(R u57 Z2920 57),Z3966⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4118,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 (R Z1392 u83 83) 91),(R u60 Z2237 60),Z3257⟩,⟨Z583,Z1540,(R u57 Z2493 57),Z3613⟩,⟨Z797,Z1755,Z2758,Z3861⟩,⟨Z1120,Z2011,(R u121 Z2937 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1177 u83 83),(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨⟨Z451,Z4147,Z451,Z451⟩,Z1470,Z2276,Z3325⟩,⟨Z652,(R u91 Z1584 91),Z2590,Z3696⟩,⟨(R (R Z887 u17 17) u20 20),Z1844,Z2799,Z3915⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4068,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u120 (R u84 Z1226 84) 120),Z2167,(R u121 Z3136 121)⟩,⟨(R (R Z490 u66 66) u73 73),Z1505,Z2382,Z3385⟩,⟨(R u7 Z719 7),(R u64 Z1616 64),Z2647,Z3756⟩,⟨(R u84 Z1016 84),(R u37 (R Z1888 u5 5) 37),(R u120 Z2886 120),Z3950⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4101,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1332,Z2222,(R (R Z3205 u110 110) u128 128)⟩,⟨Z557,Z1528,(R u64 Z2445 64),Z3531⟩,⟨Z759,Z1712,(R u37 Z2703 37),Z3821⟩,⟨Z1076,(R u101 Z1937 101),(R u57 Z2924 57),Z3971⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4123,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u60 Z1407 60),Z2241,(R Z3261 u128 128)⟩,⟨Z593,Z1544,(R u121 (R u81 Z2523 81) 121),Z3620⟩,⟨Z801,(R (R Z1763 u66 66) u97 97),Z2771,Z3866⟩,⟨Z1125,(R u120 Z2051 120),(R u121 (R Z2945 u89 89) 121),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4053,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1209 84),Z2132,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,Z1476,(R u101 Z2317 101),Z3335⟩,⟨Z678,Z1589,Z2594,Z3712⟩,⟨(R u81 Z895 81),Z1852,Z2824,Z3925⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4072,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1245 57),Z2191,(R u121 Z3143 121)⟩,⟨Z500,Z1510,Z2411,Z3432⟩,⟨(R u7 Z725 7),Z1634,(R u60 Z2661 60),Z3778⟩,⟨(R u84 (R Z1020 u83 83) 84),(R u101 Z1895 101),(R u120 Z2895 120),Z3954⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1338 u89 89),(R u60 Z2226 60),(R Z3209 u110 110)⟩,⟨Z571,Z1532,Z2479,Z3566⟩,⟨Z774,Z1729,(R u101 Z2729 101),Z3833⟩,⟨Z1094,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57),Z3975⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4131,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u91 Z1421 91),Z2251,(R u64 Z3268 64)⟩,⟨Z598,Z1548,Z2541,Z3652⟩,⟨Z805,Z1799,(R u120 Z2780 120),Z3876⟩,⟨Z1129,Z2055,(R u121 Z2980 121),Z4016⟩⟩⟩,⟨⟨⟨⟨Z141,Z4057,Z141,Z141⟩,(R u120 (R u84 Z1215 84) 120),(R Z2141 u58 58),(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,(R Z1496 u89 89),Z2336,Z3341⟩,⟨Z695,Z1594,Z2632,Z3718⟩,⟨(R u84 Z905 84),Z1867,(R u120 Z2836 120),Z3939⟩⟩,⟨⟨⟨Z293,Z4078,Z293,Z293⟩,(R Z1310 u58 58),Z2201,Z3158⟩,⟨(R u91 Z529 91),Z1514,Z2418,Z3437⟩,⟨(R u71 Z740 71),(R Z1655 u128 128),(R u120 Z2679 120),Z3784⟩,⟨Z1025,Z1905,(R (R u120 Z2907 120) u128 128),Z3961⟩⟩,⟨⟨⟨Z334,Z4113,Z334,Z334⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u60 Z2231 60),Z3237⟩,⟨Z576,Z1536,(R Z2486 u128 128),Z3586⟩,⟨Z790,Z1735,(R u101 Z2742 101),Z3854⟩,⟨Z1102,(R u101 (R u71 Z1988 71) 101),(R u121 Z2932 121),Z4001⟩⟩,⟨⟨⟨Z410,Z4135,Z410,Z410⟩,(R u91 Z1426 91),Z2258,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z609,Z1553,(R Z2562 u58 58),Z3661⟩,⟨(R u81 (R u65 Z856 65) 81),Z1818,(R u120 Z2790 120),Z3883⟩,⟨(R u7 Z1148 7),Z2064,Z2999,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4027,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1169 71),(R u57 Z2080 57),(R u57 Z3011 57)⟩,⟨⟨Z446,Z4142,Z446,Z446⟩,(R u84 Z1437 84),(R Z2270 u124 124),Z3321⟩,⟨(R (R Z646 u69 69) u73 73),Z1581,Z2586,Z3689⟩,⟨Z883,Z1839,(R u120 Z2795 120),Z3903⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4064,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u120 Z1223 120),(R Z2164 u110 110),(R u57 Z3123 57)⟩,⟨Z485,Z1502,Z2347,Z3372⟩,⟨(R Z704 u110 110),Z1606,(R Z2644 u83 83),Z3746⟩,⟨(R u84 Z1009 84),(R u37 Z1876 37),Z2847,Z3946⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4089,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1325,Z2219,(R Z3183 u58 58)⟩,⟨Z548,Z1519,Z2432,Z3501⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),(R u84 Z2689 84),Z3792⟩,⟨(R u81 Z1054 81),(R u101 Z1932 101),(R u57 Z2921 57),Z3968⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4119,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u91 (R (R Z1393 u83 83) u89 89) 91),Z2238,(R Z3258 u128 128)⟩,⟨Z584,Z1541,(R u57 Z2499 57),Z3615⟩,⟨Z798,(R (R Z1760 u66 66) u97 97),Z2760,Z3862⟩,⟨Z1122,(R Z2035 u56 56),(R u121 Z2939 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4033,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2117,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z452,Z4148,Z452,Z452⟩,Z1471,(R u37 Z2278 37),Z3327⟩,⟨Z653,(R u91 Z1585 91),Z2591,Z3707⟩,⟨(R u84 (R u81 Z891 81) 84),Z1845,Z2804,Z3917⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4069,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u120 (R u84 Z1227 84) 120),(R Z2168 u110 110),(R u121 Z3137 121)⟩,⟨(R (R Z491 u66 66) u73 73),Z1506,Z2388,Z3388⟩,⟨(R u7 Z720 7),(R u64 Z1619 64),(R u60 Z2649 60),Z3763⟩,⟨(R u84 (R Z1017 u83 83) 84),(R u101 Z1889 101),(R u120 Z2888 120),Z3951⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4103,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1335 u89 89),Z2223,(R Z3206 u128 128)⟩,⟨Z568,Z1529,Z2466,Z3534⟩,⟨Z769,Z1724,(R u37 Z2710 37),Z3824⟩,⟨Z1083,(R u101 Z1938 101),(R u57 Z2925 57),Z3972⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4128,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u60 Z1410 60),(R u60 Z2242 60),(R Z3262 u128 128)⟩,⟨Z595,Z1545,(R u121 Z2525 121),Z3632⟩,⟨Z802,Z1765,Z2772,Z3868⟩,⟨Z1126,Z2052,(R u121 Z2977 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1210,Z2135,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨Z456,Z4156,Z456,Z456⟩,Z1477,(R Z2325 u110 110),Z3337⟩,⟨Z681,(R u91 Z1590 91),Z2615,Z3713⟩,⟨(R u81 Z899 81),Z1855,(R Z2830 u56 56),Z3927⟩⟩,⟨⟨⟨Z287,Z4073,Z287,Z287⟩,(R u57 Z1254 57),Z2193,(R u121 Z3144 121)⟩,⟨(R Z514 u27 27),Z1511,Z2412,Z3433⟩,⟨(R u71 Z733 71),Z1635,(R u120 Z2674 120),Z3780⟩,⟨(R u84 (R Z1021 u83 83) 84),(R u101 Z1896 101),(R u120 Z2897 120),Z3955⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4108,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1339 u89 89),Z2227,(R (R Z3210 u110 110) u128 128)⟩,⟨Z572,Z1533,(R (R Z2482 u110 110) u128 128),Z3568⟩,⟨Z777,Z1731,(R u101 Z2736 101),Z3835⟩,⟨Z1095,(R u37 (R u7 Z1971 7) 37),(R (R u57 Z2929 57) u58 58),Z3978⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4132,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u91 (R u84 Z1422 84) 91),Z2253,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z599,Z1550,Z2544,Z3653⟩,⟨Z806,(R (R Z1813 u67 67) u97 97),(R u120 Z2781 120),Z3880⟩,⟨(R u7 Z1135 7),(R u120 Z2056 120),(R u121 Z2981 121),Z4018⟩⟩⟩,⟨⟨⟨⟨Z156,Z4058,Z156,Z156⟩,(R u120 Z1217 120),(R Z2143 u58 58),Z3105⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,(R Z1498 u89 89),Z2340,Z3351⟩,⟨(R Z700 u110 110),Z1595,Z2637,Z3719⟩,⟨Z908,Z1868,(R u120 Z2837 120),Z3941⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4079,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R Z1311 u58 58),Z2203,(R u64 Z3161 64)⟩,⟨(R u91 Z538 91),Z1515,Z2420,Z3439⟩,⟨(R u71 Z742 71),(R Z1656 u128 128),(R u120 (R u84 Z2680 84) 120),Z3786⟩,⟨Z1032,(R u37 Z1908 37),(R (R u120 Z2909 120) u128 128),Z3962⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4114,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u91 (R (R Z1389 u83 83) u89 89) 91),(R u60 Z2233 60),Z3251⟩,⟨Z577,Z1537,(R (R Z2487 u110 110) u128 128),Z3589⟩,⟨Z791,Z1749,(R u101 Z2746 101),Z3858⟩,⟨Z1106,(R u101 (R u71 Z1997 71) 101),(R u121 Z2933 121),Z4002⟩⟩,⟨⟨⟨Z440,Z4138,Z440,Z440⟩,(R u91 (R u84 Z1428 84) 91),Z2260,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z628,Z1555,(R Z2563 u58 58),Z3663⟩,⟨(R (R (R u81 Z859 81) u83 83) u89 89),Z1820,(R u120 Z2791 120),Z3884⟩,⟨(R u7 Z1149 7),(R u57 Z2067 57),(R u60 (R u57 Z3000 57) 60),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1171 71),(R u121 Z2093 121),(R u57 Z3013 57)⟩,⟨⟨Z447,Z4145,Z447,Z447⟩,Z1468,(R Z2273 u124 124),Z3322⟩,⟨(R (R Z647 u69 69) u73 73),Z1582,Z2588,Z3690⟩,⟨Z884,Z1842,Z2796,Z3907⟩⟩,⟨⟨⟨Z185,Z4065,Z185,Z185⟩,(R u120 Z1224 120),(R Z2165 u110 110),(R u57 Z3124 57)⟩,⟨(R (R Z487 u66 66) u73 73),Z1503,Z2348,Z3382⟩,⟨(R u7 Z713 7),(R u64 Z1610 64),(R Z2645 u83 83),Z3752⟩,⟨(R u84 Z1011 84),(R u37 Z1879 37),Z2850,Z3948⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4091,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1326,Z2220,Z3193⟩,⟨Z551,Z1520,Z2434,Z3505⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),(R u120 (R u84 Z2692 84) 120),Z3805⟩,⟨(R u81 Z1056 81),(R u101 Z1934 101),(R u57 Z2922 57),Z3969⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4120,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1394,(R u60 Z2239 60),(R Z3259 u128 128)⟩,⟨Z588,Z1542,(R u121 Z2516 121),Z3616⟩,⟨Z799,(R (R Z1761 u66 66) u97 97),Z2762,Z3863⟩,⟨Z1123,Z2048,(R u121 Z2940 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4050,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1184,Z2122,(R u121 Z3039 121)⟩,⟨⟨Z453,Z4151,Z453,Z453⟩,Z1472,(R u101 Z2313 101),Z3331⟩,⟨Z670,(R u91 Z1586 91),Z2592,Z3708⟩,⟨(R u84 (R u81 Z892 81) 84),Z1847,Z2806,Z3921⟩⟩,⟨⟨⟨Z247,Z4070,Z247,Z247⟩,(R u120 Z1228 120),(R Z2169 u110 110),(R u121 Z3138 121)⟩,⟨Z493,Z1507,Z2406,Z3410⟩,⟨(R u7 Z722 7),(R u64 Z1624 64),Z2650,Z3775⟩,⟨(R u84 (R Z1018 u83 83) 84),(R u101 Z1891 101),(R u120 Z2889 120),Z3952⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4105,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1336 u89 89),Z2224,(R (R Z3207 u110 110) u128 128)⟩,⟨Z569,Z1530,Z2468,Z3563⟩,⟨Z770,Z1726,(R u37 Z2712 37),Z3825⟩,⟨Z1088,(R u101 Z1941 101),(R u57 Z2926 57),Z3973⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4129,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u60 Z1413 60),(R u60 Z2243 60),Z3263⟩,⟨Z596,Z1546,(R u121 (R u81 Z2529 81) 121),Z3641⟩,⟨Z803,Z1773,Z2773,Z3874⟩,⟨Z1127,(R u120 Z2053 120),(R u121 Z2978 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u120 Z1212 120),(R Z2138 u58 58),(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨Z457,Z4157,Z457,Z457⟩,(R Z1494 u89 89),Z2330,Z3338⟩,⟨Z689,(R u91 Z1591 91),Z2616,Z3715⟩,⟨(R u84 Z901 84),Z1865,(R u120 Z2833 120),Z3935⟩⟩,⟨⟨⟨Z288,Z4074,Z288,Z288⟩,Z1288,Z2194,(R u121 Z3149 121)⟩,⟨(R u91 Z525 91),Z1512,Z2414,Z3434⟩,⟨(R u71 Z736 71),Z1646,Z2676,Z3782⟩,⟨(R u84 Z1022 84),(R u101 Z1901 101),(R u120 Z2901 120),Z3958⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4109,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 Z1373 91),Z2228,Z3211⟩,⟨Z573,Z1534,(R (R Z2484 u110 110) u128 128),Z3569⟩,⟨Z787,Z1732,(R u101 Z2738 101),Z3840⟩,⟨Z1097,(R u37 (R u7 Z1973 7) 37),(R u121 Z2930 121),Z3979⟩⟩,⟨⟨⟨Z386,Z4133,Z386,Z386⟩,(R u91 Z1423 91),Z2254,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z602,Z1551,Z2553,Z3656⟩,⟨(R u81 (R u65 Z843 65) 81),(R (R Z1814 u67 67) u97 97),(R u120 Z2783 120),Z3881⟩,⟨(R u7 Z1139 7),(R u120 Z2057 120),(R u121 Z2982 121),Z4019⟩⟩⟩,⟨⟨⟨⟨Z159,Z4059,Z159,Z159⟩,(R u84 Z1219 84),Z2157,(R u57 Z3106 57)⟩,⟨Z478,(R Z1499 u89 89),Z2342,Z3352⟩,⟨(R Z701 u110 110),(R u91 Z1597 91),Z2641,Z3721⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),Z1869,(R u120 Z2839 120),Z3942⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4081,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R Z1312 u58 58),Z2205,(R u64 Z3172 64)⟩,⟨(R (R Z541 u67 67) u73 73),Z1516,Z2424,Z3458⟩,⟨(R u71 Z745 71),(R Z1657 u128 128),(R u84 Z2683 84),Z3787⟩,⟨(R u81 Z1050 81),(R u37 Z1910 37),(R (R u120 Z2910 120) u128 128),Z3964⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4115,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u91 (R Z1390 u89 89) 91),Z2234,Z3253⟩,⟨Z579,Z1538,Z2488,Z3591⟩,⟨Z794,Z1750,Z2748,Z3859⟩,⟨Z1111,(R u101 (R u71 Z1999 71) 101),(R u121 Z2935 121),Z4003⟩⟩,⟨⟨⟨Z441,Z4139,Z441,Z441⟩,(R u84 Z1431 84),Z2262,Z3317⟩,⟨Z629,Z1568,(R Z2565 u58 58),Z3665⟩,⟨Z864,Z1821,(R u120 Z2792 120),Z3895⟩,⟨(R u71 Z1158 71),(R u57 Z2070 57),(R u60 (R u57 Z3001 57) 60),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1175 71),(R u121 Z2096 121),(R u121 Z3036 121)⟩,⟨⟨Z450,Z4146,Z450,Z450⟩,Z1469,(R Z2274 u124 124),Z3324⟩,⟨(R (R Z651 u69 69) u73 73),Z1583,Z2589,Z3691⟩,⟨(R (R Z885 u17 17) u20 20),Z1843,Z2797,Z3909⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4067,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1225 84),(R Z2166 u110 110),(R u121 Z3132 121)⟩,⟨(R (R Z488 u66 66) u73 73),Z1504,Z2353,Z3384⟩,⟨(R u7 Z716 7),(R u64 Z1615 64),(R Z2646 u83 83),Z3753⟩,⟨(R u84 Z1012 84),(R u37 Z1880 37),Z2858,Z3949⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4099,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1331,Z2221,Z3202⟩,⟨Z554,Z1527,Z2435,Z3506⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),Z2700,Z3810⟩,⟨(R Z1073 u69 69),(R u101 Z1935 101),(R u57 Z2923 57),Z3970⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4121,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1406,(R u60 Z2240 60),(R Z3260 u128 128)⟩,⟨Z592,Z1543,(R u121 Z2519 121),Z3619⟩,⟨Z800,(R (R Z1762 u66 66) u97 97),Z2770,Z3864⟩,⟨Z1124,(R u120 Z2049 120),(R u121 Z2942 121),Z4009⟩⟩⟩,⟨⟨⟨⟨Z61,Z4051,Z61,Z61⟩,Z1196,Z2126,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z454,Z4152,Z454,Z454⟩,Z1475,(R u101 Z2316 101),Z3333⟩,⟨Z673,Z1588,Z2593,Z3710⟩,⟨(R u84 (R u81 Z894 81) 84),Z1849,Z2817,Z3923⟩⟩,⟨⟨⟨Z264,Z4071,Z264,Z264⟩,(R u57 Z1242 57),Z2170,(R u121 Z3142 121)⟩,⟨Z497,Z1508,Z2409,Z3424⟩,⟨(R u7 Z723 7),Z1627,(R u60 Z2655 60),Z3776⟩,⟨(R u84 (R Z1019 u83 83) 84),(R u101 Z1892 101),(R u120 Z2892 120),Z3953⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4106,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1337 u89 89),Z2225,(R (R Z3208 u110 110) u128 128)⟩,⟨Z570,Z1531,Z2470,Z3564⟩,⟨Z771,Z1728,Z2722,Z3830⟩,⟨Z1089,(R Z1957 u110 110),(R u57 Z2927 57),Z3974⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4130,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1415 u20 20) u27 27),Z2250,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z597,Z1547,(R u121 (R u81 Z2532 81) 121),Z3644⟩,⟨Z804,Z1787,(R Z2776 u56 56),Z3875⟩,⟨Z1128,(R u120 Z2054 120),(R u121 Z2979 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1213 84),(R Z2140 u58 58),(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨Z458,Z4160,Z458,Z458⟩,(R Z1495 u89 89),Z2335,Z3339⟩,⟨Z690,(R u91 Z1592 91),Z2618,Z3716⟩,⟨(R u84 Z903 84),Z1866,(R u120 Z2834 120),Z3937⟩⟩,⟨⟨⟨Z289,Z4077,Z289,Z289⟩,Z1291,Z2195,(R u121 Z3150 121)⟩,⟨Z526,Z1513,Z2415,Z3436⟩,⟨(R u71 Z739 71),(R Z1654 u128 128),(R u84 Z2677 84),Z3783⟩,⟨Z1023,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R u120 Z2906 120) u128 128),Z3959⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4112,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u91 Z1386 91),(R u60 Z2229 60),(R u64 Z3219 64)⟩,⟨Z574,Z1535,(R (R Z2485 u110 110) u128 128),Z3570⟩,⟨Z788,Z1734,(R u101 Z2740 101),Z3841⟩,⟨Z1101,(R u37 (R u7 Z1974 7) 37),(R u121 Z2931 121),Z3999⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4134,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u91 (R u84 Z1425 84) 91),Z2256,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z605,Z1552,Z2557,Z3658⟩,⟨(R u81 (R u65 Z847 65) 81),(R (R Z1817 u67 67) u97 97),Z2784,Z3882⟩,⟨(R u7 Z1146 7),Z2059,(R Z2998 u124 124),Z4020⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z4060,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u120 (R u84 Z1221 84) 120),Z2158,(R u57 Z3112 57)⟩,⟨Z479,Z1500,Z2345,Z3357⟩,⟨(R Z702 u110 110),(R u91 Z1598 91),(R Z2642 u83 83),Z3722⟩,⟨(R u84 Z1007 84),Z1870,(R u120 Z2841 120),Z3944⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4085,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R Z1313 u58 58),Z2217,(R u64 Z3173 64)⟩,⟨Z546,Z1517,Z2427,Z3488⟩,⟨(R u71 Z746 71),(R Z1658 u128 128),(R u120 Z2685 120),Z3789⟩,⟨Z1051,(R u37 Z1911 37),(R (R u120 Z2911 120) u128 128),Z3965⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u91 (R (R Z1391 u83 83) u89 89) 91),(R u60 Z2235 60),Z3255⟩,⟨Z581,Z1539,(R u57 Z2490 57),Z3609⟩,⟨Z796,Z1752,Z2753,Z3860⟩,⟨Z1119,(R u101 (R u71 Z2000 71) 101),(R u121 Z2936 121),Z4005⟩⟩,⟨⟨⟨Z443,Z4140,Z443,Z443⟩,Z1432,Z2264,Z3318⟩,⟨Z635,(R Z1578 u27 27),(R Z2567 u58 58),Z3666⟩,⟨Z881,Z1822,(R u120 Z2793 120),Z3897⟩,⟨(R u71 Z1163 71),(R u57 Z2074 57),(R u60 (R u57 Z3002 57) 60),Z4025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478369 ok2478369)
