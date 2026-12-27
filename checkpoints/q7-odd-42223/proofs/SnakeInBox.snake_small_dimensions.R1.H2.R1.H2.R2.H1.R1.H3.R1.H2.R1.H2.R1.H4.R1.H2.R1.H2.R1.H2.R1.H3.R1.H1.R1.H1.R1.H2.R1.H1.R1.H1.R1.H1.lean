import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2305115 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 92369446043676) (lf 286725) (lf 286725)) (lf 29140078338053) (lf 128107132035271) (lf 132507192107185)) (node (node (lf 95118293049477) (lf 123159530176596) (lf 95118293049477) (lf 95118293049477)) (lf 1053937981860438178) (lf 12544200349672429617172) (lf 17114587327)) (node (lf 7822230218758660702340) (lf 103366241058964) (lf 139103053766869) (lf 3522857)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 1108016365720617126) (lf 3539297))) (node (node (node (lf 4630585349) (lf 100067638165556) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 1925315) (lf 13651140118577370775602)) (node (node (lf 14026940557) (lf 17047535718) (lf 14026940557) (lf 14026940557)) (lf 1433647) (lf 1108007568621101206) (lf 3162371)) (node (lf 118209782161559) (lf 135252212498582) (lf 12913153249393756454942) (lf 3408183)) (node (lf 12819095707) (lf 1441187619047669808) (lf 15638241481) (lf 3482023))) (node (node (node (lf 581639) (lf 16107618358) (lf 581639) (lf 581639)) (lf 127004935774371) (lf 15906611405) (lf 2089207)) (node (lf 1220629) (lf 35737416622125) (lf 119311441764505) (lf 3178765)) (node (lf 84122774184073) (lf 104466222637226) (lf 6778806307) (lf 3178821)) (node (lf 88521357631641) (lf 55530505183301) (lf 130857723322538) (lf 3539325))) (node (node (node (lf 92919001325701) (lf 1966147) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824393) (lf 132505178546321) (lf 135256306680024)) (node (lf 86321931657363) (lf 8855301943827497320592) (lf 14832853147) (lf 3424537)) (node (lf 10404369013426501148690) (lf 103915996946589) (lf 1099008067021611172) (lf 3473749)) (node (lf 2885984291) (lf 7822338331541218279556) (lf 132507057627309) (lf 98966247473176)))) (node (node (node (node (lf 1204357) (lf 100066832859176) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 8560262142083443769540) (lf 16174948529)) (node (node (lf 1302673) (lf 17047388244) (lf 1302673) (lf 1302673)) (lf 11068262641749675245580) (lf 1098997070629994644) (lf 2089201)) (node (lf 30238650343447) (lf 1098981675319459988) (lf 121510330736797) (lf 3457325)) (node (lf 1302559) (lf 105015911309471) (lf 57731273269289) (lf 3457381))) (node (node (node (lf 9463472261) (lf 116560312827956) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 5436448837) (lf 2007269)) (node (lf 11879587985) (lf 4228243499) (lf 1777753) (lf 3252619)) (node (lf 6715326495144419672198) (lf 31339772813337) (lf 140202699579551) (lf 3522871)) (node (lf 14966841503) (lf 1441187618644951072) (lf 16175145129) (lf 3539315))) (node (node (node (lf 1630343) (lf 17047175226) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 778319) (lf 17114783975)) (node (lf 46732801122323) (lf 35737416605713) (lf 119311441666201) (lf 3162383)) (node (lf 119307280507017) (lf 104466155389082) (lf 59930430971973) (lf 3457353)) (node (lf 123705863954585) (lf 55531042021381) (lf 68726792478765) (lf 12886007872))) (node (node (node (lf 110511187435657) (lf 2080963) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915957412) (lf 6107603027) (lf 2072701)) (node (lf 117108525670547) (lf 3557187619) (lf 68725987057755) (lf 3195163)) (node (lf 120409073885339) (lf 1564735) (lf 1892455) (lf 3408215)) (node (lf 93469629776035) (lf 56630687899719) (lf 1648378493627121710) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 8560262142083443769480) (lf 974931)) (node (node (lf 927837191354318982) (lf 16107962464) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304812916909) (lf 52232641470487) (lf 2072801)) (node (lf 47832447049751) (lf 93696104730989123407855654) (lf 9298167940976811344028) (lf 3326257)) (node (lf 4228112407) (lf 140200551833775) (lf 128108608659625) (lf 3408231))) (node (node (node (lf 13221601413) (lf 16107601972) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 7315628109) (lf 16443547861)) (node (lf 1204243) (lf 16040468655) (lf 53332287348809) (lf 3449251)) (node (lf 31337759301653) (lf 35737953542185) (lf 53332690051105) (lf 3326271)) (node (lf 53330676293663) (lf 869299194305052832) (lf 7449976939) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 123158187999296) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 1827023) (lf 16577781943)) (node (lf 29138736029701) (lf 106114751783085) (lf 119311307448473) (lf 3293455)) (node (lf 720660063086346376) (lf 103916399665309) (lf 13134568226422340206660) (lf 3244363)) (node (lf 123705863938193) (lf 125907840344261) (lf 68726792233005) (lf 14362402902))) (node (node (node (lf 7379382255801213173892) (lf 138551887888456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1400875) (lf 1744981) (lf 208915598884956)) (node (lf 117108525703317) (lf 3691405331) (lf 53332555767885) (lf 3490077)) (node (lf 1286173) (lf 35738356211759) (lf 108203214782563847118798886) (lf 3211615)) (node (lf 55528088969251) (lf 8486466157489704943750) (lf 140203773485287) (lf 116558433779736)))) (node (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 1695949) (lf 1007667)) (node (node (lf 3288473609) (lf 138553766936676) (lf 3288473609) (lf 3288473609)) (lf 8707655931444491223180) (lf 103367511405016791359471638) (lf 1974497)) (node (lf 100615582834835) (lf 105015642742935) (lf 53332690034775) (lf 3473717)) (node (lf 10805829783) (lf 1581121) (lf 15638257833) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137507) (lf 15906513101) (lf 7986798679)) (node (lf 10134659219) (lf 16040452263) (lf 53332287332377) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 12986944727638820388896) (lf 3440961)) (node (lf 35736342700049) (lf 1614019) (lf 7181459499) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 14227767363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 89462576903014139050622984) (lf 53331750363153) (lf 16577798361)) (node (lf 46732801187861) (lf 132503030833321) (lf 15101272217) (lf 3211543)) (node (lf 972865490711117960) (lf 139100906021021) (lf 13134568226422339960868) (lf 3244369)) (node (lf 8265006124671624773776) (lf 125908377247941) (lf 130307900350637) (lf 16912539772))) (node (node (node (lf 24740957888517) (lf 16913129596) (lf 24740957888517) (lf 24740957888517)) (lf 102815948431523) (lf 12544200349672429731908) (lf 16980353213)) (node (lf 99516339626117) (lf 11363446580124630417428) (lf 68725987057693) (lf 3375401)) (node (lf 103914386186389) (lf 11732412989545260630046) (lf 1108016365787996358) (lf 3408225)) (node (lf 55528357437477) (lf 44535120437257) (lf 9372026984762365821102) (lf 126454038577176))))) (node (node (node (node (node (lf 548869) (lf 16107405340) (lf 548869) (lf 548869)) (lf 55528894341157) (lf 119310502125705) (lf 16175194321)) (node (node (lf 112711552966797) (lf 126458065109076) (lf 112711552966797) (lf 112711552966797)) (lf 26941055131685) (lf 1098999269854716100) (lf 1148553160883421374)) (node (lf 7822230220957683957892) (lf 134153036538020) (lf 121510733455517) (lf 3195179)) (node (lf 8117414157133615939724) (lf 106115691372719) (lf 1908841) (lf 3375461))) (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 1925339) (lf 2023669)) (node (node (lf 10805715081) (lf 16913399932) (lf 10805715081) (lf 10805715081)) (lf 3288719403) (lf 1108004270018969750) (lf 3187075)) (node (lf 100615985488019) (lf 1107989974220062870) (lf 12913148743045081579550) (lf 3424567)) (node (lf 14966579355) (lf 1441187619047669792) (lf 15638241449) (lf 3359091))) (node (node (node (lf 1122439) (lf 138550679928886) (lf 1122439) (lf 1122439)) (lf 100617059377319) (lf 14832738445) (lf 2023655)) (node (lf 29138736029715) (lf 35737416622121) (lf 15101272279) (lf 3195149)) (node (lf 119307280507029) (lf 104466222637210) (lf 7181492323) (lf 3375433)) (node (lf 106113677910173) (lf 55531042054213) (lf 1941613) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 1966275) (lf 110511187370117) (lf 110511187370117)) (lf 128104447402121) (lf 8265082710607389065360) (lf 8389615723)) (node (lf 99516071190675) (lf 8855301943827497287824) (lf 14967070875) (lf 3473689)) (node (lf 87421711769747) (lf 139100905971885) (lf 1062977070777794724) (lf 3490133)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 130307497500845) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 105564391079976) (lf 1335429) (lf 1335429)) (lf 99517145063587) (lf 7969930299079227113608) (lf 8892402629997261095088)) (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 11068532859376786292772) (lf 1098999269653250196) (lf 2089185)) (node (lf 47832447000599) (lf 1499191) (lf 139103053717661) (lf 3522861)) (node (lf 2214846491) (lf 140200551866551) (lf 57731139051561) (lf 3506533))) (node (node (node (lf 10000343173) (lf 117659824472116) (lf 10000343173) (lf 10000343173)) (lf 8412526040113757855906) (lf 7315529805) (lf 2007253)) (node (lf 14027071633) (lf 7449468967) (lf 53332287348821) (lf 3260675)) (node (lf 7895918115861830975622) (lf 35737953558569) (lf 8265145767599913156766) (lf 3359035)) (node (lf 1318945) (lf 12953575601) (lf 132506789159081) (lf 3228023))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 909391) (lf 17114783959)) (node (lf 15944596496389) (lf 35737416572945) (lf 14564384921) (lf 3211535)) (node (lf 88520954912905) (lf 106115557187765) (lf 59930430971941) (lf 3490121)) (node (lf 88521223381137) (lf 97926090784102505085681668) (lf 68726792429645) (lf 1597575))) (node (node (node (lf 110512261177481) (lf 125357748158536) (lf 110512261177481) (lf 110512261177481)) (lf 1044928033423917192) (lf 5704933395) (lf 68727732019293)) (node (lf 117110136283283) (lf 3557187603) (lf 53332555816989) (lf 3277083)) (node (lf 102815008776339) (lf 35738356244535) (lf 61029942616163) (lf 3473751)) (node (lf 1351717) (lf 127008023060679) (lf 132507192090855) (lf 109961363914776)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 125906229436579) (lf 8560262142083443753096) (lf 974899)) (node (node (lf 3288473613) (lf 17047486560) (lf 3288473613) (lf 3288473613)) (lf 130303739076749) (lf 65427317907479) (lf 2072769)) (node (lf 84022336846697872777953286) (lf 93696104730989123407855638) (lf 9298167940976811278492) (lf 3375413)) (node (lf 6375596055) (lf 140200551833759) (lf 16175145191) (lf 3457383))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 7315496973) (lf 16443547829)) (node (lf 1543675923) (lf 12819226795) (lf 53332287348761) (lf 3482023)) (node (lf 18143619751945) (lf 35737953542169) (lf 12986944728738600517712) (lf 3350935)) (node (lf 35736342732825) (lf 565315) (lf 8255283307) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 16107700288) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 1958095) (lf 16577650871)) (node (lf 46730922074117) (lf 132503030849709) (lf 14564368537) (lf 3326223)) (node (lf 972865490711134356) (lf 139100906021045) (lf 13134568226422340206628) (lf 3293515)) (node (lf 106113677861009) (lf 125908377215173) (lf 13429720636300764741676) (lf 15033491552))) (node (node (node (lf 7379454313395251101828) (lf 17047289928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 32438613270563) (lf 46734814781461) (lf 1711436586065690716)) (node (lf 99516071190661) (lf 1482805) (lf 68725987057749) (lf 3522845)) (node (lf 10478164982626875818004) (lf 35738356211743) (lf 108203214755541699262988326) (lf 3318163)) (node (lf 29140078338083) (lf 1646665) (lf 140203773452463) (lf 117657945423896)))) (node (node (node (node (lf 872488965) (lf 17047027752) (lf 872488965) (lf 872488965)) (lf 99517145063557) (lf 1794253) (lf 811091)) (node (node (lf 5435957257) (lf 17047519332) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486540) (lf 103367511432038939215052822) (lf 1974465)) (node (lf 118207768879251) (lf 104465886920854) (lf 53332690034719) (lf 3506485)) (node (lf 12819112095) (lf 35738356162593) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 73735) (lf 117659958689846) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 14832738501) (lf 7986798647)) (node (lf 10403094675) (lf 16040583343) (lf 48933972287513) (lf 3178761)) (node (lf 84628054252196339615170568) (lf 11585104751532957909034) (lf 15101206689) (lf 3506497)) (node (lf 53328528744465) (lf 1630403) (lf 16040960235) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 14228676692) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 89464347826477860678582308) (lf 12396576851988690042896) (lf 2007273)) (node (lf 46732801122309) (lf 106114751766673) (lf 14564270233) (lf 3326231)) (node (lf 1269787) (lf 106115557138605) (lf 128108474179749) (lf 3375445)) (node (lf 8265006124671490523280) (lf 117111747289221) (lf 139104127639725) (lf 2080775))) (node (node (node (lf 9887797112474236461060) (lf 2080847) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167038635) (lf 12544200349672429731860) (lf 139104127525053)) (node (lf 117108525670533) (lf 1387137825643986964) (lf 68725718556749) (lf 3408169)) (node (lf 121506572230805) (lf 106115691405495) (lf 1108016365787996326) (lf 3440993)) (node (lf 29139809902597) (lf 99135754527527676485877828) (lf 9372026984762097385646) (lf 16107372568))))) (node (node (node (node (node (lf 548899) (lf 17046929436) (lf 548899) (lf 548899)) (lf 55528894275589) (lf 128106595147913) (lf 16175194289)) (node (node (lf 253969) (lf 16107864148) (lf 253969) (lf 253969)) (lf 59926672416805) (lf 990910679573102740) (lf 2089213)) (node (lf 1237015) (lf 134153036538004) (lf 123709890928797) (lf 3244331)) (node (lf 8117414155484147122316) (lf 106115691372703) (lf 57731273498697) (lf 3391845))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (lf 125905692565637) (lf 1053962173398220994) (lf 2015476)) (node (node (lf 11879456905) (lf 2081008) (lf 11879456905) (lf 11879456905)) (lf 3288719399) (lf 9076798002144061472918) (lf 3195139)) (node (lf 118209782145171) (lf 35737953558581) (lf 123710025162911) (lf 3473719)) (node (lf 12819095703) (lf 1441187619047604256) (lf 128108474212521) (lf 3391859))) (node (node (node (lf 1237127) (lf 17047142454) (lf 1237127) (lf 1237127)) (lf 127005338443943) (lf 8707854109071898083468) (lf 2023639)) (node (lf 29139004465171) (lf 35737416605737) (lf 123709622509721) (lf 3244301)) (node (lf 88520954929289) (lf 855787295844155546) (lf 6913024035) (lf 3408201)) (node (lf 123705863954589) (lf 55530236715013) (lf 68726792478821) (lf 10201653272))) (node (node (node (lf 110512261111941) (lf 16913031292) (lf 110512261111941) (lf 110512261111941)) (lf 97318121808009) (lf 8855446076609906966672) (lf 8389615707)) (node (lf 117108257235091) (lf 3691421747) (lf 1810525) (lf 3490073)) (node (lf 102815008792731) (lf 139100905971869) (lf 1099005867796758692) (lf 3539285)) (node (lf 11476967587) (lf 8412670170696942895236) (lf 139104127393965) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 125905424130211) (lf 8560226109437932765320) (lf 1007735)) (node (node (lf 1433759) (lf 16107880534) (lf 1433759) (lf 1433759)) (lf 11068532859376786243596) (lf 1761367) (lf 2089153)) (node (lf 47830836371475) (lf 31339772698647) (lf 139103053652125) (lf 3178801)) (node (lf 4228128799) (lf 140200551866543) (lf 132506789404901) (lf 3539301))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 8412526037914533249156) (lf 5436448781) (lf 2007221)) (node (lf 14027202705) (lf 11879702695) (lf 48934106603593) (lf 3326211)) (node (lf 7896026205551422750854) (lf 35737953558553) (lf 9371954918371161129118) (lf 3244351)) (node (lf 35736342749209) (lf 12953559217) (lf 15638012073) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 116561118134336) (lf 22541666164741) (lf 22541666164741)) (lf 6715398561535624495238) (lf 1712335) (lf 17114783927)) (node (lf 29139004497941) (lf 11215841098488869093392) (lf 15101272277) (lf 3244303)) (node (lf 119307280490633) (lf 106115557187757) (lf 57731139018789) (lf 3162443)) (node (lf 123705863938201) (lf 97926681079912863791333380) (lf 68726792429613) (lf 1695879))) (node (node (node (lf 110512261243017) (lf 126457259802696) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915957384) (lf 6107619411) (lf 1711436586065690716)) (node (lf 86321931657349) (lf 3959873587) (lf 68725718605909) (lf 3391773)) (node (lf 120409073868947) (lf 35738356244527) (lf 57731273482311) (lf 3490135)) (node (lf 24741763391523) (lf 7896134315035445444742) (lf 140203907735783) (lf 10201194520)))) (node (node (node (node (lf 1597603) (lf 125355600674856) (lf 1597603) (lf 1597603)) (lf 99517413531813) (lf 630851) (lf 1007715)) (node (node (lf 5435957261) (lf 126459138850916) (lf 5435957261) (lf 5435957261)) (lf 6936768500368374268044) (lf 103367511432038939215151174) (lf 16980517089)) (node (lf 84023517438318590189256710) (lf 93696104703966975552176150) (lf 9298167940976408625308) (lf 3391797)) (node (lf 6375858207) (lf 9371810785588751483038) (lf 132506789404841) (lf 3506535))) (node (node (node (lf 13221666949) (lf 17047126068) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 14027432133) (lf 16443416757)) (node (lf 1812111379) (lf 16040452267) (lf 48934106505241) (lf 3514795)) (node (lf 84626873552489231146975240) (lf 31339638497305) (lf 12986944728738600517664) (lf 3375425)) (node (lf 53328528777241) (lf 680003) (lf 7315742763) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 138551351017536) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 1712209) (lf 2023657)) (node (lf 46732801155093) (lf 132503030849705) (lf 15101272265) (lf 3178773)) (node (lf 972861642219094152) (lf 103916399599773) (lf 13134550210374361710628) (lf 3342667)) (node (lf 123705863905425) (lf 117111478853765) (lf 132507057873125) (lf 1966087))) (node (node (node (lf 7379454317793767399558) (lf 1966159) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 10994736881380318601250) (lf 48933972254741) (lf 208915598770268)) (node (lf 117108257235077) (lf 1387139475112869924) (lf 53332555767837) (lf 3178789)) (node (lf 10478164982626875817996) (lf 34638576148527) (lf 108203214782563847118569510) (lf 3342687)) (node (lf 55528894275619) (lf 44535120453701) (lf 9372026984762366017742) (lf 123155503644696)))) (node (node (node (node (lf 1409359877) (lf 16107536428) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 1925325) (lf 811059)) (node (node (lf 3288604689) (lf 16108011622) (lf 3288604689) (lf 3288604689)) (lf 8707709974640019669132) (lf 1108007568621101254) (lf 1843393)) (node (lf 100615985504407) (lf 135252682399910) (lf 53332690001951) (lf 3522869)) (node (lf 14966595743) (lf 35737953509409) (lf 16175145189) (lf 3309935))) (node (node (node (lf 188423) (lf 123157516910646) (lf 188423) (lf 188423)) (lf 88858040197222780681601030) (lf 15906480325) (lf 7986667575)) (node (lf 10403111059) (lf 8781505959783715651750) (lf 53332287234073) (lf 3227913)) (node (lf 84628054252200188107210760) (lf 11585104751532957909018) (lf 6913040483) (lf 3522881)) (node (lf 53330676293657) (lf 1613893) (lf 15906726059) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 14362894422) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 89464347826474012186542088) (lf 132506252353737) (lf 2007257)) (node (lf 83417800140907063963435012) (lf 132503030833297) (lf 6241869907) (lf 3375385)) (node (lf 32437673631771) (lf 106115557138589) (lf 130307497435301) (lf 3391829)) (node (lf 1335331) (lf 125907840311429) (lf 139104396091621) (lf 2080903))) (node (node (node (lf 9887797121270329483268) (lf 2080975) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167055019) (lf 12544182333624451366932) (lf 1139544861982818492)) (node (lf 117110136348821) (lf 1387139475112755220) (lf 68725718556701) (lf 3424553)) (node (lf 121508719763613) (lf 106115691405487) (lf 1108013067185733798) (lf 3490145)) (node (lf 55528894308389) (lf 99135754527523827993837576) (lf 9372022478413690945710) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274378863047984037892) (lf 128107668906121) (lf 16175177905)) (node (node (lf 9961593105864873607174) (lf 138552693194836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926672416781) (lf 1098999269854716052) (lf 17114833137)) (node (lf 47830433718291) (lf 134152566636692) (lf 139103053717709) (lf 3391789)) (node (lf 8117414157133615890572) (lf 105015911309487) (lf 57731273498665) (lf 3424613))) (node (node (node (lf 4630814725) (lf 13893009460) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 1679437) (lf 2072821)) (node (node (lf 14026940553) (lf 17047715964) (lf 14026940553) (lf 14026940553)) (lf 4228259887) (lf 1108007568553853078) (lf 3227907)) (node (lf 118209782210711) (lf 31339772813353) (lf 140202699612375) (lf 3506487)) (node (lf 14966579351) (lf 11806208975238511067168) (lf 16175145161) (lf 3424627))) (node (node (node (lf 1368199) (lf 16107651130) (lf 1368199) (lf 1368199)) (lf 127005875314855) (lf 663631) (lf 2023607)) (node (lf 46731190509587) (lf 26941055115281) (lf 14564384969) (lf 3326221)) (node (lf 119307817394327) (lf 103366643761306) (lf 1876069) (lf 3424585)) (node (lf 106113677910169) (lf 55531042086981) (lf 59930565189677) (lf 12080701492))) (node (node (node (lf 92919001391241) (lf 2080835) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 5839167571) (lf 8389615675)) (node (lf 99516339626131) (lf 3959857203) (lf 53332555817045) (lf 3522841)) (node (lf 102814874558611) (lf 9298023808193998979228) (lf 9003074085041038983332) (lf 3359063)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 9298240007368015970476) (lf 10201096216)))) (node (node (node (node (lf 1335431) (lf 116559507521576) (lf 1335431) (lf 1335431)) (lf 99517413499043) (lf 8560262138234951729288) (lf 974947)) (node (node (lf 1695903) (lf 17047404630) (lf 1695903) (lf 1695903)) (lf 130304007577765) (lf 48934106488855) (lf 2072817)) (node (lf 47832446984211) (lf 34638307581975) (lf 9298167940976811344076) (lf 3244337)) (node (lf 4228112411) (lf 140200551866527) (lf 15638257893) (lf 3359079))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 8412526040113757855876) (lf 7315497029) (lf 16980549813)) (node (lf 7674638256168252833928) (lf 12819243183) (lf 48934106603545) (lf 3350935)) (node (lf 1253401) (lf 31339772715033) (lf 1843297) (lf 3277119)) (node (lf 53328528793625) (lf 12953559201) (lf 1925227) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 117660629778496) (lf 40133852209157) (lf 40133852209157)) (lf 8486285992611741450374) (lf 1695943) (lf 16577781975)) (node (lf 46731190542357) (lf 97318524526761) (lf 14564368585) (lf 3260687)) (node (lf 119307817394313) (lf 103916399665325) (lf 59930162274341) (lf 3195211)) (node (lf 106113677893777) (lf 117111747322053) (lf 59930162339885) (lf 14228185172))) (node (node (node (lf 6198790635083801870468) (lf 16107765832) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915941000) (lf 5839151123) (lf 208915598884972)) (node (lf 99516339658901) (lf 3691405347) (lf 68725718605853) (lf 3473693)) (node (lf 981871590655615122) (lf 35738356244511) (lf 108203214782563847118798918) (lf 3539287)) (node (lf 29139809902627) (lf 8486430125394151096454) (lf 132507192058031) (lf 13892780056)))) (node (node (node (node (lf 873787397950718084) (lf 16107503656) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 2214731785) (lf 16107995236) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486564) (lf 103367511432038939215151126) (lf 16980517057)) (node (lf 87421443301523) (lf 93696104730989123407757334) (lf 1826911) (lf 3424565)) (node (lf 10805829787) (lf 9371810785588483047582) (lf 15638257865) (lf 3309933))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 14832771277) (lf 2023543)) (node (lf 1812127763) (lf 12819226791) (lf 53332287332425) (lf 3547567)) (node (lf 84628054144109948558278664) (lf 35737953443865) (lf 12986944728738332016672) (lf 3408193)) (node (lf 53330676293661) (lf 811075) (lf 8255299691) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 17047224384) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 53331750395977) (lf 2023641)) (node (lf 29139004465157) (lf 97318390276241) (lf 123709622395033) (lf 3277077)) (node (lf 972865490711134344) (lf 139100906021037) (lf 13134568224772871192612) (lf 3178833)) (node (lf 8265006124671624773784) (lf 125907571875973) (lf 132507057873069) (lf 1966215))) (node (node (node (lf 24740957921293) (lf 1966287) (lf 24740957921293) (lf 24740957921293)) (lf 102816082665643) (lf 51132995510293) (lf 16980484285)) (node (lf 117110136316053) (lf 1387139475112869908) (lf 68725987057741) (lf 3309863)) (node (lf 10478164982626875768844) (lf 11732417495893935505438) (lf 108203214782563297027211302) (lf 3375457)) (node (lf 29140078370853) (lf 57729796874309) (lf 8855513644349823500462) (lf 125354526933016)))) (node (node (node (node (lf 2483101701) (lf 17047060524) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 1794243) (lf 679987)) (node (node (lf 5436219409) (lf 138553901154406) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488437388) (lf 999917878962077846) (lf 1144052859925168320)) (node (lf 118208171548823) (lf 135252682399894) (lf 52232909938719) (lf 3359031)) (node (lf 10671579287) (lf 11806208975238511067168) (lf 132506789388457) (lf 3342703))) (node (node (node (lf 319495) (lf 125356540198966) (lf 319495) (lf 319495)) (lf 100616656707747) (lf 13758931085) (lf 1684411688424226870)) (node (lf 84672462880915) (lf 1450033) (lf 14564384981) (lf 3293449)) (node (lf 84628054252200188107194376) (lf 855787295844155546) (lf 7181475939) (lf 3547567)) (node (lf 53330676293649) (lf 46734412161093) (lf 16040943787) (lf 3506557))) (node (node (node (lf 84122371432581) (lf 15033983072) (lf 84122371432581) (lf 84122371432581)) (lf 89464347826477860678565896) (lf 123709085524113) (lf 1908953)) (node (lf 83418980732527781374738436) (lf 132503030800529) (lf 14967087323) (lf 3408153)) (node (lf 32437539397651) (lf 139101174472885) (lf 1099008067021611204) (lf 3424597)) (node (lf 2617548835) (lf 125908377182341) (lf 132507057823917) (lf 92369177608216))) (node (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 12544200348022960848916) (lf 17114718399)) (node (lf 117110136283269) (lf 103915996881045) (lf 68725718491165) (lf 3457321)) (node (lf 6936696433977169445004) (lf 106115691405471) (lf 9076870068535266164902) (lf 3514795)) (node (lf 55528088969221) (lf 99135754527527676485877768) (lf 16175194349) (lf 17046896664))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a6192832d0fc1 0x13ae27585190a69 0xdcc24b861f0625 0x1262455c1110a3a) (w 0x22b631e810b0966 0x7941408421002d 0x22be1e184788843 0x20c4458c62d0cc1)) (q (w 0x82c10d80169167 0x7440e28090916b 0x1b243d8870c83a3 0x22e63dc8714916f) (w 0x1c5a45dc71f0625 0x1eb43a848bd8d62 0x22fe00384170d4e 0x1cf2460c7b90eb9))) (q (q (w 0xb9417b473d8d6e 0x23163d087889187 0x23262a988c78e32 0x1a9e00386a90d4d) (w 0x21c35287b30d95 0x57c0ae86a9800e 0x1e60bb817300f2 0x1c7a0aec7af0e71)) (q (w 0x232e39a815f8f86 0xb1411b839f0622 0x1e3a466c63b0656 0x190431248cf8f86) (w 0x1eda469c62711a3 0x235e39b88d58f72 0x1d8a46cc2e705ed 0x22f43dd48db8d6a)))) (q (q (q (w 0x237e0fe82f491bb 0x238616f806704d9 0x238e31485df0ac1 0x23962ef82230ac1) (w 0x942471c59d11c5 0x80c17a41e783ce 0x23a603f80ae91cf 0x14d2475c1f705e9)) (q (w 0x1abc36948ed89f2 0x3f418446af810e 0x1b243d886ba8613 0x188202ec08700ba) (w 0x75404846bb8f46 0x23be27e86708da7 0x1c6a478c0e5090d 0xbd423c88f391b6))) (q (q (w 0x18642a5854911eb 0x11e22a4c6710cea 0x1c5c3af82f50a9a 0x15262a487bb0d62) (w 0x19c43d187c30f69 0x1ee436f454b8c42 0x4ec3d1c7150a9b 0x1c7635b871c91ef)) (q (w 0x15f247cc4bf0939 0x1ebc39148fb848e 0x23f619b83a68e47 0x14d247fc1b70749) (w 0x1582480c4f5036e 0x1adc39449038b46 0x241607583048e53 0x241e3db87b90ef1))))) (q (q (q (q (w 0x1222484c4d30cc1 0x1df22adc65f0ab6 0x235c1d4490b8efe 0x243e2828486921b) (w 0xef42444911899a 0x245645a83069227 0xc7419081a50255 0x1b2c3d9874e922f)) (q (w 0x1b7248cc087082e 0x4e448dc71f0f86 0x68e0d1816e923b 0x233248fc15f0df1) (w 0x87413548cd86d6 0x1ebc3c345a58b4a 0x216e42d80168f0f 0x552381c7b30e05))) (q (q (w 0x1cda268c4d101ca 0x168433049219172 0x249607183049247 0x1282374c7b30dd1) (w 0x1e8437749278c96 0x119c23e46ef8e12 0x24ae27c81769253 0x1044207843507cd)) (q (w 0x24be1058302925b 0x1c22498c7b90f09 0x1adc37947098f42 0x113422784108de7) (w 0x24d635987189267 0xabc49bc19b0121 0x24ee11f831a9273 0x24f63c487a10ec1)))) (q (q (q (w 0x15521bfc37f0121 0x250617c893f918e 0x250e1dc83bb081d 0xf3c2324945802e) (w 0xc821e7c411081e 0xf4c2b24947847e 0x252e3d087bc9293 0xfc24a6c53b03b1)) (q (w 0x191420984110772 0x182633086090c86 0xfc21e7c3cf1259 0x19c24a7c6430c8a) (w 0x254e23f89518c2e 0x128a4aac6670ce1 0x19824abc3eb0c9e 0x11924acc627129e))) (q (q (w 0x24cc207841107a2 0x256e314866087a3 0xd8e31783630605 0xc7a4aec24704d5) (w 0x9ba4afc64d0726 0x17742b0496185b2 0xea449082fc92c7 0x1bb63dc86ec92cb)) (q (w 0xea24acc04912b1 0x83413549679242 0x25ae159809092d3 0x9ba4b6c3690685) (w 0xa5a4b7c2d90432 0x191c330429784f2 0x25ce078815492e3 0x25ca4bac8f308f9)))))) (q (q (q (q (q (w 0x90c048497389a6 0x9b40f1826e92ef 0xc0c07388b492f3 0x9d245ac62d060a) (w 0x9d6144828d0b6a 0xd222dac38b063d 0xc7a0bcc34102f2 0xb3c048497b8c8e)) (q (w 0xd1c0cd896a92fb 0xdfa4b5c1970686 0xe241a1437d86fa 0x9e41a3437f82ca) (w 0xe341c7809092ff 0x260e10e83069303 0xd02378c6b50de1 0x1d3c20b4985870e))) (q (q (w 0x261e13c833e8e9f 0x157a4c4c167017d 0x9dc4c2498b87a6 0xdfe1bf8090930b) (w 0x18643384985930a 0x263e1928964931b 0x254a4a6c1991299 0x1ac435a87bb0ec6)) (q (w 0x1d7a35ac7170e36 0x254e3dd875f8f5e 0x186430f867108fe 0xe924c8c6b505f6) (w 0x199c1b5867111ae 0x265627989909327 0x265e2aa88c705e9 0xfea4ccc6150c32)))) (q (q (q (w 0x125a4cdc3fd0136 0x2240ed499d88ce 0xad41a041d783ae 0x76e2dd85f90576) (w 0x166e1f8859b07d9 0x1aa24cfc7b30d49 0xc44087823b0472 0xb9c17a49a18626)) (q (w 0x4841f584a29347 0x1a8c3a68416934b 0x1ad635a82f68d47 0x1ed216ac2d50121) (w 0x1ec436a474d82be 0x37e00380df0d42 0x1b562d1821f04d5 0x1cbe367879b0e5d))) (q (q (w 0xc0a4d3c08706f2 0x13840b749a98696 0x2c11749ab8176 0x1f0c3b3422b8456) (w 0x26b606a82fc845f 0x26be11b858904b9 0x26c62c3823704b5 0x154c4d9c6150cdd)) (q (w 0x19bc46b83a0936b 0xc4246bc66706d6 0xc824dbc63b046e 0x72436949b98242) (w 0x26ee17388ea8da7 0x1e2433986150aa5 0x1c6435886b30f76 0x57437046b18e2e))))) (q (q (q (q (w 0x26fe3bf86e4937b 0xa7a4e0c5611135 0x4844ab49c38106 0x271e06a847c938b) (w 0xc7a2c8c5910ac1 0x15c09f49c98242 0x119c44749cb8976 0x273e1e18480939b)) (q (w 0x273a4e8c5a71149 0x186c23e49cf896e 0x13d44e749d38aaa 0x6f409c49d581b2) (w 0x14c409c49d78972 0x276626d86608a63 0x48425149db8b5a 0x277e29e855093bb))) (q (q (w 0x1d724f0c9310df5 0x1e8437149e38a9a 0x1e144e949e58dfe 0x6cc1d147858eba) (w 0x1d463a8841693a7 0x1bf24f3c1250641 0xda418f415d82ba 0x1bf63d786fc93d3)) (q (w 0x22924f5c2470639 0x1ec436449ed8d1e 0x23324f7c0870eae 0x27c645088cd85da) (w 0x2112359c6b30dfd 0x42c45d49f193e2 0x1cd444786b90c7a 0x22ee07e83048d73)))) (q (q (q (w 0x215a4f9c6cb010d 0x1adc37349f58666 0xa7e14f881e8d6f 0x1582370c7af0dc1) (w 0x1e22373c5df0b3a 0x22dc04347899296 0x252e1f48572916f 0xcfa4fbc5a30ac9)) (q (w 0x18f4189433f82ca 0x16a445249f98216 0x15cc3dc879093f7 0x27f64a9847a8f23) (w 0x24d437f49ff8ce6 0x24d611786f88dff 0xbe4500c61f08f5 0x277a501c7150eba))) (q (q (w 0xccc17e49df8786 0x281e2798892940b 0x28260fe82e505f1 0x11ea505c2e505e9) (w 0x232c4fc4a0d8c2e 0xcb41b582ed073e 0x2846279847a941f 0xf0c11b87910f09)) (q (w 0x226c40d81fd0a7a 0x1e162c1859d0b52 0x444187801f1341 0x266c1fe8555061a) (w 0x1d143c584990ae6 0x1dfc38f87670f1e 0x1d743b187c30f72 0x14f41e1847d0eb6))))))) (q (q (q (q (q (q (w 0xc3e1f484670b0a 0x1d762a18545117d 0x136c2d6806d081d 0x188c1a883028f1f) (w 0x26863c485528f23 0x284e30c861d0ce6 0xc1a50ac35d0601 0x173414f4a178c6a)) (q (w 0xdac4244a198b86 0x28444a986709437 0x128420184a6943b 0x24da50fc623094f) (w 0x24de190831f056e 0x28863bf871b05ed 0x2122511c0d505ed 0x2884372496d92da))) (q (q (w 0x2896253888e9443 0xb94513c97b1089 0x28ae510813e9453 0x2122513c329144d) (w 0x289c5154a2d92d6 0x1f0c38f8314944f 0x28c632188a0945f 0x27c6321864713e1)) (q (w 0x283c44784c712ad 0x21140cc81ab0ffe 0x13e42e6866c92af 0x256c40288931136) (w 0x255c26d81c10da6 0x1cdc2cb87b90f6e 0xdac466839f1142 0x6ac3ee887d0cce)))) (q (q (q (w 0xb144f688a7011a 0xe7e40d88450656 0x19844b5862d06cd 0x21f40e089d1119b) (w 0xe644f680a30fba 0x26c44f0855292af 0xd224f0c53d0b0e 0x17340fc828b04e2)) (q (w 0x226c314856484e3 0x1cdc3dc870704e2 0xb401789d10752 0x6ac3ee895700de) (w 0x229c0cb819b0146 0x211419582c513da 0x207c1cf88491036 0x4f44de83a884e3))) (q (q (w 0x136c44787ff0216 0xcac13884a9098e 0xb140d5804b108a 0x66418f881b103e) (w 0x153450142718336 0x1a64452439f827e 0x18a42ef85668a9b 0x354279839e8acf)) (q (w 0x278c23d439f8972 0x6640cd831e8e0f 0x11ec255888e92af 0x19c43308617143e) (w 0x1dfc3dd876313a2 0xbdc38b871b0f5e 0x1a7a38bc4f901b2 0x18ac501c6610b4e))))) (q (q (q (q (w 0xb9438b4a0f89b6 0x2224501862d106a 0x1b4c4028893141e 0x1f7443e84db0382) (w 0x229c0cc819d011a 0xe7a38bc39913da 0x20d444d888903fa 0xe7e31686290c56)) (q (w 0x2864507c3551091 0xe8c33a82bf06d6 0x1dfc39d87bf0752 0x4f42b386e51136) (w 0x223c279810b0d3e 0x133c26384071112 0x75c1cf8a030952 0x229c0d5804b1126))) (q (q (w 0x15343ff832b0732 0xa4195871713da 0x1c5c037802d005e 0x9c44ab88450656) (w 0x9c640d80a30fba 0x28aa1cfc3511169 0x1c5e25c840781aa 0xb2440f8355130d)) (q (w 0x1a943d986cb010e 0x27e41d4800706e2 0x5c38f873b03ba 0x1b9405f87c30efe) (w 0x30406880c30dba 0x42c2598a2b027a 0x20d417284a7111e 0x21ec0e28893073e)))) (q (q (q (w 0x6ac02587db10ce 0xcb40cb819d0312 0x21a43ee831f108a 0x1ffc0cc819b00ca) (w 0x28920c4c27100da 0x1ee436f81350216 0xb9406682f70e2a 0x6740d5804b106a)) (q (w 0x135445888050332 0x2114196818903ae 0x16b41cc819b063e 0x664138806d0ffe) (w 0x1ae635c83a28313 0xcb4176836b098e 0x18b418f88450cc2 0x232c1d146cb8b5a))) (q (q (w 0x1ae2458c9f90e2b 0xccc0ce836b094e 0x212436588351452 0x1ffc0cc819b0312) (w 0x6260d5827100da 0x624138c31f1089 0x28aa0c4c19b0332 0x4d2253c0d5095e)) (q (w 0x1b2e17b86b98f46 0xd0c424836b1161 0x334243880502fa 0x129c44486cb0182) (w 0xcb40cb819b0356 0x2fc48a44a78216 0xbfc4b546cb8c46 0x8c415f884904d2)))))) (q (q (q (q (q (w 0x27e418a83a906d6 0x1f0c3bf871f0e76 0x30409a86dd0dca 0x21f425388350d96) (w 0x6640d587dd10d2 0xcb431b8623032e 0x223c32388450216 0x1a6417041358c8a)) (q (w 0xbfc0f381d704d2 0xd241cf86cb069e 0xbb441a884912d6 0x21a443e813505ca) (w 0x66c0cc808d0fba 0x21143218399032e 0x16b432b87ff0c8e 0x624051804b00da))) (q (q (w 0x79e13c8348826b 0xb141b5881f1092 0xe7e19583a90746 0x9e4210830706cd) (w 0xdac424896b0692 0x1c7c3db898d136e 0x1cd439b87c30f72 0x224c00b84f9073e)) (q (w 0x70436980bf100a 0x21a443e806f0296 0x23405181ab0fba 0x229c0cb819b0332) (w 0xe7e40d832b0732 0x20d444d83511431 0x159415f88490cde 0xea41b5861905ca)))) (q (q (q (w 0x1efc18b831513a2 0x1f0c3bf871f0e76 0x75c09e86dd0dca 0xe640d5852f0966) (w 0x4f2210c7ff0216 0x119c06784fd0e0e 0x12244028889095e 0x1f7443e84d503a2)) (q (w 0x108444944a78356 0x18c3ff810b094e 0xac016802f0052 0x206c11b832b073e) (w 0x2284422888f026a 0x18dc32186470c8a 0x23402581890c46 0x20d209ac9ed114e))) (q (q (w 0xebc1804189860e 0x1a6c452439f906a 0x4d4210c857075f 0x129e3aa8416826b) (w 0x199c383c4f90ce1 0x22d61b5896c8eab 0x211449d80bf002d 0x22d63ee8869116a)) (q (w 0x20d248ac3c31135 0x191c3658845064a 0xe8c49dc7dd10d2 0x18ac3dc86610e6e) (w 0x110433a85150f6e 0x1a3c45384e50b86 0x190c33049578b52 0x25ae305862b0bfa))))) (q (q (q (q (w 0x144c23185150846 0x10dc4b5851088c7 0x10de231841b083a 0x21f42d4868f12ae) (w 0x1a7c313866088c7 0x226c31485608a23 0x1ee43db86750b9a 0xb641d2881f0e6e)) (q (w 0x118c45382bf04ca 0x22942d4868f12ae 0x66404680a30356 0x53c2978135032e) (w 0x118e27281c10296 0x80c2e686b111cd 0x20d444d858505ca 0x24ec2b088a1108a))) (q (q (w 0x188c32186470d96 0x286a358c7dd10d2 0x1ac41918845119a 0x98430382d9103e) (w 0x28c3ee887d04ca 0x21cc0cb819b0332 0x7040a58399026a 0x9860a7868f114e)) (q (w 0x21141b3836b1459 0xf8c32386cb0bbe 0x145431584890cc2 0x1a3c13084370882) (w 0x28c3ee886910fa 0x4d40cb8199011a 0x1840e0814b0732 0x22d2130c14f09ca)))) (q (q (q (w 0x664130869f0cf2 0x52c1cc81970336 0x27ec297846300c2 0x18b4365866084c3) (w 0xf0c19286b484cb 0xc7c444884501b2 0x256c330889b0c56 0x23cc23d44379452)) (q (w 0x119c28ac2f708c7 0x121c447888901b2 0x10dc31186451276 0x99441a8a2909f2) (w 0x229a132c8690fba 0x996132843793da 0x66c0cc826113f6 0x53c09a8873032e))) (q (q (w 0x19e60e088050296 0x26bc2b988cf0df1 0x223c42283e9046e 0x7f429e84a50646) (w 0x226c45083ef049e 0x21a443e859d0b26 0x160c40d88730fba 0xfa406c8784894b)) (q (w 0x1224422888f1112 0x228431186470c8a 0xcc44528593094a 0xc1a252c81b10e6) (w 0xf0c4ca46b18c5a 0x229c44480d90d97 0x226c347862b03fa 0x14bc4ad85110cc2)))))))) (q (q (q (q (q (q (q (w 0xb9406c830e8f0b 0x2114447889b1112 0x19142b284891142 0x1e1431186430c8e) (w 0xbc3588835094a 0x206c039800b005a 0x52c0e088050cf2 0x219c43d87dd029e)) (q (w 0x234051804b0fb6 0x21cc0cd8199033a 0x122a187c399026a 0x22241a184a582fa) (w 0x12641b584671092 0x1f0c38f87670626 0xfa4085813d0dba 0x19144508845111e))) (q (q (w 0x6ac31186430c8e 0xafc142829e8cf3 0x19d41d482f50b86 0x13940be850b114e) (w 0x1c6c3df873b0356 0x1b943bf848b050b 0xccc0d5810b027a 0x19e4014802d04e2)) (q (w 0xbc19981991452 0x28c3ee80710056 0x1ffc1cc852f03ae 0x65c09a8873061e) (w 0x128214fc04b0336 0x67414f888f097e 0xccc0cc8a290cf2 0x1f74038802b005e)))) (q (q (q (w 0xe6429781d70146 0x4d4439830f0ffe 0x18ac025819b032e 0xccc51487171112) (w 0x66c0cc81ab0096 0x20d20ebc30f0ffe 0xac01681d70d62 0x28c3ee830f00e2)) (q (w 0x130c25041d7826a 0xccc5148a2a853f 0xb43588835019a 0x20143ff80710056) (w 0x75c44981d10392 0x6ac02587dd10fa 0x66c0cc808d0146 0x52c03841d1826a))) (q (q (w 0x289a0ebc0a30056 0x6ac0258a29019a 0x20140e387ff0332 0xe7c0cd88570386) (w 0x215c0e38071005a 0x1f7409a81d70146 0x22241998406861f 0xe7e316862b106a)) (q (w 0x101e447863d1089 0x35440284a51111 0xbc1998a2b019a 0x1ffc1cf80a300e2) (w 0x184c3ee813503ae 0x12c0d5830f03a2 0x28c038802d0312 0x4d40eb87ff073e))))) (q (q (q (q (w 0xc3c0e886130fba 0x1222245c04b0356 0x14d4249888f097e 0x1dfc372877d027a) (w 0x61444984e5050a 0x3544028889038a 0x20d41998a2b019a 0xa41cf848b0602)) (q (w 0x1ffc038802d005e 0x65c05181ab0096 0x4d40eb81d10c26 0x2112014c30f0fba) (w 0xc8c0c2c8a10c76 0x98413282630b32 0x70436988051126 0x23443e8029029e))) (q (q (w 0x21cc0cb819b0332 0x18dc3ee813503ae 0x223a014c30f03a2 0x9c431b863d0942) (w 0xa403a814f0c6e 0x674051830f03a2 0x1f7409a819b0332 0x223c32284a08053)) (q (w 0xa7a03ac4a90962 0x12d4447814f8c8a 0x1d444981c90ffe 0x66409a88730052) (w 0x19243124029833a 0x19242f6857880eb 0x1dfc3df8674826b 0x1b420941978ec6)))) (q (q (q (w 0x1af20cec4db0b5a 0x100c2be41c58f5a 0x14e20e4c24704da 0x19fc18e41d18356) (w 0x1a0ebc2470af6 0x1252130c7b10d42 0x23ea131c46d0a32 0xb9c17d42658c46)) (q (w 0xb7c035826c84e3 0x9142f7857a850b 0x9e40f4429f8c46 0xa52187c2090482) (w 0xa02191c20904f2 0x145c250439f8b7e 0x17cc2bd4403820a 0x173444b4245848a))) (q (q (w 0x124e23384988917 0x1296338861708f1 0x242261c12102ad 0x23aa1c8c3910726) (w 0xe0c048439385ca 0x1b40ab4383870a 0x17b60198102870b 0xc7c18e811d12ed)) (q (w 0x114c227857e8be7 0x1a86233847a8cf3 0x128235ec5c30ac5 0x11cc2aa46e58236) (w 0x45c0a944738c36 0xee41f3471781c2 0x1c7e23088e887cf 0x26da270c4e10685)))))) (q (q (q (q (q (w 0x1e6c367476385ca 0xddc39780868d9f 0x14cc1fa849486ef 0x1cbe118826c87eb) (w 0x1fda3b3c1fd112d 0x127a3bec7df03fa 0x27f4338449f8242 0x1104221829a8f0b)) (q (w 0x1ede50082f68887 0x49e3298127063d 0x19c245ac5170939 0x1a438f48cd8f76) (w 0x23a613c83408e3f 0xb4e16e82d30121 0x154a35dc7c30d75 0x2a449c48fb8c3a))) (q (q (w 0x1cae3e1872a9273 0x402352c6a5000d 0x1a9a05dc0bb0066 0x1f0e17582e903f6) (w 0x1b62341c64d0d05 0x21a49dc007133e 0x42c24b46cf8d9e 0xfac2bc449788ce)) (q (w 0x2834338464f8c9e 0x25ae0bd89aa92af 0xfba1cfc2b5073d 0x114c2fe43ef8776) (w 0xfb61dd83ec8bfb 0x14aa1f8c3bb07e1 0x114c2fd452b88a2 0x17e622985f88bf7)))) (q (q (q (w 0xf922fac4530be9 0xee41f143e58772 0x1146228852c87c7 0x932128c04704a1) (w 0x114c2fb424d808e 0x93e023824e8a5b 0x4b2094c0450251 0x114095412d808a)) (q (w 0x119622684648257 0x1ba038c04300e1 0x10c039406f8086 0xf861dc83e080e7) (w 0x253a2fbc6351209 0xe2c34149058776 0xa7e2ca829e929f 0x23922cac62b1211))) (q (q (w 0xf408a48e58c66 0x16601d8058822b 0xf2a02dc03b00b5 0x112429043cb8766) (w 0x148e22485228a43 0x116a1e6c3b30799 0x112c2f4445b888e 0xf601e81128bd3)) (q (w 0x1692089c03f0479 0x167c4b7423d80da 0x2536055894c8b4b 0x9122cdc3bb0b35) (w 0x16ac14242458c92 0x19260e08716850b 0x125a38bc3bb12b1 0x18ac2ad4497895e))))) (q (q (q (q (w 0x17601d805c8ab7 0x76a496c9431259 0xedc3ae41db88a6 0x1d7631e88aa88a7) (w 0x1822455c64113e1 0x250c1e746099266 0xfd625883f4879f 0x1a499c68513d9)) (q (w 0x1aac00346ad8d5a 0x1aae3668086800f 0x21a364c6c9010d 0x1d4c20b40878da2) (w 0x1b363d28620882f 0x1882368c7a70c41 0x1eac31f46218f52 0x1d263d087488c7f))) (q (q (w 0x1d2a3a9c7a10f25 0x1dfc3b6474b8efe 0x1b363dc86cc8edb 0x1b423a3c7af0e8d) (w 0x1cfc38546d18f5e 0x1c0639f87008e17 0x1b0a364c7b10d91 0x1ecc35246c38f66)) (q (w 0x1cfe3d9874e8d4b 0x1a31fc7ad0c7d 0x1dcc35f40078f36 0x21e3b980868d7f) (w 0x1b1a20bc773082d 0x1ccc36d46c78e66 0x1c4639987108db7 0x1ab2398c7330e61)))) (q (q (q (w 0xee400b46ad8e66 0xeee1dd80168773 0x5a20fc41f002d 0x217400b473390d2) (w 0x1dce41280168e9f 0x5a3bfc84b002d 0x219400b47938fd2 0x1e8642f80168f37)) (q (w 0x109200bc863002d 0x3421240138026 0x5600a8424801b 0xfba212c7cb0849) (w 0x113c1f643ef889e 0xfc622783f087db 0xeea3d2c44f1209 0x1f3421243bb8092))) (q (q (w 0x166e227859a884b 0x1d3a399c7dd0e65 0x1f3c42d474f8fa2 0x1dce3e387728f4f) (w 0x1e4a3bfc7c90efd 0x1f643cd47938f8a 0x1e863e987a08f37 0x1c5a00bc7d7002d)) (q (w 0x18f424b4717889e 0x1ea61aa8984892f 0x1382304c5a70c11 0xf441e744e186aa) (w 0x54006822c879f 0xa6c14a85d70bbe 0x1d442e5820687a3 0x81e13086a70dea))))))) (q (q (q (q (q (q (w 0xc4220fc16d083d 0xb9418946f585ca 0x544260812c8f57 0xcfc04847ad82b2) (w 0x5ac05f433f86fa 0xb6c19f416b822e 0xd02168c34d05a2 0xe241a242db8716)) (q (w 0x107c1a1433f82ca 0xba417586a6868b 0x107e1c58348869b 0x1c823d7c6310c49) (w 0x1eac17b87b19172 0x117c05747b385ca 0x1f160b383428f73 0x54a2f8c5f10b81))) (q (q (w 0x1f1e1188315020a 0x1f261aa807f0529 0x15942b0843d07c1 0x224a3e6c58f0f97) (w 0x9723e7c6910d0a 0x214a0f6c23303da 0x28c2119c6930d1e 0x18b441947d18c82)) (q (w 0x1a3445347d38c4e 0x14d23ecc23310aa 0xb141d044038806 0x20960af89b68fd3) (w 0xc12425c6851149 0x1a24451485b81ce 0x1b8a42fc8a710bb 0x24cc42f48638e92)))) (q (q (q (w 0x21a6235847a90cb 0x24163208645111d 0x15ea4a1c7b105f1 0xd7418249598b2e) (w 0x125c298847a92db 0x25be29e85728a63 0x8bc4df88db0a61 0x119c25c87130e36)) (q (w 0x13c425345318216 0xf0c2aa44e789ce 0x15f415c85f889e3 0x163c2b049778af2) (w 0xc8415b824e930b 0x16842b04987863e 0x26ae3238844933f 0x12e406784f508f5))) (q (q (w 0xadc0f1824e93e3 0x57412d49fd8642 0x280646089f082bb 0x1d5a50cc1f90aa5) (w 0x154a50dc45b0d46 0x26aa512c53d0b0e 0x1e8c4e549ab8c82 0x41419047a3935a)) (q (w 0x187c4e349ad8462 0x1e2c38e88db05f2 0xb8a4e5c5550f1a 0x256a513c08d0112) (w 0x1592514c5a1098e 0x1892515c47d077a 0x28c63168a2d8c8e 0xe2519c689114d))))) (q (q (q (q (w 0x11cc35d4a35877a 0x1aea0f8c1f10a82 0x236251bc3b5076e 0x64c09c4a3981aa) (w 0xdb41d04a3b835a 0x39c00b4a3d8586 0x111c2248536947f 0x11260db83a2888f)) (q (w 0x290602881b9027d 0x5400680130f35 0x6b41d1479b90f2 0xe60408038835b) (w 0xed61da83b308f1 0x4260d781090279 0x6be40183611039 0x21e616581b90751))) (q (q (w 0x290e3ea88611231 0x29163ed88671231 0x105e2e984170f2d 0x15ea2e9c1ef0d49) (w 0x1a9a3cbc6510492 0x15ca2a0c7510a82 0x62c19e4a478c36 0x23be33388ee8317)) (q (w 0x62e1b7818b0745 0x116a524c46b08f9 0x13cc29c84790852 0x1d7c23c4a4b837a) (w 0x24343384a4d8f76 0x294625c8a10949f 0xc14110820f147d 0x1eea51fc62d0606)))) (q (q (q (w 0x12bc35047478e8e 0x24a6257892894a7 0x28a252ac6290c49 0x29343384a298c8a) (w 0x11e252bc46909da 0xf0c2c585510c36 0x11f44f1813a94b3 0x15e415c824c94b7)) (q (w 0x25b2126c6430afa 0x294c4f888050182 0x1eec3af84f308ce 0x25b62e68a188573) (w 0x1ab250cc8dd12a9 0x11cc25381f103fe 0x171430f861108d6 0x296452b84790b96))) (q (q (w 0x1ed41e1858b139e 0x19c43dd87870ebe 0xbd20f8c4b709e6 0x1ef433741ff91ba) (w 0x25b42e68473918a 0x1c6435989ae939f 0x19d24d7c8eb03ee 0xbc43524a59921a)) (q (w 0x4344ce42ef85de 0x24643a8851d0d4e 0x1d4428f86aa821b 0x147e32989dc85e3) (w 0x126c23786a705e1 0x1d4c39242f18932 0x1414078848694bb 0x27f64fe897a94bf)))))) (q (q (q (q (q (w 0x26fc48584030271 0x272e0fe89ca8807 0x63c03e86c313e5 0xbe2361c17302ee) (w 0x187430d8a6192ea 0x272e19a81fd1396 0x854531c34f0605 0x299e02786a894cb)) (q (w 0x189216ac2df05a9 0x845304a698c56 0x81417c4a61803e 0x23e632288f894d7) (w 0x28e2536c21d0ac9 0x29be19983a31242 0xbda538c1ab02b1 0x16b43304a7391e6))) (q (q (w 0x40e0e5810294eb 0xe8a53bc15702aa 0x1bd253cc3730362 0xc941b98a791196) (w 0x258e2cf896294f7 0x4e23cac76d0f29 0x1aec3894a7d836a 0x11ec4f1813894ff)) (q (w 0x3544e549e38366 0x24f649e84789397 0x2a0618a891b0275 0x15541fe82570ae5) (w 0x1dac49887490ea6 0x6f447e42578ed2 0x2a0e460847a91fb 0x237a542c1eb060d)))) (q (q (q (w 0x248417b4a8785ca 0x2a260db80d90752 0xb9406a85311445 0x161429e82568a63) (w 0x2a2e01b83e084af 0x1e8a512c1fd1449 0x186c2ab47a381aa 0x12240178154951b)) (q (w 0x1b0403d4a8f81ea 0x2a2c2af4a918d92 0x2e40944a8b930a 0x2a4e251849d034e) (w 0x285a48ec91d0f55 0x1a244234a1781ee 0x16dc35d4a959092 0x2a663c48674952f))) (q (q (w 0x18b418381eb0aa6 0x276631689d89537 0x249a4e4c6471391 0x249e090831f0d02) (w 0x29d254ec0b30079 0x2a0c3bc4a9f898e 0x19fc15d83949507 0x15fe2cc857e9543)) (q (w 0x2a8e015803304d5 0x2a9623380d51421 0x287623384f31439 0x1f0e17e87c305ed) (w 0x16b4553c4cf0cc1 0x25d64ba82fc9553 0x7f42ac899908e5 0xf0c4e54aab8662))))) (q (q (q (q (w 0x2ab62e287509397 0x19c4511861708c5 0x1eda231c0d5131a 0x1f043dd871d0ebe) (w 0x432231c0d508c6 0x171410281f50556 0x266c2b785730b96 0xfa44ef855504c6)) (q (w 0xf0c2c2853d0c72 0x2abe3238a68821b 0xd3247dc8fb05e9 0x2ac650282f501a2) (w 0x1ae619986b91409 0x1d82502c62d0c49 0x23543b44ab38ea6 0xb2c0df83a8956b))) (q (q (w 0x190c2c7895a956f 0xdc40df89189573 0x2aee1d083a914f2 0x7f41e1899903e1) (w 0x95417a4abd8b16 0x13a43a842558622 0x19c43378431157f 0x2b0633286708863)) (q (w 0x168c4ad4ac389d2 0x1d24462810c958b 0x19c2086c22f119e 0x2ad63328263156a) (w 0x1212563c645153d 0x2b0455d448581e2 0xe82564c7390f76 0x1cf438e872904aa)))) (q (q (q (w 0x124a12ac2e50656 0x2b2e31d810b07d2 0x69c24384df08a1 0x191447c84a31526) (w 0x27ca566c4bf0c56 0x14744f74acf85de 0x13cc29a49ef9496 0x18ac5534ad18972)) (q (w 0x4d62c98134954f 0x1d4c18a861d0ae5 0x18ec3b7876b0e52 0xc5452e85728edf) (w 0x1dbc24c861f0c36 0x18ec08584b507d2 0x13a427b873e94bb 0x246e48d89f895a7))) (q (q (w 0x2b3256ac8c50dc5 0x1984346859907de 0x18ac32284bf1552 0x2b5e4c68314959b) (w 0xb9406a88f71445 0x294247bc4af0216 0x235446084f312a2 0x13cc25c846292a3)) (q (w 0x191450f8a9e9447 0x118e2798462943f 0xc5256cc1bd0751 0x1744166472f8e5e) (w 0x19d433186651232 0x2b6e364870d0ce2 0x2b7633185c90cdd 0x13a427b84a7059a))))))))) (q (q (q (q (q (q (q (q (w 0x1abc364870d15b6 0x121a386c37106e6 0xe8a56dc62b097e 0x57c46a87350e1a) (w 0x12fc3304adf8e42 0x262e318898a95c3 0x270a0e1c1c30121 0x73c0e149c385b2)) (q (w 0x2b8e0fa86a68387 0x2b9617a861d0aa9 0x1aaa573c3710d55 0x14e429a809f032a) (w 0x24fc17e4ae9854e 0x121c24180c1077a 0x5640cc815495d7 0x2bb608e81568333))) (q (q (w 0x98613087410795 0x14641fa43cb885e 0x13bc27f8aac95df 0xba44c686a70cde) (w 0xbd406280d70c32 0x13bc56044ff85fa 0x194c26084a289df 0x14fc2a04aad8242)) (q (w 0x15061b487aa8a7f 0x2b0633185c50cdd 0x7f417580c305f1 0x18d41b0830895e3) (w 0x2836506866c8613 0x7a2325c64b0c49 0x1982579c2b3056e 0x2bd6321859904ca)))) (q (q (q (w 0x19ca57bc6270cf9 0x22e446a82f50c32 0x2bee2cc857c95f3 0x215c57ec3330745) (w 0x4dc3708739036a 0x1fc209bc1b5019a 0x21c257fc0d9019a 0x1d54443889913aa)) (q (w 0x1c6c45e88db0f76 0x20c41738aff05f6 0x9b403588031122 0x2a8434e869b0756) (w 0x18a4316862b0c4e 0x12419081a50122 0x15ec15d867904ca 0x91c312831d0b32))) (q (q (w 0x2f40b743398672 0x2f621185bf068e 0x1fd442881b30d71 0x1fdc36587fc8757) (w 0x21323aac7f10fd6 0x6d409b86b90972 0x20d457f83ab0eaa 0xa14136804b100a)) (q (w 0x2f42fc86990c0a 0xfb205ec10506ce 0xb403583bb024a 0xb5c187826904da) (w 0xce454a837b017a 0x75c1b4862b0c4e 0x12419081a50122 0xc742bd82bb0cf2))))) (q (q (q (q (w 0x91c316862904ca 0x9aa05ec6250b32 0x56209bc269014a 0x9b426d89390bda) (w 0x464090806707da 0x24409b81eb017a 0xc7402482bb034a 0x18b4132857b0642)) (q (w 0x91c33c86250c56 0x162c4e540bd8b32 0x1eec4ab43398976 0xeae38d88bd11b6) (w 0x20da25dc02f07cd 0x20222f6c331064e 0x18162f6880b064a 0x19e619883350fc9))) (q (q (w 0x19e440583330fbd 0x1ae627986708cf3 0x1d560a9802b02ad 0xc823f5c0f115b5) (w 0x1d3433848098492 0x4fa405c2ed136e 0x4aa027c0d1009e 0xa8c354412b833e)) (q (w 0x6fc1cd833b03c2 0x16b4035826e827f 0x786036826e833f 0x257c3ff439b8b5a) (w 0x90c3c980910246 0xc943f787e3047e 0x1e4e03280470666 0x12bc3fa868b0ffd)))) (q (q (q (w 0xcb43f947ef8956 0x255e32386451076 0x4944168525143d 0x8fc12187730122) (w 0x22a43f088210972 0x1984316882b104e 0x19402385ad12ae 0x9bc3c987ef0952)) (q (w 0xafc0cf85ad04d2 0x18ac3168828824b 0x1f8645488208a4b 0x19043ff832d1355) (w 0x1e4c09285250cc2 0xafc1378269033e 0x20ea092c5ad0952 0x12e42598839159a))) (q (q (w 0x1f8c41b869d107a 0x1f8e091831e8f27 0x23c42687a70706 0x1d3c25587a08f4f) (w 0xe0c093831f0246 0x23e04786470d3a 0x214442781a9029d 0x48c25c84af063e)) (q (w 0x1e9c047877f0fca 0x12a432386610c56 0x113c25d8408811f 0x244093c419089a) (w 0x1984315808f0486 0x16b4323823f158a 0x23e2548065008e 0x53e41183290fc9)))))) (q (q (q (q (q (w 0xca429284b91059 0x1a3434e87ff0c5a 0x12a4330862d029e 0x16b4023808f0f26) (w 0x1fd425587f2811f 0x12bc44544198fe2 0x12cc43f444d8972 0x106620c844d1102)) (q (w 0x21343f284af109d 0x23a226c4190d3a 0x224a047c44d0c8a 0x223c42b84b30d3a) (w 0x198432086450ffe 0x12a4092808f0c56 0x16b4134826f033e 0xcb4210408f857e))) (q (q (w 0x242092c6411356 0xccc3bf444d8fc6 0xccc3f0444f8ee6 0x12ec0a788368977) (w 0x12ee1b08300829f 0x2aa21c1c3830899 0xccc415444d8c56 0xccc42a474f909e)) (q (w 0x22123b9c6270fa6 0x22423bfc84d0d36 0xe0c00b47938d36 0xca4420823f0486) (w 0x11c34d88771062 0x1e860608a1c8707 0x2421d7c68d075d 0xe444bd80170246)))) (q (q (q (w 0xcb4420823f0486 0x11c4298877114a 0x199c1c48a948f4f 0x30405c8a1d12f6) (w 0x90c18387330122 0xcb441a8845047e 0x224c42b88a70666 0x1a3c43e8889111e)) (q (w 0x13541d787a70d12 0x11c0cf8661153e 0xafc137806504d2 0x494226808f0b5a) (w 0x1f4e4fa88348f4f 0x149434c8a1d1059 0x2142292c62d1166 0x1dfc4298a1d0d32))) (q (q (w 0x30433385250666 0x287c05f8a950e9e 0xc7c0d481a10712 0x90c22780910246) (w 0x49c3b9814f047e 0x11c2d6865d0706 0x18a4316844d00ca 0x49e199883080cb)) (q (w 0x67c09280650f4d 0x16b415f826f04d2 0x1a243ff4065811e 0x19603287fb00ca) (w 0x2a62047ca830a69 0x1a243fd412589e6 0x216a1c1c7ff033f 0xca441a438986ba))))) (q (q (q (q (w 0x14961968844889f 0x113c422465d8c82 0x1dce07387328e9f 0x122c40f47a7860a) (w 0x1a6c15c84f30cea 0xa0215cc62d0d1a 0x149442b42818566 0x1f8619688408a4b)) (q (w 0x14923f1c6571409 0x87415c47e58d3a 0x24142928893042a 0x190432e87d90fca) (w 0xe0c2d687e30cc2 0x149215cc0650c5a 0x18b43308641075e 0x1974267877e8cbb))) (q (q (w 0xae615c85ad0706 0xe643f086890a49 0xae61c182b90cbb 0x70e1d882bd0385) (w 0x1d3a15ec44f1355 0xe0c15c814f0d1a 0x20c43448834829f 0xec634488528573)) (q (w 0xccc227c3af10ae 0x19823bfc2b90d1b 0x7262d686470392 0x224a3bfc77f0705) (w 0x22723ecc8910d12 0x10f41f341c98392 0x26740988a52887b 0x1ddc3bc822f1182)))) (q (q (q (w 0x212c45141318a6a 0x1dde3478a328a6b 0x1d7c48589ef15a1 0x13cc33a87bb0f7e) (w 0x173416082c908ce 0x207c43d87db1112 0x1b243ab8a4a8fc3 0x1efc28e875f1216)) (q (w 0x18e433a81310f76 0x13cc2e682c10592 0x21d440e81c908ce 0x1f8434488850faa) (w 0x1f64227839d10ca 0x191c22682bf07e6 0x25c426a84a9042a 0x226a0e4c5ad0c5a))) (q (q (w 0x7241cec8970d12 0x1a2444741c9843a 0x2a7c0e486c9911a 0x53c323877f0c5a) (w 0x172032c0650706 0x2b1c364409b8136 0x13cc098414f8c5a 0x1e8418341318966)) (q (w 0x4c20e4c4ab0c5a 0x14745484131837a 0xaa404a80d3078e 0x27c423c8ad10a72) (w 0xe94146828b14a2 0x1cf4385875f1216 0x19d43e087bb0f7e 0x226c40f828d8b9a))))))) (q (q (q (q (q (q (w 0x21ec0f5821d042a 0x119c25981bd0fb6 0x25450d43a589e6 0x14e43798177085a) (w 0xd443bc8765100a 0x30454a89511422 0xc0c33386630cca 0x13cc1d281c9060e)) (q (w 0x12cc226888908ce 0x219c4498647037a 0x1a243ff852510f6 0x18b403283f30d32) (w 0x2564328399029e 0x8fc095839f083d 0x29944bd831d0172 0x2a5428b838b129e))) (q (q (w 0xc1c30686670262 0x4ae320862d0392 0x85444b828d1039 0x13cc09581eb043a) (w 0x106444281bd08ce 0x1a2c420844d1122 0x21d4452832d0c82 0x219404a87fb0faa)) (q (w 0x53c3168ac700ca 0x86c1804065889e 0x4ae1de8928812b 0x2342098c3510609) (w 0x3e404a414f8c5a 0x82c10d8732812b 0xc0c146c5f70393 0xe7e31683028603)))) (q (q (q (w 0x23a1d2c6671529 0x75a047c1b709ea 0x69455041d78c82 0x91c2bd831d0642) (w 0x1a2403288308833 0xe0a032c065106a 0x9ba032c0650d1a 0x1e5424c441f842e)) (q (w 0x18e430a86170ae6 0x49609289de885b 0x49e3448127089d 0x145e2aa80c11509) (w 0x19d2093c14f024d 0xc820a7c539120e 0xf8a023c045008e 0x1a3624484870876))) (q (q (w 0xef42728a990aa1 0x19ba2a8c489090e 0x235425243a5874a 0x6dc0a744a59182) (w 0x49c3fd414f89f2 0xbc13341278d12 0xe961a883a48eaf 0xc723bfc1270ffd)) (q (w 0x22fa3cac321034a 0x15823d0c3c1078a 0x10c23f0c26f0c0e 0x14f44a547e39582) (w 0x6fc29c47e58b0a 0x18ac57047ef88b2 0x209e2c2896e8fe7 0x1a6c0938a310fa5))))) (q (q (q (q (w 0x19143f947d38efe 0x1dfc3e985248fe7 0x179a3bfc1270d36 0x14922f3c2910b76) (w 0xc9c41f47d3824e 0xc72414c815105e 0x9aa415c243070e 0xfb2038c13700e2)) (q (w 0x16ec54541378092 0xfb62bc8977083a 0x28aa416c047122d 0xdec18e461b8c36) (w 0xd141408346906f 0x5b400880090846 0x14f42c2855282db 0x24bc04a87328503))) (q (q (w 0xe9a04ac62d10b6 0x9b437082bf0e72 0xda403581bd13ae 0xc74048810510ae) (w 0x21f43ca8321106e 0x61a41bc82b0fba 0x2ac0c1826f0176 0x10e423280a1015a)) (q (w 0x1ac1bf40a1881a 0xd6433e868f0142 0xef445384e50c4e 0x271c552847b100a) (w 0x11c42d682f313e2 0x14bc23384af01aa 0x20ac09787dd10fa 0xda40de8afc80d7)))) (q (q (q (w 0x1adc09c8105063e 0xfc403587650e7a 0x91c3ee84b9091a 0x19406a8647106e) (w 0x1ae0de85ad025e 0x1a3c050c463114d 0x1ac44784c70a22 0x4bc03285ad10ae)) (q (w 0x1ae32384b90a5e 0x1ac050c6930141 0x1ae25c812f00ca 0x12e409780650141) (w 0xd6600c87328177 0x4e408289e914dd 0x6f451c871b137e 0x1ac54a80bb10ae))) (q (q (w 0x35409780650c8e 0x13cc201406b8972 0x131c288868f114e 0xbdc447871b0c8a) (w 0x4bc03285ad0a62 0xb9425c852f01aa 0x215c0de806b108a 0x12e409780650142)) (q (w 0x2863118a5e80d7 0x21f400a80130e65 0x15842ef88a48177 0x168c32086230432) (w 0x2974118807086ff 0x188c074890e8807 0x118e320854c881b 0x131e25a8a210271)))))) (q (q (q (q (q (w 0x1ca298c58914b9 0x12240aa80a307a6 0x42c3ff80e502a6 0x223c4d58623020a) (w 0xbda33ec6410c8a 0x8142aa46938182 0x4b40ab43c5878a 0x19d241bc08900ce)) (q (w 0x8dc298483b91ba 0x20f632089ec8a63 0x161c09c8ad50aa5 0x6d4197853d0b9a) (w 0x226c40d810b0966 0x7ac109820b0ffe 0xc0c39980c101ee 0x26ac31185f7060a))) (q (q (w 0x191444786431142 0x229c2318893100a 0x2b5a41ec641107a 0x1b7436f815f11aa) (w 0x213610787329097 0x20f440f85f70606 0x202a2fbc6410c46 0x199c10a881b0656)) (q (w 0x26f409c483d86d6 0x42c259832d13a6 0xc1c06080f70ffe 0x21240db836b107a) (w 0x188c1ad834f10ae 0x223c32188a11356 0x20f627c86410c8a 0xa1e56c82870ce9)))) (q (q (q (w 0xbb403c83750625 0xa1c42b834b1092 0x235439c817700ee 0x1b7c370815f0dda) (w 0x1f6c43381390dba 0x1e60da84f910f6 0x1e4143c77f1149 0x1ffc0ee810b0966)) (q (w 0x30407580f70e66 0xa1e097828680f3 0xd2e29e8a990aad 0x190c450821d1136) (w 0x12241de81eb0c82 0x113a376c62309a6 0x1bb4427c81b0656 0xc1c14387ff09f2))) (q (q (w 0x20f440f80790c46 0x201423188930bee 0x19044d58645111e 0x87442742878c6e) (w 0xc1c14385cd1136 0x17dc41e881f00f2 0x223c40284631126 0x18dc32089ab0c8a)) (q (w 0x185c45642878c46 0xa043c18473045e 0x134c43987ff07d2 0xd2c1de8489099e) (w 0x190c45089ab0c46 0xd2e3208645111e 0x134c43985310ffd 0x187c5174473899e))))) (q (q (q (q (w 0x1dbc33a84990f6a 0x21cc1f484b10b12 0x11cc244867d07a6 0x84c40d8733046e) (w 0x22841a5889b043a 0xc1c0f584f90c86 0x17dc41e881f00f2 0x223c40284631126)) (q (w 0x18dc32089ab0c8a 0x293a376c2870c46 0x113c21681b7058a 0x19f41f484b10b12) (w 0x262c11b847310e6 0x84c2ce881b0e66 0x173444d88a5043a 0xc1c14386ed0b86))) (q (q (w 0x13e441e881f00f2 0x22844d586370c46 0x224c322888f0c86 0x17dc320880508c6) (w 0x202a03cc641086e 0x1bd2143c66706d6 0xb2c354442d8e2a 0xea406b80c503de)) (q (w 0x22e439a82f705ea 0x174a2fbc72102be 0x1bb617b82f501ae 0x584253843302e9) (w 0x19d433884ef0b66 0x1c6c45e86f10f76 0x1abc4f986eb0dda 0x167445244ef8d9e)))) (q (q (q (w 0x7ac367c5610b67 0x22e454382f51136 0xea452c87370b86 0xc5408784ef0596) (w 0xa1c21683710bee 0x18dc31181b714f6 0xb9443d87db10ce 0x19144478327046e)) (q (w 0x19044d586431142 0x20d440d844f09f2 0x2014231889300f2 0x1d4c523442d8c82) (w 0xc543b787250932 0x17de2ce889a89df 0x169c2b983e910e5 0x2a1c38988a5119e))) (q (q (w 0x160c19382370a7a 0x1bb645c82f48dd7 0x1bae37585b31135 0x2ec0728507090d) (w 0x9e413d8733068a 0x1f7431183570682 0x1a3403484d086af 0x16f413e85610122)) (q (w 0x1224243843b0176 0xd1411480e502d6 0x1f7443e86230e66 0x206c193847306ae) (w 0x2284322888f106a 0xd0432089ab0c86 0x10ec28080ba82d7 0x9f63118489090e)))))))) (q (q (q (q (q (q (q (w 0x9fc13e80c112c9 0x6dc082834102d6 0xb140fb84631126 0x2a541ab881f0dd6) (w 0x42c3ff823306d6 0x1bd41b482e5062a 0x11cc21688a7046e 0x1e441a881b064e)) (q (w 0x2284322888f100a 0x18dc32089ab0c86 0xd16193896482d7 0x56c13a86ef02e9) (w 0x27cc382834900ee 0x77435286a704fe 0x2a1c37f89b080ef 0x1dc11485611136))) (q (q (w 0x121c13e84e50cf6 0x5ac1a280c101ae 0x207c0fb82c50dd6 0xdc41b58a9506ae) (w 0x42c3ff8233036e 0xc541b48111021e 0x219c31b86230dea 0x118c449887b0fb6)) (q (w 0x11cc11b82e5100a 0x1e441a881b064e 0x190c4508645111e 0x190421688a71356) (w 0x226c2ed86ce80ef 0xbd4543881f03d6 0xb94311827d11d6 0x20d440d832708e6)))) (q (q (q (w 0x2284322888f00f2 0x10b445389ab0c86 0x1dc39088b90c82 0x1dc39088b90d26) (w 0x20d4172881b064e 0x1de4d5864100f2 0x258c45384f90ce9 0x168c2b085c3114a)) (q (w 0x22f43dd86410c46 0x42c2598a7c81af 0xfa42c2857282b7 0xe6c13488730462) (w 0x229429e85a905b2 0x80c40f815b0ffe 0x233c4df80d71136 0x18dc17b87130e36))) (q (q (w 0x191444786431142 0xb9440284631126 0x26ac3208079106a 0x35e0f580c100ee) (w 0x35c0b5c325089d 0x190403c88351356 0xe8c049870c81af 0x1a3c453892b131e)) (q (w 0x22f437887390f76 0xc940db82fd0e36 0x1f6c43383af10ae 0x2294129889310f6) (w 0x201423180c101ae 0x26ac3208079106a 0x1d3c0ad40d780ee 0xf3c055841082b7))))) (q (q (q (q (w 0x8ce2d6806d02b2 0x1dfc0668a2102b5 0x191444786470ffe 0x26ac320883505ca) (w 0x10444a68154819b 0x9fe036815904fb 0x764305808b0bf9 0x6642ae894d05aa)) (q (w 0xd160ac87e102aa 0x2552014c02903b1 0x5b445e88490f76 0x7ac10c82f506ce) (w 0x5b641a88a70fba 0x170c3e3874d0ce9 0x4b40b6856104d2 0x191c31b862305aa))) (q (q (w 0xb943ee887d0c8a 0x229c2d489ab106a 0x5b60a986410d1e 0x9a422c8adf0f8d) (w 0x170c303814f14b2 0x45c399820d0ac2 0x19c014815302da 0x21cc34684b1068a)) (q (w 0xc940db842304fe 0x139422788a70a26 0x121c1d7868f0876 0x16a406684d30912) (w 0x1dc12980d7114a 0x224c03c883505ca 0x18dc311880508c6 0x1f6c43389ab0c86)))) (q (q (q (w 0x1914447887d10f6 0x1de32087dd0f4a 0x174456482c11231 0x1eec3ae87ef0cea) (w 0x22f40af822f1216 0xc9417a87130e36 0xb94258844f156a 0x87410c8835103e)) (q (w 0x16bc2ea856103d6 0x21cc45380bb07d2 0xf4c272850b0a06 0x188c24484870876) (w 0x1f6c43389ab0c6e 0x223c32188a110f6 0x22942d180770c8a 0x190444986570c82))) (q (q (w 0x1e603b86231222 0x8ec237805314cd 0x26fc18a84990276 0x1c6c0c6815f045e) (w 0xbdc3d984c70e26 0x252443983e9096a 0xb9408581dd041a 0x20d43ff877f0e66)) (q (w 0x30407e80f101d2 0x18dc31188a500f2 0x21ec3ed88671356 0x191444786431142) (w 0x1e62d180770c82 0x26a066c36b0f65 0x4f429c837101a2 0x242c3d5875d0272)))))) (q (q (q (q (q (w 0x1c6c0af822f137e 0x12cc0de82f50e26 0x21ec3ff877f0216 0x1cba04dc2e504a6) (w 0x25cc304815f020a 0xc9417a806d0e26 0x18dc31182e50136 0x191444787dd1356)) (q (w 0x190443985ad099e 0x35e2e6834a8137 0x26c41a8215103e 0x7ac45283af10ae) (w 0x229c487889309ca 0x133c31184870a16 0x1e444d807710e6 0x188c18341178c82))) (q (q (w 0x6f4425813c82db 0x8c4025810b0966 0xe6c134826f0ffe 0x80c40f82d90b5a) (w 0xebc42b809b064a 0x223c4d58637114a 0x224c27288730c8a 0x20d4320850b114e)) (q (w 0x121c487811702da 0x1e444d80770c46 0x26e3208873099e 0x80c0f48279103d) (w 0x22e418a82f90462 0x1b7436f8a9502be 0x6f448e813906d6 0x224c25983af10ae)))) (q (q (q (w 0x21cc03280c10c6e 0x20d417280e90e66 0x42c03c889b01fa 0x1dc04d80f10ffe) (w 0x26ac3208645111e 0x108208bc6410a9a 0xda40bc884906d6 0xbe4389815f0f56)) (q (w 0x42c08b81eb03ca 0x1ffc032873305ca 0x3f407880e9106a 0x18dc439809b0182) (w 0x1dc322888f1356 0x173c17840658c82 0xa041e280530b8e 0x8bc4df88c50276))) (q (q (w 0x1c64085874f096a 0xbec3ff87130e36 0x1f6c43380c101e2 0x16141f4853d10f6) (w 0x195c346409b906a 0x188c1ba809b022f 0xfcc03b86470c6e 0x2284322888f00ca)) (q (w 0x226c4d582ed0c86 0x27e2178c64100f2 0x20d43a782f50f62 0x134c078868c85f7) (w 0xbc417d43458c46 0x7741058209103e 0x1ffc322888f0c8e 0x1e403283f3068a))))) (q (q (q (q (w 0x26ac176864100ee 0x3a408b420b83d6 0xfcc311820b0e66 0x190403b807900ca) (w 0x19643a784028417 0x191c311868d02da 0x1614322888f1356 0x1ffc32188a11136)) (q (w 0x1e403283f3068a 0x1c2178c64100ee 0x1d3c52e82310caa 0x212410582f101fa) (w 0x228444d85850c8e 0xfcc1a287ff0c86 0x223c03b807900ca 0x82e4d586410c8a))) (q (q (w 0x9e440f82030135 0x774118823b03d2 0x1d3c39982e514ba 0xbc407e80e9106a) (w 0x223c4d586470c6e 0x228444d85850c8a 0xfcc1a287ff0c86 0x190403b807900ca)) (q (w 0x57c2a0409b8416 0xbe40f2871302f2 0x20d43a7873305ca 0x18dc06080fd01d2) (w 0xd143ff810b0c8e 0x1dc03c806507e6 0x26ac3208645111e 0x45c04d81eb0416)))) (q (q (q (w 0x188c03c806507e6 0x2784162844e80cb 0x121c28588a70b9a 0x26ac311832f08e6) (w 0x191444786431142 0x3f432080651036 0x35c453407980ee 0x121c449836509ca)) (q (w 0x1ffc26980a1060a 0x226c11580fd00f2 0x7ac03280770c46 0x13ba04dc641103e) (w 0x212442b82ed0656 0x19f4182835106ba 0x8dc31b82130e66 0x22842c483e91356))) (q (q (w 0x12c4032881b0c86 0x188c24483d310e6 0x1dc050889301e2 0x1904322888f09a6) (w 0x414025897281af 0xb9419384ef135e 0x162425880d7106a 0x224c1e9887307d2)) (q (w 0x134c07880a10912 0x191444786370c46 0x19440d823700ee 0x207c32188a11356) (w 0x1ba06bc09b0c82 0xf4c204840f014e 0x14c423988730b42 0x26c06b87ff065e))))))) (q (q (q (q (w 0x223c32188a11356 0x206c3ee87a50c8a 0x13ba037c64100ca 0xfa42c484b10cfa) (w 0x122444983d310e6 0xb941938473081a 0x88c399883501d2 0x223c31b86230422)) (q (w 0x206c11b80770c8a 0x190c45089ab00ca 0x37a04dc06f0c82 0x77418a80b3003a) (w 0x20d411682e51412 0x226c40d87db10ce 0x83c1b087a681af 0xc9c06b825c81bf))) (q (q (w 0x1c7438080df106a 0x15543c1878d02be 0x134c0788489077a 0x11c431b8623025e) (w 0x26ac11b807702e2 0x161c29e806f03d6 0x19440d809b1136 0x35e32086431142)) (q (w 0x15542a980d10795 0x22e44988a0915e2 0xb940ee83150e42 0x1f6c4338835045a) (w 0x206c197889b03d6 0x42c197853101be 0x14f42c380d70ffe 0x188c037809b1136)))) (q (q (q (w 0x11c4322888f0c6e 0x19440d823700ee 0x190432188a11356 0x207c0fc807880df) (w 0x19440d80770612 0x244a03cc06f0c82 0x24c450485550182 0x7f418a87211172)) (q (w 0x11cc03c883505ca 0x18dc311810b065e 0x26ac11b8645111e 0x19440d85870a7a) (w 0x1e632086431142 0xb9419381fd132d 0xef40c485870a7a 0x1ffc26980f10912))) (q (q (w 0x22844d5862300f2 0x19440d80770c86 0xc1a03cc06f0c82 0x1bc03b862301fa) (w 0x188c2d089488137 0x54c051807281a3 0x12c4277810512e6 0x1ffc07880a11126)) (q (w 0x21cc1f485310b12 0xb94193847301a2 0x1e444d809b106a 0x19440d823700de) (w 0x22844d5863700ee 0x1904322888f0c86 0xcb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220947),(10,1053962173398220963),(11,131952268165252),(20,76775054551653624084299913),(28,59243748473242993550229637),(30,10256632915856673923090),(35,16510279815),(39,693273021061321341265286209541),(44,9740061028098951421956),(45,9740205143287027277828),(46,193140408490553001469529890820),(50,16577634436),(53,76774205897808252877840409),(56,70125076996477583451422852),(57,900812294115631236),(58,17114759399),(67,14942214005766452543494),(71,240188780625134525141582323732),(74,1144017671593205917),(93,1144042962843959428),(94,1108012514208456860),(102,292173496492886515117268844564),(104,1112515016337727652),(129,524940984259424619270969106564),(132,693275741697817797491660365832),(134,318060482688154866959504383626598271054407297109762054),(137,10846928735012546469922),(138,10256777031044749778962),(146,309517654655861357337551478857),(147,17114005561),(148,819742003801809042),(149,12544673227083547353108),(150,963870386419851410),(152,1098981125563588756),(154,140203907670214),(155,14362935495),(159,1924905699427054138844654218362020541764606029068599607300),(167,37782916796574630708518941),(173,46528132035175962616742201793532076052),(174,97020134199069293020495908),(175,3383607),(181,3825655861),(182,135801834078356),(194,139653413257335),(197,792376530320781444725915140127),(203,187475122028636),(204,972864940955304072),(206,936859236566376601),(207,17114005528),(209,1004422574141300882),(214,11806208975238510927897),(215,1080967826564808732),(225,39548711528881885540352572892803997830),(226,3252489),(228,1144013822497169554),(232,12987232960764019671120),(235,1148545463831945385),(237,9372026984762567000251),(240,8560194570494699405465),(243,855786745148760218),(246,732891937394538162075562434568),(248,20771662138204163540983990606809604102),(255,1715902247910916132),(259,11419197076555677939049360733958707010131013451780),(279,3383639),(281,39881383668151058228766531428077961348),(286,8449514108801221181593),(290,1148545463831879849),(294,8560329690579020873890),(295,1035923583082487970),(296,1035927981531652258),(298,130870573697653067947089961),(299,6957158679035360798895278043725865),(304,1703910595355922394415119149875204),(305,103367511445551387431854150),(306,9039949558238112309417),(312,1387141124380196884),(314,6085460710890110692861538700902412),(318,38551993375948693780090661624653971592),(319,4706053878899987033706871389364372),(320,13134568225872584187940),(322,1085478022457639057),(323,309516143055693821403717885993),(326,9371905359531323236517),(331,71333560175304735051776163),(335,1103514415360499881),(348,1474612),(350,1144050107118198809),(360,510089633756252594936701231238),(361,8892258482369632387206),(362,8892258482369363951750),(365,1148521271623344298),(375,14499438109751106387972),(384,9372044984864136929449),(391,1040434329870999715),(401,56826413396899792099238028),(412,3726625148993387438105),(415,6936818045461833441437),(422,14647012061241271173124),(428,139648849559557),(433,139100369035428),(443,193137991266184144307630505990),(446,7600927858112328761478),(447,135805055377577),(449,1245208),(450,7969898756287098986646),(452,1098984424098472083),(456,9408767324130752200838),(457,11363446581224343445545),(461,905320293467455641),(462,1867876),(463,12617949348),(466,14020376775865171681388),(469,11400650838089365364756),(471,193),(472,17114333248),(474,1531274456747122755),(476,887298196832829572),(477,109412279795844),(482,107598235323386771469148165),(486,11953940561512800755716),(488,328068427353351332450657435274670035501196),(496,954875284611965060),(497,1026932878649892996),(498,1026937276696404100),(499,1026937276964839556),(502,42207978943120860556392324712436924614),(503,126457260597382),(504,126458200121478),(506,58492968690803916469930165103328043077),(515,139652339515511),(523,269902968788186869195566759980),(524,74357498235986974998978729),(527,8560081978854747472005),(528,2080832),(530,128657491853447),(536,980563363679120083354257047618),(539,2080892),(542,1067478470241067140),(545,8154384221869138354346),(547,1585320401054588960),(548,11806353092076257083421),(550,135254226051241),(551,64),(552,1144037465621479582),(553,255045572327589054522597621764),(557,1513254010118275088),(561,2023649),(562,1080987069898653840),(569,628939132041464167275885420585),(578,8117540287062857719961),(581,1080989263283986477),(585,103367511405016791560798230),(587,12617996332616766644249),(591,8191327264457341984921),(594,15385147558010628513860),(595,15053020595190753755202),(605,815246651317002388),(609,7969961814378463568008),(616,7859218283048077516936),(624,8154447273364171366557),(627,123314344747336099095494722),(629,106389051204313617468227613),(632,107598235323386772274618404),(639,517280375533215471646319354610761683148806),(648,76775866424604686645133504),(650,227807566732857310913233305620),(651,881487059124377032683852169237),(655,972895730301067417),(656,1576312652513886238),(657,1576312102422495262),(658,1144019870682652697),(661,1008928926708973726),(662,1080995317913796782),(664,31133049917339089525612569),(666,1966204),(671,2048768509300306193827614299308036),(676,20771317337239390416024259803849596978),(677,37783433399989785114329138),(678,2080993),(680,4949442797768739561456041345196130),(685,1049464621554245780),(691,8892375604548789969060),(703,9076870067983295520934),(712,9003074084491282948260),(714,135255501217945),(717,1049456374277546118),(722,1085493415888887944),(729,17047560421),(730,1148553157460549782),(745,973040820109872077192202076164),(755,76171182149367635352461489),(756,201218077835310),(758,864791187838902313),(760,1148547663124029610),(761,609128766018704248313306284166),(762,1144046262788374758),(763,139654151872612),(764,1144046262788374702),(765,1144046262788341934),(766,1144045712696983726),(770,864791195288018997),(772,73753367300023939970957446),(781,6896623450106886094795237938077716),(784,15938536383717355175986),(799,1787994479853748278),(804,972864941223780499),(805,17114759383),(807,1071984270166909129),(814,100059920670745),(828,864783497632882741),(833,1148548761762906295),(838,73752887684684622135984260),(848,12544200349672563974164),(849,14352044320389790793794),(850,14499438098204019703812),(851,14647012050793696116740),(852,1582191371073917402547305542893572),(853,14610172612439680614406),(854,15089733908562725355524),(855,15089787958356128956422),(856,12148048020),(857,3481897),(858,309512818251448973290967023636),(859,3547417),(860,1711436586065600597),(861,15237560108916392214578),(862,1044961020786016365),(863,3318025),(865,25942680003083386629978382538154258800297690316804),(867,3350797),(868,1753174),(869,309515538777341534515153371156),(870,15385134061506068627506),(872,15532708014095745040434),(873,8301962670360853946502),(874,1031417234541576325),(877,3350807),(880,3449113),(882,9076798002144061104275),(883,1099010815598895268),(884,3219739),(886,1878031834496253988),(888,3514653),(889,3547421),(890,93696104730989123407880230),(894,3449129),(896,3547433),(897,3219755),(899,1711436586065600541),(900,3481901),(901,3547437),(902,4237311745022750506392440503135045280143114246),(904,3350833),(907,139103791939783),(910,3547445),(911,596747853952022052270171693201),(913,3449143),(916,3547447),(917,3383611),(919,51512290791499513224939297790329503766),(920,3350847),(921,139648849559684),(926,3547457),(927,14499618272979467206722),(931,3121481),(932,3481929),(933,3514697),(936,14610298737421724516418),(937,3481959),(938,972865490711134341),(939,7268809891495854506117),(943,3449173),(945,93695551328666912121331753),(947,1080989258451591205),(950,3514711),(953,9371761230047985442948),(955,1974396),(958,8412471985915394564120),(959,16174481465),(962,37783433282890696774795284),(963,3449189),(964,3121509),(967,905332389907341465),(968,1112491924445757597),(969,15033966688),(970,135252212498591),(971,1071984270166646947),(973,1135035763589218428),(976,17614319690372887953074616393892249606),(977,210471871640996663293414473753),(978,16577519750),(980,62266579616690819971547270),(981,93696104730989123407880214),(982,527417468764034219185229938824),(983,16510656725),(984,2548021),(987,841892317396766186440625659924),(988,68009493737162027396333704),(993,983017480915924713164960333830),(994,855787295844049043),(996,56523776100114064710279313),(997,73753035317183457212530820),(998,73752998423695309793427588),(999,2072672),(1000,2023526),(1001,864791194214277145),(1004,1835104),(1008,73753367372096926635032712),(1009,980563363679120080605477978178),(1010,108203214751036999385817126),(1012,11806208975238511042601),(1013,990910129816969369),(1015,106389051208817216156344337),(1017,15571017941),(1028,1108012514208407702),(1042,124825391183743613369991209),(1043,108203214751036998446268454),(1044,8412535051711058575417),(1045,1107988324952694953),(1046,9076761955201811939474),(1051,534854781218009700555769921681),(1053,169882935984220),(1062,9371761236095836242052),(1063,139649251483703),(1070,17114824828),(1071,2064508),(1073,2695449),(1074,124),(1076,12544200349672429223955),(1084,11806208971938969362449),(1109,9112984338826910834720),(1111,102762421323925919114084425),(1112,215421214167873402515579207705),(1114,1108004270018969695),(1115,11252865191024542220294),(1116,3416373),(1117,1098995419684708509),(1118,3449141),(1119,2150158270771006118228631549427716),(1120,3416405),(1121,1387139475247112212),(1122,3481957),(1123,2924853),(1124,11400574283493642354724),(1125,2629943),(1126,230905831440476),(1127,3383655),(1129,2089213),(1130,3416445),(1131,37782916652443498103365680),(1132,1387141124581662740),(1133,3514709),(1134,3121461),(1135,11363649243757330972713),(1136,8892375571561427706001),(1137,132506520494244),(1138,1085495068914524333),(1139,11363649243757330972717),(1140,855787295844180131),(1141,11363446580124630491177),(1142,106390084249006641569333277),(1143,1711436583582261277),(1144,9003002018649833939091),(1145,2793781),(1146,1866199586675567145046052237099044),(1147,26297272775342534433120264),(1148,122060220833990),(1149,881506399244266231986234236964),(1150,96717644530288697490612249),(1151,11806353092076257017885),(1152,106389051217824416216391709),(1153,1099008066819793060),(1156,1108019664322732185),(1157,3514721),(1158,1715907195914551328),(1162,1144039655382523973),(1164,2150158270771006118235229424582662),(1165,84930248840650491899035673),(1167,2548009),(1168,2629941),(1169,1108019664121430217),(1170,1098981675319369875),(1171,9408947481861890171033),(1172,12544177830023884120084),(1174,574473094970082794893887996036),(1175,1098981675319500963),(1176,3416421),(1177,253),(1178,2810153),(1179,74356538789105315142041734),(1180,927846538478362758),(1181,10293580449398241935364),(1182,13171389648178554486852),(1183,11400556267445663858724),(1184,2109620692288900960889202582781972),(1185,11474127044566887727124),(1186,574469467638996418572978274436),(1187,1107986124989816982),(1190,941357886042505367),(1193,3121493),(1194,208915598639163),(1196,1108016365720641702),(1197,135255501349080),(1198,8560329682331811217544),(1200,8892375573760652378248),(1202,19647110842791150504640532),(1203,1391648022743875616),(1204,8560320667435773747336),(1205,121506639339669),(1206,107599010100150317097525289),(1208,134155989614775),(1210,217903139613466042905118670868),(1212,1044931881915932808),(1214,62266210636771150550663302),(1215,846779545894019226),(1216,9408767324131020636294),(1217,1099004215307870356),(1218,1099008066954502308),(1219,9076834012795984167062),(1220,842259452048605331),(1222,208915598639155),(1224,37782326446710079545966612),(1225,37782326356633139330547744),(1226,37782510914150816641482772),(1227,257522057164172480577295237156),(1228,37178306330818128227246116),(1229,99135754527523827993837585),(1231,1099008066820055204),(1232,14056905430107817787428),(1233,1387141124581662756),(1234,74357461274957478559670425),(1235,193137688850243785514731831302),(1236,1098984424501321892),(1237,2023478),(1238,135252211458071),(1240,732891636823294734149783724068),(1241,208915598770275),(1242,114861087508179586827198500),(1243,93695551328666912121307177),(1244,1108003718115410073),(1245,11363460092572981370921),(1247,3514649),(1248,9372044997511473299556),(1249,596758433122922397692645900445),(1250,8523368657784315240601),(1251,102761941677051505598177305),(1252,118210252169369),(1254,139652338720851),(1255,37783433336941040000933929),(1256,17047560393),(1257,11806208975238510911513),(1259,693275741587177865995402526740),(1260,1108013065172328601),(1261,1108019662241996953),(1262,9076770979995400462489),(1263,107598382910852910686052425),(1264,267426182051991750787713015844),(1265,15287907014046245941536782288240689172),(1266,2433305),(1267,1108003718115410067),(1269,1108012514678333609),(1270,2081021),(1273,14462598659850004201478),(1275,1099004216314503332),(1276,93694961032856553415655449),(1277,17047560361),(1278,9076834012795984191638),(1279,309521886043754414385807376404),(1280,15385021453372368330777),(1281,628949711360505987020738863296),(1282,2015413),(1283,1144037459043786837),(1284,93091014604861155041419284),(1285,1387139475247112228),(1286,940937193163728710173769506836),(1287,1144018220812050490),(1288,102763306790159455309414420),(1289,37782916828106975730884644),(1290,869294244891959444),(1291,117110136406169),(1292,169882935853115),(1294,37783433305408695045890068),(1297,4612122914324245553177),(1298,13134568225872584024105),(1299,1080969475564830879),(1300,15369691337),(1302,1999031),(1304,1499317),(1306,6051198665896525602885),(1307,1860053724232704050),(1309,693275137234948523123475161108),(1310,11806208973589243617321),(1311,1080967276810051741),(1312,693273020766173429488393814033),(1313,594243258711967575447892639760),(1314,628905579811958223145068118032),(1316,12544182333623511449619),(1318,14056833363716612964420),(1322,2015461),(1323,4612235507615612444740),(1324,37782916774043986577195040),(1325,1785062519713513823463338049437704),(1326,257522661221276436268543426585),(1328,1785062519713071088108513899126789),(1329,1098981125563719844),(1330,1098981125563719849),(1332,2015445),(1333,93091014604860055328292869),(1334,9003056068991047344297),(1336,972861642084778017),(1337,1535758262816096276),(1338,1108019663248892073),(1339,4381525415372725074774249677324420),(1340,11806353092075854422047),(1343,11400637341584805478450),(1344,19607897928538539447156311339269521416),(1347,11363649243757465215017),(1348,240186059693359544502181036061),(1350,13134568224771864559652),(1351,9002984002598030459013),(1352,1582216129874555527191914881269764),(1353,74356907868122320521592981),(1354,1523770),(1355,124825944806770246830145586),(1357,448179029088805865161474457692),(1358,10256632915856673923093),(1360,1076465876877131934),(1361,1044928033423794309),(1363,135255501217993),(1365,309517654655852331994207133737),(1366,968391031162069145),(1367,1745079),(1368,8052879203663587305158078852440070),(1369,2941269),(1370,309520676712106431784491343942),(1371,11806353092075854307345),(1372,15504023768),(1373,3568263527607189239452275158109088103233093638),(1374,170157966931520221232220264438032161382406),(1375,980486293957030778804621639746),(1376,208915598762085),(1377,208915598680155),(1378,135255299915945),(1379,134154848641193),(1381,846782119958074001606855548953),(1383,1582191373794627758042918418432004),(1385,118781573940590636859768898),(1388,11806353092075854364697),(1389,120960709206164),(1390,208915598762029),(1393,982954919004746136508650536964),(1394,881506399096678750455733854244),(1395,980472087565864149586362368006),(1396,65803925439721997258920861099498930182),(1397,40545916536407213599615826267587649572),(1398,7969817686545936883848),(1399,58492968690803916396138685208862466117),(1401,105015105847459),(1402,1040450274467438761),(1403,139104060407996),(1404,126035128867282859900444708),(1405,1108012515215089830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2305115,get4 s2305115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2305115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d43ff83270a61 0x206c24480ff01ea 0x159443985a30cb2 0x22844d5862301a2) (w 0x1904322888f0c86 0x11ca037c06507be 0x206c41a8489064e 0x1bc10f82270066)) (q (w 0x22844d5862307be 0x1904322888f0c86 0x195c244406f80ca 0x19401b86230066) (w 0x188c07f830680ef 0x282203cc07700ca 0xf5445c84890182 0x14c418a88730e42))) (q (q (w 0x19431b86230216 0x8dc037889b05ca 0x1e441a832708e6 0x190c4508645111e) (w 0x209a04dc6411356 0x21cc3c183e9119e 0x12241de83d50aaa 0x11cc04d87ff01ea)) (q (w 0x8dc2c3832703fa 0x223c4d586370c46 0x228429e80650c8a 0x226c03c88350c86) (w 0x4b204dc64100de 0x18454780a18332 0x1914323862301ea 0x195413540d18012)))) (q (q (q (w 0x8c404d881b00ee 0x1bc44d858514ba 0x22844d58645111e 0x1aa206bc6410c86) (w 0x35c43940df88de 0x188c24483d5005e 0x26c40d80d10ffe 0xbda06bc64100ca)) (q (w 0x3a641a82e50e26 0x14c0ad886307fd 0x1dc44f9852108b2 0x654236846f0d4a) (w 0x8ec11c849b0932 0xfa42c284b514ba 0x42c43d87db10ce 0x21cc2d6840e822f))) (q (q (w 0x57c11787ab022e 0xd4015880501d2 0x42c06b80c101f6 0x191c31b80d10ffe) (w 0x223c32188a11356 0x643ee87a50c8a 0x226c03c883500ca 0x190404d881b00de)) (q (w 0xffc431813c8057 0x37a06bc4590376 0x1eac24d8499032a 0x1aa206fc15f045e) (w 0x1b7409d81090186 0x9ac02580d701be 0x42c118823b0472 0x224c1f4858514ba))))) (q (q (q (q (w 0x134c26688730ffe 0xac2548659099e 0x1f6c43389ab0c6e 0x223c32188a110f6) (w 0x226c03280190c8a 0x1e441a807700de 0x66320809b1036 0xaf43ff84d301a1)) (q (w 0x1e404d881b0032 0x209a00cc64100ca 0x8bc4678499061a 0x5ac4d5402b87d2) (w 0x1e0c28b847c80cb 0x14f41e1802b0eb6 0x188c2c185a31136 0x190c45089ab0c6e))) (q (q (w 0x6444484ad08ce 0x1be3208645111e 0x161401587830aa9 0x7ac10e889b0a7a) (w 0xac3e5889a80ef 0x304079847d0eb6 0x18dc3118077060e 0x119c32188a11356)) (q (w 0x6444484ad07e6 0x1bc3208645111e 0xf0c536889a8057 0x188c037802b077a) (w 0x19441a80191112 0x2b4170402b8c82 0xc0c14883ad055a 0x8f42b087e10736)))) (q (q (q (w 0x1b42d68623043a 0x3cc10d830680df 0x1bc03cc92d00ef 0x21cc2d6806d0822) (w 0x188c03288350056 0x6432087dd0f4a 0x19043ff89ab109e 0x170c2e689c08057)) (q (w 0x19633384fd13fe 0x1b5413782ad04a1 0x26e005806f80c2 0xaa068c0e30e65) (w 0x188c3e5402b8cae 0x12c135881a81af 0x209c1fe8231046e 0x1d6c3b088cf0e92))) (q (q (w 0x226c2c283c308fa 0xc1c06080f301ae 0x119c4d586370c46 0x12b432188a107d2) (w 0x223c00c888910e6 0x55206fc6410c8a 0x11f4082804b0182 0x1d2c46d849907fa)) (q (w 0x15543c1878b045e 0x119c29e85850786 0x54a074c4ad07d2 0x12641d481050356) (w 0x1be437e822f0e72 0x38c22782c504b6 0x1ccc40f82370b12 0x84c11382231036)))))) (q (q (q (q (q (w 0x7ac074889b043a 0x21cc1f484ad01be 0x190c45089ab0c6e 0x223c00c888908ce) (w 0x1ffc32b802b0c8a 0x12c53840df8c82 0x1be439a82590752 0x229c27e898c81f7)) (q (w 0x2a541a88353100a 0xc5437d836b11aa 0x12c0828259062e 0x3ec0af815902a6) (w 0x964025827c81f7 0x1ce454a86fd06a2 0x3ec0d583a91156 0x38c1cc82c5060a))) (q (q (w 0x1ccc40f8237089e 0x84c11382231036 0x26ac31b8623043a 0x1f743d286431142) (w 0x195c01580191112 0x7ac06f86410ffe 0x11243e788a681f7 0x57c46a873511de)) (q (w 0xbb41b589b70e42 0x173416289e08213 0xd4c1a788a7103e 0x229c4b6881e822f) (w 0x1c841b283611262 0xdac08489b7100a 0x161c08b884905da 0x1b449641098a7a)))) (q (q (q (w 0x424182415b8436 0x190c45089ab0c46 0x190401580191112 0x5ae34788a68213) (w 0x83c40f896d086d 0x97437d89310e66 0x14f40f5892d0096 0xcc44d8587046e)) (q (w 0x56c40d810901c6 0x7ac07d889b089e 0x1e9432188a11356 0x195c01580190fba) (w 0x3ee06f86410ffe 0x1be4176836b1049 0x8dc08b825d1092 0x13f414341098b0e))) (q (q (w 0xd8c1a788a71092 0x12c08481f9103e 0x426444889b125a 0x229c27e819708fd) (w 0x15841de85c30cee 0x222423386230aca 0x1904322888f0032 0x1b4084881a822f)) (q (w 0x201408b892d089e 0xc0c06080ef01e6 0x188c06f80fb060e 0x1e9432188a11356) (w 0x1ffc01580190fba 0x11f206fc6570c82 0x12b41e185731566 0x3ee29e846707d2))))) (q (q (q (q (w 0x42644d80e910e5 0x1d8206fc65501bd 0x13cc23c875b021a 0x4361e184ad08ce) (w 0x43408bc54d1125 0x1f6c43389ed114e 0x20d432188a110f6 0x223c00c888901be)) (q (w 0x35a086c6410c8a 0x26e32186470136 0x119c2318a0708f1 0x19144478889095a) (w 0x26ac505871b11b6 0x7ac06f88350056 0xfcc086889b0136 0x6432087ff0caa))) (q (q (w 0x20140b38a9481af 0x30406c8667017e 0x119c2798a110ce6 0x644448645111e) (w 0x157c2e181170c82 0x126408280d7077a 0x22f446d822f0f76 0x188c50587130e36)) (q (w 0xac23389ab0c6e 0x22841f480df106a 0x223c44484ad0c86 0x83439981eb0c8a) (w 0x19541f9809b043e 0x43444d80190ffe 0x26e32084370c82 0x8cc05580b902ad)))) (q (q (q (w 0x10d403684db08ca 0x20da06bc0090f1e 0x136c23280d70156 0x23d206bc78f086a) (w 0x229c1cd84f303d6 0x12ac06b868f0c12 0x119c3ee887d0a5e 0x1e3c1de8889111e)) (q (w 0x35e26d806d0822 0x2341bf82e112f1 0x2e4096892d0e66 0x14ec0ac8157006a) (w 0x224c34e869908be 0x1e3c036841101ae 0x195404d887309b6 0x1e9432286470c46))) (q (q (w 0xac3ff80190fba 0x190406f883505ca 0x9dc1a0409b9356 0x43632088a481af) (w 0xbd2096c2b3072d 0x37c41a82e50056 0x1bec45c89ab0c82 0x8dc015825b02b7)) (q (w 0x22844d5809b1036 0x4220bcc6410c86 0x18dc32c859d0b4e 0x191444786431142) (w 0x19043ff80191112 0x16dc2f44109821a 0x62646786bb0ae2 0x742ba848f14c1))))))) (q (q (q (q (q (q (w 0x15142a186a70bd2 0x1aac357879f0312 0xa9c088810f0132 0x1acc4db831504ba) (w 0x1c4c38c815f119e 0x219c31b817905ea 0x223c233887b0fb6 0x20d4172802b0c8a)) (q (w 0x8dc00c888901be 0x22844d5809b1036 0x229a04cc6410c86 0x10bc2af86730bba) (w 0x139c2538479077a 0x1a6444984ab04c6 0x18dc31186150ada 0x223c233887b10ce))) (q (q (w 0x226c084810d0c8a 0x236c11780990b0e 0x1c4c45e87bb0e36 0xb9400c888905ea) (w 0x26c40d80df106a 0x190432188a10056 0xb1c1bb410f9356 0x229c40f8667058a)) (q (w 0x21ec3ed85dd0bbe 0x1a644494179854e 0xef423c84e70313 0x15dc24781790abe) (w 0x219c311810f0d76 0x424086846710f6 0x233c04c85871136 0x4444db871b11b6)))) (q (q (q (w 0xbd4389815f062a 0x206c11b80191112 0xb9432188a10136 0xac31b80df106a) (w 0x26ac3208645111e 0x1aec331816a821f 0x434233810f0a86 0x6444482f50e26)) (q (w 0x20d417286431142 0x223c015863701be 0x43e4d586410c8a 0x43c2b58a970bd1) (w 0x223c23386370f3e 0x26dc15380990c8a 0x222417a871302be 0x37c41a82e50032))) (q (q (w 0x2284015809b1036 0x43e4d586410c86 0xbd41b988250e25 0x43c16182cb0d5e) (w 0xb94015887b0fb6 0x113c06f88351356 0x26c40d86431142 0x12ac449410f8c82)) (q (w 0x104400e8a6108ba 0x21cc233804b00b6 0x56e0ad825882d7 0xdcc35581c502d6) (w 0x223c43d87db06e2 0xac3ee87a50c8a 0x222406f883505ca 0x113c4d582370032))))) (q (q (q (q (w 0x2642c4887309b6 0x26c40d86431142 0x19043ff810d0212 0x1bb43904099821e) (w 0x37c41a82e50056 0xbd2084c6411356 0x43c227809712ce 0xb9408489b70132)) (q (w 0x26c40d80df106a 0x190432188a10056 0xac087815b1356 0x26ac04d881b046e) (w 0xae32086431142 0x7dc44d86e7103d 0x43401581eb03fa 0x37c41a809b1036))) (q (q (w 0x4aa015c6410c46 0x226c39085651182 0x188c11b81fd062a 0x42c32188a10c6e) (w 0xb940f58645111e 0x222406a89ab0652 0x26601586410032 0x8ec0ca809700b9)) (q (w 0xc5424b8acb0272 0x57c11786b713f2 0x271c00f875b0eca 0x12bc085846714b6) (w 0x7e06a832905ca 0x8c4135804b11ed 0x26ac1948645111e 0x206c01580191112)))) (q (q (q (w 0x1ac449409b8c82 0x2a04025840f09aa 0x226c1e188730136 0x206c00f83bd0aca) (w 0x21ec31b86230132 0x1f743d286431142 0x191444784af0216 0x26ac19482e503d6)) (q (w 0x190400c888901aa 0x2454439406b8056 0x7c2d685a30133 0x226a00fc87b1036) (w 0x14c40fe88730b42 0x18dc194806b003e 0x223c32188a11356 0x190400c88890c8a))) (q (q (w 0x13f44f1401f8056 0xdac48d813880d7 0x1f4c42481b305da 0xd7c1a9880510ae) (w 0x26e085812f06ca 0x1b3429e861b1135 0x27e439080df9182 0x2124176836b0cce)) (q (w 0x18dc03588050f22 0x42c23386431142 0x30404d88a70caa 0x188c0f5830302da) (w 0xac257801f106a 0x191c4d58645111e 0x42632080191112 0x212440f80651009)))))) (q (q (q (q (q (w 0x119c4d4835b06ba 0x30404d88a70caa 0x188c0f5830302da 0x2224257801f106a) (w 0x1914447802b0032 0x7e32086471356 0x7c42b87d30211 0xac09786470c82)) (q (w 0x1c842d480de803f 0xdac33389f9114a 0x20143c8884905da 0x30404d88a700d6) (w 0x18dc311816d0606 0x119c32188a10c8e 0x191444784af0216 0xcb432080191112))) (q (q (w 0x1882032c9ab0056 0xdac33389f90e52 0xd44453884905da 0x256196809506ca) (w 0x1a4436f8a011125 0x1ac0d988a70272 0x14f404a8805019e 0x18dc032821d1136)) (q (w 0x42c23386431142 0x2224322888f095e 0xac19686410032 0x298402e40659356) (w 0x4ec51d823b012e 0xc5424b8acb0272 0x1c6c0af822f137e 0xb9406a82f90e26)))) (q (q (q (w 0x18dc40d8065106a 0x119c32188a110f6 0x191444784af0216 0x7c32080191112) (w 0x1764d5802b065a 0xb9406a89430629 0x135432a840e80cb 0x275c1de804b1126)) (q (w 0x23044df89290276 0x1f743d287210e4e 0x6444484af0216 0xcb402e853110e6) (w 0x2284322888f0056 0x1ae32089ab0c86 0x2904026c04d159d 0x13204ac32d0276))) (q (q (w 0x239440f404d80a2 0x161c16288a51136 0x13412e82590b06 0xdcc04a86e30d66) (w 0x1ac18a831706e2 0x12bc43d87db10ce 0x17411b8065106a 0x7c19686431142)) (q (w 0xac322888f0216 0x18dc4d580191112 0x279412c406b8c82 0x13416581b9027a) (w 0xbbc1b8837313e6 0x1361968315062e 0x26fc09e81bd022d 0x4c454a40958e4e))))) (q (q (q (q (w 0x188c472881f1156 0x20140608065106a 0x13404a8133019e 0x219c3ed887b01a6) (w 0x12bc00f82370c6e 0xcb408580191112 0x190c4508645111e 0x190402e802b1356)) (q (w 0xf1c2d88a4480cb 0x15542a985710586 0x226c29e85871362 0x224c28e851900ca) (w 0x1acc39089310d32 0x1db424b87250ea6 0x13404a80510e4e 0x1f6c43d806b01a6))) (q (q (w 0xcb411b863710ce 0x6444484af003e 0x26ac322888f0216 0xac32086431142) (w 0x21cc45285a700ba 0xac196805d0a62 0x190c4508645111e 0x6622786411356)) (q (w 0x2ea00fc07f0f71 0x1cca006c87d001a 0x61c0c0808102ce 0x1241f7402b86aa) (w 0x14602483f0809b 0x166a02ec0490f49 0x18a44c240658092 0x2563168a6480d7)))) (q (q (q (w 0x279a04bc62d12e1 0x18b453a409b8ca6 0x33e321857e8177 0x179a069c58513bd) (w 0xcdc43c40df8c02 0x4363328a568213 0x28fa087c3271411 0x17844e1412b86c2)) (q (w 0x4ee26489a48267 0x24da014c0a30051 0x21d4521415b808e 0x5b643d8a4482d7) (w 0x9820bcc631060d 0xcd43d141818766 0x6e62558a1c832f 0x492066c3250199))) (q (q (w 0x194431241258b0a 0x7e61d987a083cb 0x3a2105c32b050d 0x111c57440e98c72) (w 0x8b631483ec8457 0x2f2119c46d15dd 0xc9c54340bd8ca2 0x4ee329813a8473)) (q (w 0x8b211dc6290f99 0x12ac28a422d8c86 0x8f627a80d908ce 0x9ec2eb85eb0b81) (w 0x17842eb879a84c3 0x4b6096834684c7 0x4a213dc7290f19 0x2a4c0d3868d0012)))))))) (q (q (q (q (q (q (q (w 0x7bc3534129893a 0x169c55341a783f6 0x7ee077813083df 0x13f423384ad0f09) (w 0xa1e27b867484fb 0x9dc14a42918b96 0x9c446e8672855b 0x9c62e682030cce)) (q (w 0x18b4159c0190c49 0x230446a8a0c857b 0x21e043879c858f 0x22ea170c3810681) (w 0x5a44bf42f18c6a 0x263417b42fb86aa 0x8e2184c8b911aa 0xc3619583a11242))) (q (q (w 0xc5e26584db026d 0xca644b858b10dd 0xe5a197c35511d1 0x9ec4db433585a2) (w 0x161c44e427b85ca 0xcd21a2c817112e 0x18ac1594335855e 0xd2e2f180148693)) (q (w 0xd5e14d85e107a1 0xd6e2f285db0029 0xd1c57981a10121 0x3c1aa82090f92) (w 0xa4c2e0436384f2 0x1ea41cb8af30576 0xdf44c083470342 0xd54041807f002a)))) (q (q (q (w 0x1fe13c800f05f6 0xd5a149c5d90695 0x3c17d82d306c6 0xd041a381a100fe) (w 0x20fa1a5c27906aa 0x1c7417a82e51426 0xa721b1c6750f82 0x142108c2110526)) (q (w 0xa4e209840b0b2e 0xd9e40b87671061 0x3c19182d712f9 0xd5403f88e886eb) (w 0xdde49d8a9c80ff 0xdfe1a5820f0539 0x1d8a131c35b04c5 0x1a921c0c9b1123e))) (q (q (w 0x26e21d6c3b50192 0x28b41cb43b38c8e 0x542e086270cfe 0xd1c0d082fb0a1a) (w 0xa6c1688341055e 0xd5413c800f00fe 0x21ba1cbc35515ee 0x18921dac7fb0672)) (q (w 0xecc09b857d0cb6 0x197c0ac43cb8c86 0x5ec321867f0af6 0x2941e58335068e) (w 0x24e415782e30112 0x1ff414d82d103c6 0xd2444388710672 0x3c17d82111132))))) (q (q (q (q (w 0x82440c820f1066 0xd5403f8279053a 0xac42fc417b872e 0xd540bd88e88797) (w 0x542f888a682f7 0xd241f2817b088a 0x9e400582fb0422 0x5ee1cb835500fe)) (q (w 0x2b417182af11d1 0x3c14d82d102f6 0x1fc13c829d0412 0x136c416417b86aa) (w 0xf2c20e83e70826 0x1fc1088011066a 0xd24007800b05f6 0x19fc13c83550682))) (q (q (w 0x22405280ad0682 0x15f415883eb05c6 0x190c0bd85970af6 0x3c14d82d103c6) (w 0x1fc13c829d0412 0xda41c040a586aa 0x229c16d83411086 0x215419880a5113e)) (q (w 0xe5c44c88331032 0x83c10482bf05a2 0x84414e829b03d6 0x3c17d827900fe) (w 0x11040c140a586aa 0x2941ad88a282f7 0x83c1a540a585f6 0x294131837e8307)))) (q (q (q (w 0x1fc13c82fb06aa 0x208c1958820814b 0x17c419a42638bda 0x3c17d801511d2) (w 0x9e403f83550536 0xd041b4830c8563 0x83c41888531082 0x3c1688183057e)) (q (w 0x9e403f83550536 0xecc19c87fa85c7 0x16042cb813710de 0xb6c452430d8f2e) (w 0x60c17182790673 0x76c2bd418386aa 0x110c28742e38b2e 0xdfe321895886b7))) (q (q (w 0x83c1ab82e11149 0xb44187807f052a 0xd5400782fb04f2 0x1944124831c872f) (w 0x4dc20080ae8797 0x160419081210282 0xe1c04881db0f2e 0x440c381010796)) (q (w 0x194419f82db0692 0xc3c03f83570536 0x9e412481e9041e 0xd54007800b05f6) (w 0xf2e034801e870f 0xf2e1e583b3026d 0x203c40683c31321 0xc3444243cf902a)))))) (q (q (q (q (q (w 0x7ac1e7830d912e 0xd24052865109ca 0x9240f4820f06ae 0xe1c22180150b76) (w 0x9e403f82110536 0xf3e187835505f6 0x9240f4820f1061 0x194418643d184f2)) (q (w 0x110c14d80150b76 0x83c187835707a2 0x8441a4824903d2 0x1fc1aa82fb04f2) (w 0x203c06a87de861b 0xf2c1e883cf061a 0xa6c2dd86510b02 0xd6c22180150f52))) (q (q (w 0xd240528669070e 0x9240f4820f06ae 0xbec13c807f061e 0x7a06ac355001e) (w 0x1e5c2c080d5080a 0xd6c00a85bb0f52 0x3c17d83870886 0x92405286690692)) (q (w 0x1fc1aa829b0ca2 0xb6c171401f84f2 0x1fc1ab829b0ca2 0x9240f4820f061e) (w 0x3561aa82fb04f2 0xed43fb819710d5 0x7a40f583d11036 0xd5413c82db0492)))) (q (q (q (w 0x16020cbc885061e 0xd5c32882db03b6 0x9240f4820f061e 0x1fc1aa829b05f6) (w 0xecc0cb41db84f2 0x3540ed81370492 0x8441ab801f0356 0xc3c1a482fb00fe)) (q (w 0x9240f4820f06aa 0x60c44d401f84f2 0x84416d830f1036 0x7a414782fb00fe) (w 0xd5413c801f0492 0xd2c1878816803f 0xbcc1a540d585e6 0xd540c1829c832f))) (q (q (w 0x26d20c1c07f04f2 0x1c6445e88c50f76 0xbf423b883883b7 0xd8c55581db0472) (w 0xa3e345889083d3 0x19d427982e3914a 0x210411c88bd0f76 0x65c0c185c3110a)) (q (w 0xd24052801f01aa 0x9e403f8211112e 0x3560cb835505f6 0x226c0cbc62d00e9) (w 0x9e403f8211105e 0xc3606a835505f6 0x23f425c82c70e6d 0x8440958366858f))))) (q (q (q (q (w 0xd1c0b283750bae 0xbec13c807f002a 0x4ac418435786aa 0xce40f4435b8662) (w 0x4ac41880d5068a 0x84444b85c30692 0x205c1ad8357014a 0x9e41a3816506ea)) (q (w 0x542eb835500fe 0xc9c13d412b85f6 0x83c29e88310aa6 0xd1444e884103d6) (w 0xb441cb837b052a 0x84444b8853102e 0x5941ba88e906d2 0xd5403f8279068e))) (q (q (w 0xbec00a85d70b86 0x2112095c12b001e 0x205a13dc15f0ec6 0x4ac14d82d306ea) (w 0x3c1a3816500fe 0xac21abc27906aa 0xd541a38165003e 0x20c200fc12b04f2)) (q (w 0x227442088970702 0x17ec16d82630563 0xb4c1578357003e 0x7ac10782bf05a2) (w 0x4ac14e829b0b82 0x23a41a3836902ca 0x9e403f8211002a 0x7e1aa800f05f6)))) (q (q (q (w 0xcd414784f3058d 0x214c51387fb0182 0x11042f08187110a 0xda412983550b86) (w 0xb4a095c939057e 0x404158817f02ca 0xa740f5820f04c6 0x1fc10880110256)) (q (w 0xd5400582fb04f2 0xda400f80a50692 0x4ae0078939057e 0x83c131834b0561) (w 0x9e403f821103d6 0xafc1b4835505f6 0xd6c1b389e082ff 0x214c44e884101de))) (q (q (w 0x11042f08187112e 0x4ac0bf829d0b86 0x1fc10882bf1272 0xd5400782fb04f2) (w 0x20c2095c253003e 0x225c429826303d2 0x17840f5820f068a 0x84414d82950b86)) (q (w 0xd5417d827900fe 0x94c00f80a50692 0x29409588e8814b 0x178440b40a586aa) (w 0x4ae13c83230536 0x206a0bfc9211185 0x4ac40b82dd1302 0xd5403f801f014a))))))) (q (q (q (q (q (q (w 0x5ea0f4c00f065e 0x8241ba829d02ca 0xcbc095893903d2 0x3c13c807f014a) (w 0x70a052c01f06aa 0x3c168829503c6 0x4ae13c835500fe 0x156444183c310d9)) (q (w 0x1c640af88c50ec6 0x20d4193810f0e26 0xbe413d8712821f 0x20bc414889505ca) (w 0x211440d8345021e 0x61c060810100d2 0xda41be81cf015e 0x7ac10785f50256))) (q (q (w 0x110c2e185e10872 0xb84191829b052a 0x84400880a505a2 0x2c17d827900fe) (w 0x10741a48355001e 0x83c1cf40a5803e 0x9e419c80a4815f 0x178414d410186aa)) (q (w 0x288c448410f85a6 0x4ae44288310ff6 0x29419f810f0201 0x3c13c807f003e) (w 0x296186807f86aa 0x17844188355015d 0x35400f80a50306 0x65c40d401f80fe)))) (q (q (q (w 0xc3c06a801f100e 0x18b4497401f80fe 0x2be2cb864e814b 0x242080c4f314b1) (w 0xbd2087c7951056 0x240a0bdc2e5064a 0x1a2443e4183841a 0x289446389a2832f)) (q (w 0xc9c1c941c383fa 0xb140fb828a839f 0x65e0cb887683d3 0x1cfc16082c913e5) (w 0x9ee19387628423 0xbf214ac1bf0d5d 0x156c0bc429b83ee 0xc120bcc0f70b2a))) (q (q (w 0x1aa214ec62f01de 0xfa424a42af83be 0xa761b2829c8563 0x2422163c3bf08f1) (w 0x2332168c5990c86 0x2502169c8bd09ca 0x2b6c24180c1077a 0x12fc315860f0c26)) (q (w 0xb862cc897085b7 0x29e05380ad04d9 0x2b62418035090d 0x1892103c1f5040d) (w 0x232417a42f98c6e 0x2460cb809085f7 0x1b4a186c1970f51 0x65c0ad430f832e))))) (q (q (q (q (w 0xc8e0cb85f282b7 0xe42193c1971301 0x65c49c432f832e 0x560cb8014866b) (w 0xb52009c1970025 0x65c06a42d5832e 0x1fe0cb807e81ab 0x43a00fc197003d)) (q (w 0x1834383410f832e 0xbcc09588a2832f 0x4a42514339825e 0x210431d889c8253) (w 0x210431e888c867f 0xd2e31c888c868b 0xb4c16d4357913a 0x183430981fd05ea))) (q (q (w 0xb6e31c888e85a7 0x22821adc69d0f25 0x64409e436385b6 0x21cc2d6881a8323) (w 0x2294511818886eb 0x18ac31388a71112 0x1a2c19c418985f2 0x18ac31381890d12)) (q (w 0x124251418985f2 0x1a244424045808a 0x1dfc09388a48673 0xbd20c4c12f0312) (w 0x541dc41db83b6 0xf7c1ec84250026 0x24429484a08027 0x1604032857a802b)))) (q (q (q (w 0xdee0c487fe80cb 0x484514804d0945 0x189c17c437d8996 0xf0c2c589968703) (w 0x221c44c887103fa 0x1aa1c3c60f0c26 0x7f41ce83918bbe 0x23ac17a881f03d6)) (q (w 0xcc433887c10e3a 0x206c44988a709e6 0xdec2ca888910ae 0x183430986370b26) (w 0x29da1c9c3810d3e 0x244008800b00d2 0x128415b81a9049e 0x1340f783b3063e))) (q (q (w 0x132c09084a30092 0x1a7c1c987ff06c6 0x62417986370702 0xe5e0ff86708727) (w 0x2421c9c54d0725 0x12409b8795050a 0xb8457a8511053e 0x15f2142c2470b32)) (q (w 0x91c3ff8285062e 0xa7e31b83630b32 0xe7e2cc85ad0099 0x67401b843d0c15) (w 0x108c230839b0bfa 0x134228809105aa 0x128412182470352 0x1fcc28883b3063e)))))) (q (q (q (q (q (w 0x2b142518049073e 0xa7c1bd84cb0242 0x67214fc1890c6e 0x29c019841d07ce) (w 0x2444ae81590bf2 0xc743ca806d0576 0x734024813700ca 0x91c05e8af50b2a)) (q (w 0x2b1434c83630b32 0xeca032c63709b2 0xc3c1c240a7848e 0xecc28f8243009a) (w 0x19409080a7008e 0x18dc14f837b09b2 0xcd4019826680cb 0x29e030875502aa))) (q (q (w 0x2222032c0650725 0x201427284f30fd6 0x73630681970ce2 0x226c0f58391103d) (w 0x1c7411c817b11d6 0x1a3c45381cd0f82 0x1ffc2038613114a 0x224c40d86050312)) (q (w 0x164c452429f908a 0x215c2a6829e8577 0x12dc23c429f830a 0x1042187c6110786) (w 0xfac03680af0c06 0xc3a057c5990996 0x21cc27981cd12a6 0x224c44d8889114e)))) (q (q (q (w 0x1fcc5628511015e 0x132c31b86610c4e 0x16640c487ff080e 0x1942a68185053e) (w 0x6160c487fa80cb 0x21ba0e6c3871031 0x218444b8885157a 0x73440b87d510ea)) (q (w 0x72c0ac41cd9122 0xc3e0348090853f 0xe5a09fc1b1027d 0x2244442836709e6) (w 0xbcc30686131146 0x1a6034829e86c7 0xc7c125811d0121 0xa7e023832f063a))) (q (q (w 0x36406080691001 0x204c40c880f0372 0x136c1b183311022 0x234c0c2829f0c1a) (w 0x17c0ac429f8c6e 0x734198881680bf 0xbe4314862b053e 0x194344806511a6)) (q (w 0xa7e31b8a54839b 0x73603281cd0761 0xbd401180c90ba5 0x1f8a17cc61305ee) (w 0x1fdc3be82f511ba 0x1f9c33c87f50ffa 0x62430686130fda 0xdee265892686c7))))) (q (q (q (q (w 0x18dc14f838106c6 0x15a40e6848d0c7e 0xd5a0e6c30b00ca 0x13cc466429f8d12) (w 0x67e0c4819e86af 0xd8e14f863706fa 0xb4c45e83570fe1 0x1fdc3be858705ea)) (q (w 0x19e43fa87f90ffa 0x62430686130fbe 0xd5e265851e8313 0xe041b1837b0311) (w 0x1940e6829f0c6e 0x75a0c4c0650d16 0x8fc4b441cd8b32 0x11c197832283af))) (q (q (w 0x7360e6829e8647 0x73431b837b033d 0x15f20c4c0650312 0x72c38f41cd8492) (w 0x1a241a2424985ba 0xb760d38ae6853f 0x192a03ac62700e9 0x1fac442432f8c52)) (q (w 0x19c440184e509e6 0x22f43dd8345832e 0x184c29a836705ea 0xfac09a82f30c1a) (w 0x67c302828f065e 0x62414f83eb026a 0x1a2419f413580ca 0xcfe30686b8865f)))) (q (q (q (w 0x1940c48135065d 0x2b6c2818012826b 0x6dc48681968027 0xd163068344832f) (w 0xbe400b83df1109 0x3541aa89f30f8a 0x2a541b48371037e 0x235c1d083a91006)) (q (w 0x218443a87d5032e 0x15842e1856514f2 0x163c31482f503d6 0x35630988eb103a) (w 0x31444280131005 0x1aac4f981a705f2 0x176406a82cb0586 0x7ac40e85610aca))) (q (q (w 0xbdc17a88eb0182 0x1f0439e871d14f2 0x21d44308841068a 0x1a2444888a30faa) (w 0x184c314858f0d16 0xb4c0f888848027 0x21d4430886f0652 0x1a241ce88a30faa)) (q (w 0xa7c03a80130c1a 0xa3a009c605033e 0x4e00980758d12 0x6240098689102d) (w 0xcbc227813500ca 0x242009c18900ca 0x19c04840d58396 0x4d60a98159023e))))))))) (q (q (q (q (q (q (q (q (w 0x9bc03381450029 0x4d40d583a9057e 0xbdc17a80c103d6 0x114309873d0e3a) (w 0xcfc44240158c6e 0x228c00a87c100ea 0x1fcc4208325048a 0x1a2434281850996)) (q (w 0x624032829f0b32 0x194197844f0026 0x3b401c40138312 0x4e1d78012802b) (w 0xe60e981c70121 0xf84041843b030d 0x1964d0866e808b 0xc32041c2470635))) (q (q (w 0x36404741458492 0xff44cd8058811f 0x616009883480b3 0x18d4183821b0d19) (w 0x83c1108732830f 0x65e0e5815a8313 0x273c2e6861d03b5 0x51c0cb419f8662)) (q (w 0x71e2c7822c828f 0x1120e9c62703c9 0x265411480c1028e 0x157c0f583bd006e) (w 0x7342bc85ff00d6 0x226c314858f038e 0xcc40e988a7157a 0x215c40d88731112)))) (q (q (q (w 0x1f6c433887b1126 0xc5c26d8651106a 0x268c54a404589a6 0x8a43b283550e3a) (w 0x7ac1de803708f2 0x7342ff806b0abe 0x18a42c781c70af2 0x229c2798abd1136)) (q (w 0x2224198846713da 0x224c40d888f10e6 0x19443ed886710f6 0x12a40228857106a) (w 0x116269831709b6 0x51e0fe83c312e9 0x1eec3478671114d 0x186444d875f038e))) (q (q (w 0x13d411e814708f6 0x2014198846701b2 0x206c44788731112 0xc5c26d84a91126) (w 0x20d4022885709a6 0xc5c57d40458996 0x1140a3c2470ca2 0x7363288a04808b)) (q (w 0x226c453866703e1 0x21ec40d88731112 0x1ca0f2c7db10ce 0x2240cd8151005a) (w 0x1160e68044805b 0x27ca039c6511011 0x364350419b875a 0x18bc31241cd89ea))))) (q (q (q (q (w 0xb601683068443 0x1eda021c043061d 0x96a114c8b91182 0x8bc37e8493135a) (w 0x96a116c7350e72 0x4141188493126a 0x1fa41b4831f063a 0xcc416281f7045a)) (q (w 0x89451a84a4845b 0x124c39987690102 0x41408c81430292 0x1fe254807f130e) (w 0x36411e86190371 0x8b403f881e8103 0x114a03fc81b0952 0x36c064875f058e))) (q (q (w 0x25540dc854b0f76 0x1fc54a866705ce 0x226c55a8081100a 0xfa42c48abd09e6) (w 0x223c439888908ce 0x191c26d84d30662 0x206c45388a10996 0x27b43ed886710f6)) (q (w 0x95a03fc0450952 0x1fc41a41b98786 0x8b653f89a280ff 0x1fe42b807f1125) (w 0xf0c122c93d0aa9 0x28c403f42498a7a 0x95e0f5826a80ff 0x54206ac1c101a9)))) (q (q (q (w 0x542135c0670396 0xb5c0484151832e 0x99e1048267059e 0x2fa0a8c64702a1) (w 0x90c04880bf82c6 0x54403087330642 0x191c4a387dd04d6 0x1ba44aa816082a3)) (q (w 0xf434786d9114e 0x124c0b980b7114a 0x1d7c11786f30f76 0x146428e875b0eca) (w 0x36427a808f08f6 0x229201ec467036e 0x1ccc10f826f05aa 0x47408c87dd03ae))) (q (q (w 0x15541188256811f 0x14f42c283c30fca 0x1d4c4fd808f1136 0x124c3b4876b1262) (w 0x12a40a881050292 0x21cc1f484d31112 0x251c399408f89b6 0x50c07680e10293)) (q (w 0x4bc01e8805011e 0x134c44484a90616 0x191c26d887307d2 0x13d4402403d90ae) (w 0x226c2c28249011e 0x12a435881eb043a 0x222423384db10e6 0x23e01e883509a6)))))) (q (q (q (q (q (w 0x38c07981430291 0x191c01e8835011e 0x224c45084cb111e 0x14da01ec04500fe) (w 0x10bc0c04045813e 0x54c051815a80ff 0x23e329812102aa 0x28e31783530605)) (q (w 0x52629e858712d9 0x48425180730775 0x2c08141518ca2 0x93c04881570022) (w 0x128415b81a90086 0x12402683b3063e 0x191c090808f0a3e 0x40e32382208093))) (q (q (w 0x58630c861505f5 0xf820b1c2e70459 0x1694099856700c2 0x552099c2190b3e) (w 0x55a0b9c11901c2 0x65e3118181832e 0x20c4a380a70775 0x194409089dd0136)) (q (w 0x3d41dd4083848e 0xdc1f3409b89a2 0x1144137819d0836 0x128404480a90156) (w 0x55c1cf804d02b6 0x191c56281210a3e 0x9fc01a892c8113 0xa1201ac5ad0f1e)))) (q (q (q (w 0x20e32380470106 0xdda053c5a912c1 0x125423e81930166 0x1d1411788c10926) (w 0xff40fa82050e86 0x119c25683c301d2 0x2a61f48585025e 0xb7c08e815b15d9)) (q (w 0x4640aa419385aa 0x7640ab41d781c6 0xf5c112801483b3 0x191c0908180802b) (w 0x226c2d9895a8303 0xfa424981b90433 0x11544e884108373 0x8860ac81ab0a72))) (q (q (w 0x11e41de89d1081d 0x119c11087791182 0x256c44d4221911e 0x21ca112c5830b0e) (w 0x55408281b90442 0x207a110c88f0956 0x2364424801f0536 0x11ec39987650e3a)) (q (w 0xcc411080c101da 0x88644784ab08ce 0x14411084f3086d 0x228444981730302) (w 0x148a0c0c6471036 0xb9c11e851508d2 0x65435789a70eea 0xe8c48082cb0586))))) (q (q (q (q (w 0x8a439b87790752 0x13d406c81b70662 0x12ac024888e832b 0xc2c0c08805032a) (w 0x224c43d87db007a 0x222441a881b10ae 0x21242ce81e48303 0xa740fd869f1406)) (q (w 0x224c0c0862d012e 0x9120f2c647007a 0xa4c44d83bd0a7a 0x119c0dc88730b42) (w 0x7ac082894d111e 0x1ac40aa8159011e 0xf404b88a1044a 0x224c40284f50c8e))) (q (q (w 0x8a60818a028443 0x18b4323851f009a 0x3ec2fb869e845b 0xc84081c2310206) (w 0x228411281b9020a 0x304116888f012e 0x191c0c081e50442 0x796444881b007a)) (q (w 0x25c0f289d110e5 0x223c255803d0302 0x224c4448181045a 0x3b40aa4181807a) (w 0x5460b9812102a2 0x21cc0e98abd114d 0x224c43d88670fb6 0xf44448ab91136)))) (q (q (q (w 0x206c42b88350662 0x92c2f7837e82e7 0x3041d582fc83a7 0x13cc08e809100d2) (w 0x1a3c45381d3032e 0x5cc2cb86610a22 0xcc444986470fba 0x206c41a81fd10ae)) (q (w 0x22240c08ab91136 0x54444784ab007a 0x6044448893007a 0x223c4e2887282a3) (w 0x65e44984ab096e 0x5440f2c1951009 0x21ec3ed830b106a 0x65c40d889310ae))) (q (q (w 0x54601e88890302 0x544110c2bb012d 0x8620a8c03d0302 0x1f6c18588730152) (w 0x60632388a110ce 0x58210cc66702c5 0x51440f819f0b9a 0x14f40fe82191092)) (q (w 0x256c347889b114e 0x1f740c089d10a22 0x191c45082250096 0x206c42b8331007a) (w 0x223c25581e508ce 0x1f6c18588350092 0x224c42b888910f6 0x1260a8881b007a))))))) (q (q (q (q (q (q (w 0x21cc2ce80e91135 0x280c34f81eb111e 0x3bc14e86b1011e 0x25c31688a10c8e) (w 0x67e202804c8303 0x54c19080c10205 0x89443981b9020a 0xa4323881b1142)) (q (w 0x147c44784ab0302 0x5440248097033e 0x8a44498889007a 0xf432380490c5a) (w 0x192403987328053 0x14440e98043023a 0x20140b9859700c6 0x1f6c1858835032a))) (q (q (w 0x224c42b864710f6 0xa40cb81511036 0xa4110803d1112 0x29c4524029807a) (w 0x3a40f58203103e 0x22843238ac51136 0xa40418089111e 0xe6a024c889007a)) (q (w 0x14444968193006e 0x12443983750f1e 0x94c3ee808900a2 0xa40418647158a) (w 0x147c4474049807a 0x1b4439804d0152 0x1f6c18580490096 0x191c562889b10ce)))) (q (q (q (w 0x222401480831142 0x27ec04b4049807a 0xf40148049106a 0x2b4c4f94029955e) (w 0x1a3401b8488807b 0x1ce030868c8093 0x8ea022c09d0089 0x9342be800b03c6)) (q (w 0x1c36b80dc8107 0x22608d8988800f 0x20e321858f0105 0xa5204bc03107c5) (w 0x36446140a98362 0x226070808881bb 0x103a00ac0630029 0xe8a074c92d006e))) (q (q (w 0xa5a081c0d902fe 0x11ac28a411d841e 0x3bc316813082a3 0x54e2cb89d88263) (w 0x21a20b7c1a102dd 0x5bc1a341738192 0x124183416f8682 0x5360a6830682ff)) (q (w 0x15f20c0c2cf0559 0xe7c25141958482 0x191408d8661032f 0x6860648a48833f) (w 0x14e20dcc0db14d5 0x74e0df83a7013e 0x12020a8c0c902a1 0x36c1e481b911e6))))) (q (q (q (q (w 0x40e19281028373 0x1e1c3af8a8d08f1 0x19842d4869e83c7 0x61a0f2c4cb0c8a) (w 0x3dc0c3c307043a 0x88610e8268841f 0xc1a037c5a300dd 0x2c037422581c6)) (q (w 0x27415282ae80df 0xc941d083a30dea 0x6562cc81948453 0x682116c93f02f5) (w 0x1cca0d0c0c914e6 0xb0c0b6423d81e6 0x9162e88aba8483 0x8c3d580b30451))) (q (q (w 0x239c2e6883a8047 0x2b7433282448167 0x1ce43dd86710cea 0x13cc47582c5117a) (w 0x2aea114c32505ca 0x2b742e882118422 0x91653c84f30cea 0x8c0f983710335)) (q (w 0x1d7c485817b0fde 0x1eec3df815f0e3a 0x29e406d87b50f82 0x1994122419b864a) (w 0xc94279819b0ce2 0xef40f586bc8337 0x2354252817b0cea 0x14540cd87371172)))) (q (q (q (w 0x136c447887308ce 0x206c2d18ac50996 0x21ec43387db0452 0xc9417284f30032) (w 0x8a616e82548337 0x8c287836909c1 0x1c740d5817b0056 0x1c843bc87650a72)) (q (w 0x10bc21584a508f2 0x201400f8417084e 0x199428a80c101b2 0x19d442486170cc6) (w 0x219c3ed89550ce2 0xb9444484f310f6 0xc944538a79103e 0x2adc11442499126))) (q (q (w 0x1a7a114c32514f2 0x206c56284db0266 0x230c06c88050452 0x9243e0871d02f6) (w 0x6443d88670fb6 0xb9419284f302a2 0x222444d819b103e 0xa442289ed114e)) (q (w 0x206a099c89310ae 0x1d442b181a713f6 0x7ac33186650b86 0x19c433a83bd085e) (w 0x22e446a84a502f6 0x54443d88670fb6 0x2012125c2e5064a 0x8c06c836b141e)))))) (q (q (q (q (q (w 0x1f0438e817b1186 0x1c8453c82490266 0x66c40f824b0e6e 0x21ec43387db1136) (w 0x229c444889309e6 0x211442b832513da 0xb2c12041338052 0x11540e881588337)) (q (w 0x66c40d819d00da 0xf0c485887309b6 0x5ec4cc871b077a 0x2aec06086ad03ea) (w 0x172c28a8549094e 0x19c433a86170cca 0x21ec43387db1582 0xb9427981b902a2))) (q (q (w 0xea20e8c32514f2 0xdc435581bf0456 0x230c0fa80230d4e 0x57c38e890b02f6) (w 0x7443da87c10f7e 0x21ec43387db14f2 0xb9427981b902a2 0x153c33a4023864a)) (q (w 0x22e446a84a502f6 0x211409980230e6e 0x224c27988570052 0x8e4f688a71112) (w 0x7c04480150e65 0x201406c86b4802b 0x226c20b842f002a 0x2554424867505ca)))) (q (q (q (w 0x1994122881f0cc6 0x21ec19284f30ce2 0x76200ac7db10ce 0x22408d808b011a) (w 0x9b4057873304a2 0xe6c03682170412 0xafc0cd85a71036 0x542e58abb114a)) (q (w 0x198c3328245103e 0x255433886751092 0x13cc43d88670fb6 0x211442b832514f2) (w 0x66416a40159126 0xdd41cd806d0a22 0x30406482291036 0x1c740bd88c303d6))) (q (q (w 0x219c3ed80150f82 0x229c00c87dd10f6 0x211442b832513da 0x12ac44784a90052) (w 0x224c01184b710e6 0x18a44cf40159112 0x2cc11c82068113 0x19942e180891136)) (q (w 0x36c06481eb0cc6 0xc240bd86710cea 0x5439b88b911aa 0xc9401184b710e6) (w 0x21ec43387db05ca 0x13cc42b8029108a 0x27b445388891126 0x249411e8304802b))))) (q (q (q (q (w 0x207c15f834f023a 0x219c3ed82450752 0x19d42e1866510f6 0x13cc33886671092) (w 0xfe40f6881a8047 0x226c1e6821d07ee 0x1ab41a7881f0b9a 0x129c18283070e82)) (q (w 0x14e406080c70d46 0x242c5088025085e 0x1cec46084a50dfa 0x1f6c01187370e72) (w 0x185c33a887b10ce 0x199c42486650cc6 0x8e0db84f30ce2 0x8740c180d1060d))) (q (q (w 0x1dc40f85cd1136 0x8c195881b14ca 0x170c4248131100a 0x13cc33886750cce) (w 0x3bc25d40238c5a 0xdac531884880ef 0x88c03b88050892 0xafc2ce82208113)) (q (w 0xe84452881b0462 0xdac17687e90622 0x1f0439e87b502be 0x2b140a6826e811b) (w 0x206c45285a9043a 0x6dc1d482bf058a 0x2344248131100a 0x18b400c8089103e)))) (q (q (q (w 0x622044c7c10e7a 0x1de1b08077124a 0xc1418180f31099 0x21241a7808d924a) (w 0x1dc402844906d6 0x1a9c1e481e2815f 0x1aac1398283016e 0x74c19d833d0582)) (q (w 0x199c17688d70626 0x173453c84f306d6 0x119c4578872816f 0x7942d4888f13b2) (w 0xea4162881b114a 0x21240988805036e 0x226c057881f016e 0x21ec43387db0112))) (q (q (w 0x57c31684f30032 0x1f0439e87b50e56 0x1efc48587bb0ebe 0x222400a88350046) (w 0xa442289ed114e 0x2462044c89310ae 0x10a404f82a30b72 0x264c28e833b0da2)) (q (w 0xdac33382ed0a72 0x21240db88ed09d6 0x1f6c03b8a65100a 0x1a03bc87b10ce) (w 0xcec19e8273016a 0x21241b5866705da 0x1f6c09781710262 0x262003c83510ce)))))))) (q (q (q (q (q (w 0xc1c22a821d033a 0x1c40281b70a72 0xef40128077103e 0x119c50884790182) (w 0xcac40d81e5111e 0x1cac3af890b0112 0x8c3da87bb0f7e 0x13cc42b8029108a)) (q (w 0x27b445388891126 0x1e00a88350c5a 0x12a425b8a0310e5 0x5441a862d000e) (w 0x644f688931112 0x29e410840078692 0x8e1758150802b 0x5a014c8b70599))) (q (q (w 0x281203bc0e701f2 0x19444f540898c8a 0x27e2c280fa8133 0xac2057c4ed0ce1) (w 0x201a05ac467095a 0x1e205bc60504c6 0x16b405d806d00ba 0xc94420405d8c5a)) (q (w 0x11540ce40799062 0x1c65518070818f 0x198205fc123017d 0xc12068c6430b32) (w 0x200c0d780a500ee 0x29617582f680ef 0x10fc04b40c98192 0x39e31582d0812f)))) (q (q (q (w 0x65207dc64d0b69 0x4c37a411b8c86 0x48e00987aa823b 0x2d2099c3331445) (w 0x132c0cf40b58c72 0x27e31c809e82a3 0x99a066c0130199 0xcc43f4400f801e)) (q (w 0x62617581a08307 0xaa03bc62d00ed 0xcc40e1402b803e 0x11e023810e832b) (w 0x172087c3b70a7d 0xccc558405d89b6 0x58e0098162833f 0x10620c3c635030d))) (q (q (w 0x69401641a18ca2 0x6963268322805b 0x1ba0d7c4ab0399 0x18d4107406f843e) (w 0x6fe00982188373 0x15ca0a3c14705c1 0xc1a020c041007e 0x19c2079c0f3044e)) (q (w 0x161c29e85550f12 0x1ce03680728387 0x61626c8185000d 0x5a02fc0f500bd) (w 0x1ec413d41cd81ea 0xdc1dc41d18472 0xf042e58aaa806f 0xd4417841d38b16))))) (q (q (q (q (w 0x79651b871283b3 0x67c0d380c30f85 0x172425341a78666 0x7d627481ed8ba2) (w 0x5da103c1fd1345 0x7c54a40938126 0x82606c82fc82ef 0x1a9c1a681f305e9)) (q (w 0x36c10082fc841f 0x19940574201841e 0x13ec2e58674815f 0x83e0578ac11232) (w 0x84640286891005 0x85e27d85d10ce9 0x4aa0d1c4e30345 0x1a2c238812f0d12))) (q (q (w 0x49e0978127057a 0xaf441a8133022d 0x18bc1594127824e 0x16fc15a852c8257) (w 0x24cc093885c8267 0xc72093c127086e 0x3e43b942198716 0x8161028ae281f3)) (q (w 0x8861d188cb0245 0x8a62e682030501 0x10c211ec20302f5 0xce2120c7510cca) (w 0x18a41594245824e 0x14f42c28a9a8493 0xdac110424b89f2 0x9161a48244849b)))) (w 0x1fcc562839f0251 0x2ee25f862b0176 0xe82127c1bd0745 0x128c3710582)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1144037463540572278),(6,139653681987788),(7,6383334649110935617672),(9,974901),(10,3568263527607189239452275158109088103233069062),(11,131952268165252),(12,247),(15,102815948365981),(17,3394597273062768812051),(20,193133457167108237248782532614),(21,76774906955189633609343124),(22,604175192509717785668759003284),(26,37887379405291823623782382734165614728),(27,887299847174111366),(28,869290396399902854),(30,20771337609745775615846075549136060422),(32,13208400238713586335751),(33,905319193217540233),(34,12986944728738331762705),(35,9076640358012074377360),(36,73752887684684622136123540),(38,15436677319),(39,693273021061321341265286209541),(40,15436792007),(44,54503702640835042062978554688285376516),(45,9740205143287027277828),(46,8412670171245624762521),(47,7969952794534355280005),(50,37783433354957087979618340),(52,7969898749689559416977),(53,129757876101284),(55,8486533698287962366085),(56,70125076996477583451422869),(57,604183655912936407495888502921),(58,2089056),(59,1080963427712991260),(60,1080963978207174713),(63,269896318663066720822047588356),(64,37782510923167361946525725),(65,69823915646403679268290728),(67,13540261456164526620678),(68,1761461),(70,9372044971119771754649),(71,972895729294188692),(72,95668115996806),(73,85837127614242209835155473),(74,102816485318825),(75,125357748953229),(76,127006345191593),(77,527423212600541440821798543496),(79,31133566489239492302782484),(80,534854781217937638013594124424),(81,139100771754148),(82,1387139475112624147),(83,1085462629294833800),(84,123616244075262640916799494),(86,1098999269854716037),(87,208915598630997),(89,37782658519622006639837229),(90,12618036868861838139465),(91,864791196094234681),(93,74356870965618177687756952),(94,127005875314844),(95,824246153520513171),(99,905331288583643217),(100,1387155418232823827),(102,2398342472200383283220),(103,1071983718196125862),(104,134155922505897),(105,13134568225872584286281),(106,783714856385847430),(107,855787295844196525),(110,11363577186163427287069),(111,9298235503766375211185),(115,127007888580761),(116,574473094970082794893888233608),(121,1099004215307739269),(124,1144013822027341973),(125,140200283398294),(128,309517654397525855718364020768),(129,25692072022793869227982877),(132,1441187617638129681),(134,562999987106652228),(135,250093812170447533423001124868),(137,10846928735012546469922),(138,10256777031044749778962),(139,2080864),(141,127006881947811),(142,11437260579666835972134),(145,11437260579666835972118),(146,37782916823603376439337033),(147,5704785945),(148,40878710342895401940827433942558097560),(149,2072757),(150,628931575443817697552687677594),(152,102816485187737),(153,131957436235947),(154,534855083154316699033710788742),(155,14362935495),(157,1040449724912951449),(159,234973840262091569683185329389895085664624758602383364),(162,596747854357895465034881114246),(163,1099005314953715865),(164,13134644787066249257001),(166,9002988488606210007177),(167,37782916796574630708518941),(168,1098996517921038483),(169,1108012515416514713),(173,1107986124452839568),(174,97020134199069293020495908),(175,3383607),(176,37178453918299658727628836),(177,36875853429412245696585764),(181,72539460291987127899766800),(182,76770700660638330011238416),(183,8043627195683057139858),(185,12544200349672429494291),(187,95118695833658),(188,1108011416710193305),(189,1387144423049437220),(191,73752887684684622136254612),(192,56826413392396192471875724),(193,11806208975238309716009),(194,1144033615250096281),(195,7969952816526467080340),(196,3247009800328361451539),(197,792376530320781444725915140127),(200,693273020692386448246155976712),(201,4990069514885993042334531370156166),(202,32644797613773472336879657),(203,9076847541739962310806),(204,972864940955304072),(205,628905579811949209898700840990),(206,936859236566376601),(207,983017480915965245561271164934),(208,8560329687280754548905),(209,122606016749714),(210,1148518521636069520),(211,983017480915965245561606709254),(214,11806208975238510927897),(215,12544222867120810532893),(220,7969952816526467080345),(223,37782547794123217577615396),(225,309521885859327508243240263716),(226,3252489),(227,76775645023141755411300550),(228,1144013822497169554),(230,8855396511171925418130),(231,1387138925357015081),(232,3800484176835083935785),(233,37782658452077358883446825),(235,7969817698090406273160),(236,117110539198621),(237,309517654655852325396332036132),(240,8560194570494699405465),(241,1042378157802076468892043608100),(242,1391679362986172466),(243,855786745148760218),(244,90673421260580225223573545),(246,123315045777652445849600045),(247,135256105197769),(248,20771662138204163540983990606809604102),(250,1010196855010560369844457848877),(252,2150185509078721673959301611405318),(253,1098981125563588761),(255,1715902247910916132),(256,8052879209406021841815715455320070),(258,119989614136321549866778630),(259,11363649245406799765545),(260,11363577186163292930077),(261,37782732306603249683062825),(263,63140865351073540909036793534190059526),(264,1277980),(267,1711436583582408749),(268,1148553157460549798),(272,19647332217234683332919318),(274,1098977825887821971),(276,107599010095646715792498733),(277,8032705742153564118512365650313222),(278,257522057164172485525231804452),(279,3383639),(281,7140254967139149950700523096711237),(284,1387164214258737193),(285,8523427202930136350852),(286,11363649248705267540013),(288,980563363679048020811141709890),(290,17113292825),(292,229),(293,3671482606295497642899199062777885),(294,19647221536770241075609622),(295,11806353092076257083417),(296,11806208971939909066797),(304,1085496718316232877),(306,9039949558238112309417),(309,6235706646178032681105),(312,37782658519623655907237908),(314,6085460710890110692861538700902412),(318,37783433260371048564760596),(320,13134568225872584187940),(323,1711436585126076493),(326,9371905359531323236517),(328,1711436584656314445),(333,11363446580124294914068),(348,1474612),(350,181),(365,139652338999399),(369,1966176),(375,14499438109751106387972),(384,9372044984864136929449),(388,15385147558008480768020),(395,14564253849),(403,1148522920890466438),(410,105015240040582),(421,131955757604967),(422,14647012061241271173124),(427,118210789040281),(428,139648849559557),(429,1581152),(449,1245208),(452,1098984424098472083),(461,905320293467455641),(462,1867876),(463,15637995689),(466,14020376775865171681388),(469,11400650838089365364756),(471,193),(473,118209782268057),(477,109412279795844),(482,107598235323386771469148165),(506,58492968690803916469930165103328043077),(515,139652339515511),(523,269902968788186869195566759980),(527,8560081978854747472005),(528,2080832),(539,2080892),(547,1585320401054588960),(548,11806353092076257083421),(550,135254226051241),(551,64),(557,1513254010118275088),(578,8117540287062857719961),(581,1080989263283986477),(591,8191327264457341984921),(594,15385147558010628513860),(595,15053020595190753755202),(609,7969961814378463568008),(629,106389051204313617468227613),(632,107598235323386772274618404),(639,517280375533215471646319354610761683148806),(650,227807566732857310913233305620),(655,972895730301067417),(658,1144019870682652697),(661,1008928926708973726),(666,1966204),(680,4949442797768739561456041345196130),(712,9003074084491282948260),(714,135255501217945),(729,17047560421),(756,201218077835310),(804,972864941223780499),(814,100059920670745),(833,1148548761762906295),(838,73752887684684622135984260),(849,14352044320389790793794),(853,14610172612439680614406),(855,15089787958356128956422),(857,3481897),(859,3547417),(863,3318025),(865,25942680003083386629978382538154258800297690316804),(867,3350797),(868,1753174),(869,309515538777341534515153371156),(877,3350807),(880,3449113),(882,9076798002144061104275),(888,3514653),(896,3547433),(897,3219755),(900,3481901),(901,3547437),(902,4237311745022750506392440503135045280143114246),(904,3350833),(907,139103791939783),(910,3547445),(913,3449143),(917,3383611),(919,51512290791499513224939297790329503766),(920,3350847),(921,139648849559684),(926,3547457),(927,14499618272979467206722),(931,3121481),(932,3481929),(936,14610298737421724516418),(937,3481959),(939,7268809891495854506117),(943,3449173),(955,1974396),(959,16174481465),(963,3449189),(970,135252212498591),(982,527417468764034219185229938824),(983,16510656725),(994,855787295844049043),(997,73753035317183457212530820),(1000,2023526),(1004,1835104),(1009,980563363679120080605477978178),(1015,106389051208817216156344337),(1017,15571017941),(1043,108203214751036998446268454),(1071,2064508),(1074,124),(1112,215421214167873402515579207705),(1114,1108004270018969695),(1116,3416373),(1118,3449141),(1119,2150158270771006118228631549427716),(1121,1387139475247112212),(1122,3481957),(1127,3383655),(1130,3416445),(1133,3514709),(1134,3121461),(1135,11363649243757330972713),(1136,8892375571561427706001),(1137,132506520494244),(1144,9003002018649833939091),(1148,122060220833990),(1149,881506399244266231986234236964),(1151,11806353092076257017885),(1152,106389051217824416216391709),(1157,3514721),(1164,2150158270771006118235229424582662),(1168,2629941),(1169,1108019664121430217),(1175,1098981675319500963),(1177,253),(1183,11400556267445663858724),(1186,574469467638996418572978274436),(1187,1107986124989816982),(1194,208915598639163),(1197,135255501349080),(1202,19647110842791150504640532),(1205,121506639339669),(1212,1044931881915932808),(1217,1099004215307870356),(1219,9076834012795984167062),(1222,208915598639155),(1226,37782510914150816641482772),(1228,37178306330818128227246116),(1229,99135754527523827993837585),(1233,1387141124581662756),(1235,193137688850243785514731831302),(1241,208915598770275),(1245,11363460092572981370921),(1247,3514649),(1252,118210252169369),(1254,139652338720851),(1256,17047560393),(1257,11806208975238510911513),(1260,1108013065172328601),(1261,1108019662241996953),(1273,14462598659850004201478),(1275,1099004216314503332),(1276,93694961032856553415655449),(1277,17047560361),(1278,9076834012795984191638),(1282,2015413),(1285,1387139475247112228),(1288,102763306790159455309414420),(1290,869294244891959444),(1291,117110136406169),(1292,169882935853115),(1310,11806208973589243617321),(1318,14056833363716612964420),(1332,2015445),(1340,11806353092075854422047),(1348,240186059693359544502181036061),(1351,9002984002598030459013),(1352,1582216129874555527191914881269764),(1354,1523770),(1360,1076465876877131934),(1366,968391031162069145),(1371,11806353092075854307345),(1372,15504023768),(1373,3568263527607189239452275158109088103233093638),(1374,170157966931520221232220264438032161382406),(1375,980486293957030778804621639746),(1376,208915598762085),(1377,208915598680155),(1378,135255299915945),(1379,134154848641193),(1388,11806353092075854364697),(1389,120960709206164),(1390,208915598762029),(1394,881506399096678750455733854244),(1397,40545916536407213599615826267587649572),(1404,126035128867282859900444708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2305115 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17a20d6c3730359 0x642043c44b010e 0x7f412f418d831a 0x75401c80068323) (w 0x28605081548073 0x956269844d0d19 0x2b12007c23f001d 0x1ffa12bc4cb0c8a)) (q (w 0xea212fc889024e 0x193410c4263836e 0x198c2e2866c8433 0x54e321815284cf) (w 0x37e1ee80df04dd 0x4f2017c02f0141 0x3ea050c0530376 0x187403241bb8242))) (q (q (w 0x61a032c1db02c2 0x24017416181d6 0x1d42017c68d0912 0x76e56e8217015e) (w 0x2ab44a3809b02a9 0x1b426086530242 0x29606180a48137 0x5d2061c205033d)) (q (w 0x7d43374175831e 0x1b40cc418f8ce2 0x13cc059419f89b6 0x46413581a483eb) (w 0x4408c8986842f 0x9ae34488a084d3 0x1d42139c4c90985 0xf44aa427b840a)))) (q (q (q (w 0x255201ec36f06da 0xeac461427f89e6 0x9ae135889c8507 0xa1617280d90a29) (w 0x1cca147c6890fb9 0xa3c3eb4293848a 0xa562c9826a851f 0x13214bc58d04d5)) (q (w 0x15a4028404d8ad2 0xa762bc826a80a3 0x9aa14fc59904d5 0x9941354247848e) (w 0x1ae035826a84cb 0x9aa151cab904d5 0x2f413540cf819e 0x8ee11d826a817b))) (q (q (w 0x9aa0d0c1a104d5 0x984135413b8276 0x39e073826a84c3 0x9aa041c08304d5) (w 0x15a403741c7838e 0x46e08d826a80df 0x9aa068c0d104d5 0x51c13540998132)) (q (w 0xab62c8826a828f 0x27f20a9c15304d5 0x15a4099426b8ad2 0x9a62b482688267) (w 0xc9a048c28f0121 0xa3c19a42af851e 0xace14789448563 0x51209ac28f0269))))) (q (q (q (q (w 0xa3c0c94145851e 0xde14780368327 0xe206ac28f01a9 0x7c0b74039851e) (w 0x27da008c01104f2 0x17c00b416f8c52 0x12fc0cb87f280bf 0x60442341978c8a)) (q (w 0x144c126817d01aa 0x1eb41ed80970356 0x1cc24480490d1a 0x79c42340979082) (w 0x25ac066801702fb 0x207404b80c101ea 0x210417284e50166 0x5f440e4097912e))) (q (q (w 0x5c10180cd0346 0x2b457580c101e2 0x14d403c809715b6 0x1a142938681089e) (w 0x4142c188410d16 0x225c29e883111f2 0x5440cb811f01a2 0x1fcc1cf8ac50252)) (q (w 0x22943158645097e 0x2294122844e80f3 0xe7c03c8aad0ff6 0x2ab203cc0890fe6) (w 0x1d5a044c09b009a 0x4641354037806e 0x37c14e40978c8e 0x1840b78137055a)))) (q (q (q (w 0x26e12b806f0b46 0x20e15183170105 0x15ca056c2130f95 0x18ac57540cd8c2a) (w 0x18a426d892281bf 0x316062820481eb 0x3ea08fc5ab03c1 0xabc06b41298232)) (q (w 0x136c0cf80690122 0xb3c04840d786aa 0xc5c151415185ae 0x170c035416f838e) (w 0x5f6269815880d7 0x14e20c0c27b082d 0x1920cbc45709ee 0x97a0cfc1fd0b0e))) (q (q (w 0x4c003801914d2 0x294061400790ae 0x8ac27b8abe814b 0x1a2c43d40c3888e) (w 0x1a6c34480068347 0x1a0d1c1a310ea 0x1f62003c6870d2a 0x1a643ec41c7899a)) (q (w 0x79e28287d883c3 0x1f62115c4d70fb1 0x7543ec424d898a 0x9ae297852a83ab) (w 0xe2003c697000d 0xcc410340398116 0x6b619681ac8117 0x372050c4bd0141)))))) (q (q (q (q (q (w 0xc9411040dd864a 0x8861928284840f 0x5fa0d1c1a31579 0x5fe07b84d30c56) (w 0x9ee43d868910e9 0x269a142c21d0449 0x9ec355428f84f6 0xab613d8750853b)) (q (w 0x1aba157c27b13e5 0x9ec25342b584f6 0xb1e13d873e8577 0x105a167c27b0d45) (w 0x9ec48c42d184f6 0x7c613d81f085a7 0x1c3216ac27b0d85 0x9ec55d42d784f6))) (q (q (w 0xb7e13d8a9085bb 0x7e2170c27b09fd 0x9ec09f41f984f6 0xbc613d87e2827f) (w 0x43a054c27b0151 0x9ec00a410f84f6 0xa613d8028802b 0x22fa107c27b041d)) (q (w 0x9ec0f642f984f6 0x76e13d81da83db 0x63a01ec27b0079 0x9ec0c0418f84f6) (w 0x90613d82408303 0x170c2af82971149 0x18cc2528675077a 0x1cdc47f427b91aa)))) (q (q (q (w 0x13cc098827b100a 0xb415b88a7072a 0x78434784a906d2 0x5bc08c831f0642) (w 0x54c04180e30546 0x10841cc825f058a 0x206c00c862d1112 0x8dc0ae83a8805b)) (q (w 0x162413488450656 0x87440d802d058a 0x5e4316822503d6 0x2b439940838032) (w 0x5e42ce808301e6 0x20e31688730032 0x198423c84cb1399 0x4943dd82950ebe))) (q (q (w 0x13d445385cd0cea 0x640f0868f096e 0xc1a056c8a50786 0x18b4056880501de) (w 0x13cc0f581e281c7 0x17341e180e3096e 0xa540a4881a81c7 0x38c44485950b52)) (q (w 0x199c33787bb0f0e 0x78434788a70b9a 0x1e1c0a440e38032 0x6e43dd82951036) (w 0x222433a859509a6 0x4c440280ad09f2 0x38c45388490b9a 0x226c45281e10d1e))))) (q (q (q (q (w 0x2b6439862d0032 0x2b440281b70105 0x9a4422408383c2 0x1ccc40d802d0416) (w 0x5e41098227043a 0x7ec42483070032 0x229c279808301de 0x222431681e10d1e)) (q (w 0xb600c80ad02f2 0x18b400c85b30cc1 0x87404b87328107 0x25e31680f30426) (w 0x9f42c188cf0199 0xc843e5875b0462 0x50c4538a11100a 0xc1c09580c101de))) (q (q (w 0xb6c23383e9012e 0x12dc04184cb111e 0x640bc8889022e 0x20e31680f310e6) (w 0x5bc111802d103d 0x18b407980830476 0x155a041c01902f2 0x22f446287bb1366)) (q (w 0xa1a04bc17b0e32 0x32410040cd83da 0x38e31982848193 0x9e013802505f9) (w 0x2b1417983af0309 0x238c40f40ef8032 0x874452844f005a 0x6407780f5106a)))) (q (q (q (w 0x86c00c8254805b 0xb407b8635142e 0xb402e80ac81df 0x85440f802d81de) (w 0x16a40a6866080bb 0xb440f88a5014e 0xb600c862d00ba 0x9cc090803902b5)) (q (w 0x72407c8a148073 0x1761ae8389125e 0x1082053c35b10ad 0x3be01687ff024e) (w 0x28e1a9828d0145 0xd7c079c6350601 0x2ee00c80ba81ef 0x1cd40af89f9111e))) (q (q (w 0x20141b582ed13a6 0x3cc05183651092 0x3dc2928857108a 0xb43ff80ef1112) (w 0x6d405340a3914e 0x29e01687ff0366 0x6f40f381c7090d 0x201407e805d10ae)) (q (w 0x18d401687ff014e 0x22c202ec0ef1112 0x19d2053c36b05da 0x13e444d80f78b9a) (w 0x61c18381c7043a 0x235437081390182 0x28c31a87370e72 0x113443984b500ba))))))) (q (q (q (q (q (q (w 0x2ec447810b0032 0x1ffc42280ef1112 0xbbc39740f9805a 0x4e409e80cb0096) (w 0x7b2065c6e10e46 0x1eec3bd867509d6 0x16a40f084f90196 0xb2445282b5055e)) (q (w 0x9440d683a9057e 0x254402881f01f2 0x42c053884903b2 0x21cc4478407096a) (w 0x1f6c00c844d0176 0x3bc444884510ce 0x1ffc32e805d0146 0x1c202ec421005a))) (q (q (w 0x8fc00c844d13f6 0xc1c07f80eb0526 0x1ffc09388890c6a 0x1c602e8421005a) (w 0xbfc402824b0179 0x85440f85cd01e6 0x71c439821d1136 0x72400c844d02c2)) (q (w 0x1ffc093888900e2 0x28e210805d005a 0x2641238aa1019d 0x1eec3c38281017e) (w 0x4dc05181d9074a 0x11344398161097e 0x207c44d85cd0032 0x85410e81c905fe)))) (q (q (q (w 0x3cc1cc807103d6 0x1ffc21081271112 0xb621b805d005a 0x3202ec20300c9) (w 0x172006c5090a06 0xb2c0c8405d8b9a 0x274014405580aa 0x4441d083a3054a)) (q (w 0x1c4c0af8123023a 0x732014c8bd0e72 0xb0414e407181ca 0x3240ed409d8592) (w 0x137c13540a391aa 0x1b41158156814f 0x221404f88968177 0x1614278409f90de))) (q (q (w 0x18420f40bf8a7a 0x326099868280c3 0x55a065c9c90d91 0x127a067c06703aa) (w 0x2ec072c1a9009a 0x91c067815b0122 0x48412683b30486 0x2ee06586c90ca6)) (q (w 0x90c12380e50121 0x55c03680670766 0x19e06586c90242 0x52c019839f04dd) (w 0x19c15886c9011e 0xce364851f0196 0x229c41a89951111 0x1c5c34081eb077a))))) (q (q (q (q (w 0x2ec1cd819d0b5a 0x2ac06080cb0562 0x91c026808902b6 0x23c0a581d70766) (w 0x251c1dd86e500ce 0x1b2432980330242 0x132c019c6c90a3e 0x293413f40678d92)) (q (w 0x191c07a80828113 0x2ae4e889d88107 0x20c0bf81ef1149 0x191c05540bb8c8e) (w 0x199c0f881168157 0x207c046834f152a 0x219c3ed80ad086e 0x20c44d88730c5a))) (q (q (w 0x206c05d88890156 0x23616c811e8107 0x1714055c5cb0301 0x2ee344881e815b) (w 0xe415b81a90085 0x13425089c90766 0x4842608aad0ca6 0x10e05d881c8073)) (q (w 0xba4175802700fd 0x1fe17a8ae511f6 0x15bc2b982ab0225 0x198c33282ac8177) (w 0x2e00580368197 0x21c3cc851b058d 0x209c2b782ab0bd2 0x1bda01bc53d0082)))) (q (q (q (w 0x1d4c05d80590d7e 0xe341a040418e92 0x14e41de80c680b3 0x21e23384ab08f2) (w 0xf205dcac105a5 0x1c243dd827515ba 0x6c17e8719117a 0xec0018001003a)) (q (w 0xb9c0f2803c8003 0xe00989a30cce 0x1420a82df04e9 0xb72002c2af0e06) (w 0x140c78665019a 0x98c56e8003051e 0xabc38180010152 0xe841d481b10076))) (q (q (w 0x282c4d1828e8007 0xec0fb83a10e32 0x2adc16283a90362 0x1eec001403d8662) (w 0xd3417a8003917a 0x1c243818001000a 0x7dc01e82af053a 0x6c455b83a104c6)) (q (w 0xec16283310752 0xb3c332818e8003 0x21843448866800b 0xd340ff80048153) (w 0x1b1436086c70152 0x6c21985c900f6 0x7dc38482890516 0x5f43f340058076)))))) (q (q (q (q (q (w 0x13dc27982f910b2 0xbac174898d09d2 0xa6c17a80c1003a 0x143de871915ba) (w 0xe8413181f70552 0xea40d58ad9156e 0x12c01d82c50662 0x1c2400189a2800b)) (q (w 0xb14002803d0002 0x61988ab703ee 0x73c12c803f051d 0x1c744dd81f70002) (w 0x6c455b83a10e02 0x6162873d0752 0x902001ca191345 0x235418482e1018a))) (q (q (w 0x17143c087790e3a 0x6dc0a785390b96 0x2e40ac400589f2 0x1b6c15d401b82ae) (w 0xee13b8042803b 0x1bc43dd809305ad 0x40c38d88bd1512 0x210417280dd064a)) (q (w 0x1d40d781b700ce 0x13f406c88610faa 0xf612981270ff6 0xfa41e281df0081) (w 0xf0c05f8585095a 0x11c4009886f013e 0xfe44b853d118a 0xfc26d806d0069)))) (q (q (q (w 0x19c05e848d00a2 0x1d8438e80dd1082 0x5c4129803d0eca 0x49c3fd80d908e2) (w 0x254021403590a6 0x18ac5638078807b 0x99c2158036807f 0x2d44cd83fb01a6)) (q (w 0x233c3a488c50f76 0x1d6c3b0875f045e 0x13cc1e1858508f2 0x1061f484ab08ce) (w 0x11c40bd81eb0f95 0x2a5407d88410b46 0x1d427986710cce 0x14d41d78853114a))) (q (q (w 0x12c50288308097 0x199c54a80fb00de 0x1eec24c81050ce2 0x1d943af822f0e3a) (w 0x9143fd86410eb6 0x12ac23384f310a6 0x21bc020889707d2 0x229403a888d0696)) (q (w 0x12e4308535075e 0xc940bd89210029 0x87c00b81291082 0xb440ee856303e6) (w 0x5cc33a82f90b86 0x199c54a89831062 0x1f5433886650cc6 0x214c12287fb10c2))))) (q (q (q (q (w 0xebc452807509e6 0x5644b85a30a6a 0x5ec00b82171081 0x1fec0f5820d043e) (w 0xebc42988a5048a 0x6bc401856500df 0x1f0438e88970b46 0x941de83bf002a)) (q (w 0x13cc23d80c108f2 0x14d4020804b08ce 0x2234255886f10c2 0x961a588a500ea) (w 0x30401289831061 0x10444b804b08f6 0x14d4279886110de 0x223425584670696))) (q (q (w 0x2b2012c8a500ea 0x494086822d03ea 0x13cc19282e50046 0x12e29e83c3096e) (w 0x1de403b88b51201 0x20c409284a50916 0x225c2c183c30096 0x132c12b88410cc2)) (q (w 0x1f54026802506ae 0x12dc29a84f310c2 0x9143fd89db10de 0x229403a864110a6) (w 0xf454a4025875e 0x1eec33a80890916 0xf627984790ebe 0x43433a81890155)))) (q (q (q (w 0x20c4192817b047a 0x1c743dd8267007a 0xf0c23c87650ebe 0x214c43087d5112e) (w 0x12dc29a84f3075e 0x1bc0358674807b 0x1d943af871d0f76 0x2374037404b8a6a)) (q (w 0xef41df8565002a 0x30406d804b08f2 0x88419288030506 0xa7c25b853509e6) (w 0x2234233803d0a8e 0x51c42080d10996 0x1fec4ed886f00ea 0x22943208853048a))) (q (q (w 0xc0a00ac025075e 0x38c10e80170136 0x119c01e80151062 0x132c420811b111a) (w 0x940688147062e 0x21bc29a866900ea 0x214c12287fb13b6 0x561d788a50c82)) (q (w 0xa6400583190191 0x664053804302a2 0x122c0048a8f0062 0x1cc24380490b86) (w 0x1544346802f0912 0x14f42c1807509a6 0x16542d180e7112e 0x276c00a8885007e)))))))) (q (q (q (q (q (q (q (w 0x229412287fb0c82 0x261d788530a6a 0x2a5400782710085 0x251c3ca82190282) (w 0xb5a005c0c1047e 0x22f401483a90f76 0xc2417b84590e6e 0xc94172805d000a)) (q (w 0x6dc27c800b1082 0x30403880f11006 0x225c0bf88310012 0x1d42c185a30962) (w 0x221401f8595111a 0x1f544ed886f002a 0x1fec320825310c2 0xebc42988a5048a))) (q (q (w 0x5dc02140058a6a 0x1eec03a81f504fe 0xc9417282f7117a 0x3b400b80c1112e) (w 0x20c401a880301c2 0x18ac44285350c5a 0x9143fd80050c52 0x261d78853114a)) (q (w 0x210400584f300e9 0x38407680170012 0x214c12287fb0c82 0x20c401a8803112e) (w 0x14d41d788a50c5a 0x14314862b110a 0xf413288408013 0x119c0208137053e)))) (q (q (q (w 0x18ac4428861091a 0x20c40098629112e 0x14d417180050c5a 0x35409a400b90de) (w 0x81438e817a801f 0xa84107829d0f82 0xc9453c8023001e 0x223403384cb1082)) (q (w 0x1cdc3bc87ef0016 0x21bc25b83c3094a 0x9143fd88610faa 0x20c401a8803112e) (w 0x2431488a50c5a 0xb8c27983af10a6 0x1431588850a6a 0x2a5406b80428017))) (q (q (w 0xc94172836b0166 0x6ac0828841040e 0x1a40ac8155034a 0x13cc00584db00da) (w 0xd4401800905c6 0x18b444288971062 0x14d4002862b0c52 0x214c45282450ff6)) (q (w 0xd540214005875e 0x2e16c80428013 0x10a007c2790085 0x7c02140158056) (w 0x8e0a28042803f 0x10a012c2610085 0x23402140118022 0xae03080428053))))) (q (q (q (q (w 0x102017c0831089 0x1440b40318c72 0x7f449f808a806b 0x36c09f403d8a7a) (w 0x5ec14183a10746 0x199c173832506d6 0x1c7439e87b50e56 0x1eec3af81730f82)) (q (w 0xb4a01fc4f304fe 0x2adc51e867109ba 0x1cac39c87bb0316 0x58c38988bd0b8a) (w 0xcc40458195085e 0x199c01e82e703fa 0x1f6c43388a70572 0x226c017853d0b0e))) (q (q (w 0x94c344868f089e 0x13cc06f8888807b 0x22f43dd867109ca 0xdc1fa404185ea) (w 0xe4439888f07d2 0x1a24433801903de 0xe616a8448806f 0x201411a81b701b2)) (q (w 0x21cc02d802304ba 0xdc44483c30792 0x71402086170cd6 0x1ce43dd8ab70482) (w 0x233c378890b0d66 0x1c6c38c88bd045e 0x1f6c09782f50e26 0x7f4009853d10ce)))) (q (q (q (w 0x161c02e82f3030a 0xcc40cf85cb0b8a 0x1a3c453869b089e 0x146429940438d12) (w 0xf0c23a888f08b6 0xbe4444808f0eb2 0x9c01b80c1069a 0x1c744858ab705fa)) (q (w 0x1efc11788cf0e7a 0x1f6c33887b50f82 0x7f4009858710ce 0x172c2e282f3030a) (w 0x1a6c2278331033e 0x1864344868f114e 0x9e17582e90c3e 0x13e444484851009))) (q (q (w 0x10c01384e509e6 0xbcc34d8185077a 0x9e344868f114e 0x18ac478801f06b1) (w 0xbac444880505f2 0x13cc27c84e905d2 0x26640e1804109ca 0x1742e285cb004e)) (q (w 0x6144538331033e 0x1f6c34d868f089e 0x161c29e868910ce 0xf454a81fd05e6) (w 0x9e34488451136 0x9c01bc2bd0571 0x3a40c9811e804f 0x144018887300da)))))) (q (q (q (q (q (w 0x165424688a71112 0x16a4033868f030a 0x219c422881b005a 0x1a2434d889b0032) (w 0x23740454027804e 0xaa40f4403184fe 0x1cdc38580010306 0x17344c68af90f82)) (q (w 0xc454a80230166 0x68c0408873100a 0x219c3ed833103fa 0x11a011c4f30d12) (w 0x206c12381a111c2 0x1a3c45382b90046 0x113c3e885951112 0xba011c689052a))) (q (q (w 0x7f4365402f805a 0x4ec40d80c110e6 0x8c4478033011e 0x222401782b9030a) (w 0x21143478595114e 0x1f4434d844f1136 0x7843448027052a 0x219c3ed81a28047)) (q (w 0x74401b4027914e 0xa542ca402f86d6 0x199c0f88889005e 0x1a2443387db0032) (w 0x3c40068014805f 0xe8c40280250356 0x1ce4195844903a2 0x5b2006c239117a)))) (q (q (q (w 0x29e400683711586 0x1ce43dd85c500aa 0x22f403288890d66 0x74c013805d0e32) (w 0xcac2c5823903fa 0xbc54a8037114e 0x226c439881b114e 0x1a240f0868f089e)) (q (w 0x66c16e400d8046 0x2b0453c82911586 0x1a2443387db03c2 0xf1c04b40158656) (w 0x1eec00a40258b96 0x229c11c88bd0e72 0x206c4ec82b9000e 0x169c227889b0032))) (q (q (w 0x1e0118689001a 0x2b04057801d0229 0x1eec043831514f2 0x57c46d890b0e72) (w 0x1c4c38d88bd0356 0xbd401280b10036 0x25e40f582310566 0x4bc036802904da)) (q (w 0xac27988670026 0x6140f081f50016 0x1a3c45382f30732 0x16a400c85951112) (w 0x226c011832505ca 0x1f12006c0070d12 0x1ccc3248167025a 0x364402801f0012))))) (q (q (q (q (w 0x12dc01f8283152a 0x2c015800d10e6 0x6140f084f303ea 0xbcc1858399064a) (w 0x219c3ed802305ca 0x16a42ca88891136 0x1c00c868f114e 0xae2005c44f0d12)) (q (w 0x1a24003800b005a 0x256c15e8184800f 0x1c2ce869b0032 0x1ebc12f40078d12) (w 0x2e34480070032 0x1dfc01680a50571 0x1c3ff88670fb6 0x36344800b1136))) (q (q (w 0x206c15e81a70571 0x1f6c39b88b9001a 0x1a2400387ff10ce 0x63456182d2802b) (w 0x17144df87bb0586 0x22f456c824f0212 0x69c0e980650e36 0x1ddc15e82b903fa)) (q (w 0x1f6c19b80570b16 0x12f4005889b10ce 0x7bc43987ff03c2 0x1a2400c800704be) (w 0x43c0df401b802a 0x41c2488379040a 0x21405080450216 0x6f425e8197009e)))) (q (q (q (w 0x264422401d854e 0xb3416b8229003f 0xaec3888731003a 0x2b0c5608369054e) (w 0x1eec56c824f032e 0x223c4df890b118a 0xae438d8719117a 0xb400687f310ca)) (q (w 0x6c40d85a90efe 0x226c43387db002a 0x78425e81bd0016 0x97c0f788730ffe) (w 0x363448019000e 0x2742c281ad003d 0xffa00ac7db00ba 0x16141f482f10e8e))) (q (q (w 0x21141bc80990cce 0x6e1b4872d10ce 0x23543bd8ac10185 0x42c05086df0dc2) (w 0x21402984590036 0xda41538015059a 0x219c3ed8ad9049e 0x206c38784bd037a)) (q (w 0xbc414880ca802b 0x5439b88d50037 0x1fcc43282b9111e 0x206c2d4877f005a) (w 0x7bc43987ff10ce 0x226c00c800704be 0x340f086890016 0x634161829c802b))))))) (q (q (q (q (q (w 0x1adc56c824f0212 0xcdc00d87c10e7a 0x15c3bb88670fb6 0x78425e800d002a) (w 0x7bc439800b1136 0x1a2412f80190ffe 0x2294003c44f000e 0x3600380348017)) (q (w 0x28a00ac0750015 0x13f4184401b9172 0xb0c169401d81b2 0xec02c401f85ba) (w 0x9600388848047 0x7a004c0090421 0x2a00fc2911586 0x9e04880238046))) (q (q (w 0x640938a690049 0x2b0453c801e8033 0xa600387d4803f 0x12015c00710dd) (w 0x6ec0054005800e 0x61988000805b 0x2a017c64d0015 0xe3c00540338716)) (q (w 0xee0b282108017 0x84201ec1690421 0x3b4108403f8396 0x10e0e082108083) (w 0x106031804102b1 0x3c008803d068d 0xec1a1400f8012 0xc7a005c00b0012)))) (q (q (q (w 0x8a008c02f0066 0xfc02180910012 0x6600c83828047 0x113c01dc331006d) (w 0xfe0fe8208807b 0x9a021c3310571 0x7a004c0090016 0x22f439c87bb156e)) (q (w 0x21843ea800b8472 0xae41ce88a31082 0x1c00a80b7089e 0x7e15e8007006a) (w 0x204020800f002d 0x136c008888d0232 0xe2008c007005a 0xf2416182cb0de2))) (q (q (w 0x259438d8737078e 0x36401f801d132a 0x2a540088018802f 0xac0fe84f30006) (w 0x4601480a90346 0x41d082a90515 0x6c3e087370e16 0x4416285cd01ee)) (q (w 0x7f427980a90052 0x9400a839d10be 0x3401b801f089e 0x2102000c00d007a) (w 0x2a4014800b000e 0xb142e681008017 0x2a5400b80228023 0x640fe80310052))))) (q (q (q (q (w 0x6ac00884f30572 0xe7442f8025057a 0xec2278001002a 0xae2000c00d089e) (w 0x22005c0430016 0x26007802300be 0x8403e817502d5 0x97455b84490586)) (q (w 0x1bc4359873904b6 0x1c6445e89990d8e 0xb8433882bb0e36 0x172c2e2805d1586) (w 0x6dc27c81fd00ca 0xbac11981f8801f 0x237c572807f05d2 0x8bc38e87871216))) (q (q (w 0x1ed43e087bb0f7e 0x171400484f9001e 0x8c408c805d00ca 0xc7418f888d0b06) (w 0x134c315802d0cc2 0x4c0178471000e 0x2a400a803303fa 0x2ea003c39d0052)) (q (w 0x1eec0c58ab7147a 0x13dc274872b0e72 0x22c0018713117a 0x1c54a82e70cce) (w 0xae40fe80a90052 0x640218015073a 0x400a839d0016 0x3442f82bd089e)))) (w 0x9241d780051266 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h30 h56 h58 h63 h89 h92 h105 h113 h124 h125 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305115 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3960,(R u1 Z6 1),(R u1 Z6 1)⟩,Z881,Z1850,Z2889⟩,⟨⟨Z290,Z4133,Z290,Z290⟩,(R Z1072 u69 69),(R Z2143 u58 58),(R u128 Z3247 128)⟩,⟨Z490,(R (R Z1335 u89 89) u92 92),Z2361,Z3515⟩,⟨Z701,Z1583,(R Z2646 u113 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,(R u101 Z1899 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z364 71),(R Z4161 u63 63),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1129,(R Z2219 u105 105),Z3317⟩,⟨Z529,(R (R Z1391 u89 89) u92 92),(R Z2406 u63 63),Z3574⟩,⟨(R u71 Z745 71),(R (R Z1628 u30 30) u64 64),(R u124 Z2687 124),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4046 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z947,(R u101 Z1939 101),(R u124 (R u121 Z3026 121) 124)⟩,⟨Z440,Z1184,Z2253,Z3372⟩,⟨Z574,(R (R Z1495 u89 89) u125 125),(R u57 Z2497 57),Z3632⟩,⟨Z785,Z1724,(R (R Z2748 u113 113) u125 125),Z3879⟩⟩,⟨⟨⟨Z181,(R Z4095 u56 56),Z181,Z181⟩,Z1002,Z2056,(R u124 (R Z3102 u92 92) 124)⟩,⟨Z467,Z1232,(R u101 Z2311 101),Z3434⟩,⟨(R Z625 u5 5),Z1543,(R Z2589 u113 113),Z3712⟩,⟨(R u1 Z817 1),Z1760,Z2795,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,Z1865,(R u128 Z2905 128)⟩,⟨⟨(R u71 Z320 71),(R Z4139 u63 63),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1097 u30 30),(R Z2167 u105 105),(R u128 (R u124 Z3295 124) 128)⟩,⟨Z499,(R Z1339 u89 89),Z2373,Z3531⟩,⟨Z705,Z1591,Z2657,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4025,(R u65 Z62 65),(R u65 Z62 65)⟩,Z911,(R u37 Z1906 37),(R u124 (R u121 Z2974 121) 124)⟩,⟨(R u71 Z368 71),(R u7 Z1143 7),Z2223,Z3322⟩,⟨Z540,Z1397,Z2427,Z3579⟩,⟨(R u71 Z751 71),(R (R Z1632 u30 30) u64 64),(R u124 Z2691 124),Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4064 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,(R u37 (R u7 Z1973 7) 37),(R u121 Z3036 121)⟩,⟨Z450,Z1196,Z2258,Z3382⟩,⟨Z581,(R (R Z1499 u89 89) u125 125),Z2553,Z3656⟩,⟨Z791,Z1732,Z2762,Z3910⟩⟩,⟨⟨⟨Z185,(R Z4102 u63 63),Z185,Z185⟩,(R Z1018 u92 92),(R u57 Z2070 57),Z3158⟩,⟨Z473,(R u57 Z1244 57),Z2332,Z3443⟩,⟨Z635,Z1553,Z2594,Z3718⟩,⟨(R (R Z859 u89 89) u113 113),Z1773,(R (R Z2830 u56 56) u63 63),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,Z1869,(R u57 Z2921 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4149 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1117,Z2183,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z512,Z1363,Z2378,Z3551⟩,⟨(R u7 Z722 7),Z1597,Z2677,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R u37 Z1913 37),(R u121 Z2980 121)⟩,⟨Z387,(R u71 Z1165 71),Z2228,Z3333⟩,⟨Z549,Z1405,Z2439,Z3612⟩,⟨Z768,(R Z1653 u92 92),(R u37 Z2703 37),Z3866⟩⟩,⟨⟨⟨Z158,Z4072,Z158,Z158⟩,Z969,(R u101 (R u71 Z1999 71) 101),(R u121 Z3040 121)⟩,⟨Z454,Z1210,Z2264,Z3388⟩,⟨(R Z593 u92 92),Z1532,(R Z2562 u58 58),Z3665⟩,⟨Z799,Z1750,Z2773,Z3924⟩⟩,⟨⟨⟨Z189,Z4112,Z189,Z189⟩,Z1023,Z2117,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z479,(R u57 Z1251 57),Z2340,Z3456⟩,⟨Z652,Z1558,Z2616,Z3752⟩,⟨Z868,Z1817,Z2843,Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,Z3997,Z35,Z35⟩,Z903,(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z340 7),Z4156,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1125,Z2194,(R u128 (R u124 Z3307 124) 128)⟩,⟨Z522,Z1384,Z2383,Z3568⟩,⟨(R u71 Z736 71),Z1606,(R u124 Z2682 124),Z3820⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,Z932,(R u101 Z1934 101),(R u57 Z3013 57)⟩,⟨(R u65 Z415 65),(R u71 Z1174 71),Z2236,Z3341⟩,⟨Z569,Z1447,(R Z2461 u64 64),Z3616⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u37 Z2719 37),Z3875⟩⟩,⟨⟨⟨Z162,Z4085,Z162,Z162⟩,Z991,Z2029,(R u124 Z3086 124)⟩,⟨Z459,Z1221,(R u124 Z2268 124),Z3424⟩,⟨(R Z598 u92 92),Z1536,(R Z2567 u58 58),Z3691⟩,⟨Z808,Z1755,Z2786,Z3936⟩⟩,⟨⟨⟨Z264,Z4129,Z264,Z264⟩,Z1054,(R Z2138 u58 58),(R u128 Z3200 128)⟩,⟨Z483,(R Z1312 u58 58),Z2345,Z3508⟩,⟨Z684,(R Z1579 u63 63),(R Z2641 u113 113),Z3759⟩,⟨Z877,Z1831,Z2856,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,Z882,Z1853,(R u128 Z2893 128)⟩,⟨⟨Z293,Z4135,Z293,Z293⟩,Z1077,(R Z2164 u105 105),(R Z3263 u125 125)⟩,⟨Z491,(R (R Z1336 u89 89) u92 92),Z2362,Z3519⟩,⟨Z702,Z1584,Z2647,Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4019,(R u1 Z43 1),(R u1 Z43 1)⟩,Z908,(R u101 Z1901 101),(R u121 Z2930 121)⟩,⟨⟨(R u71 Z365 71),(R Z4163 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1132 7),(R Z2220 u105 105),Z3318⟩,⟨Z531,(R Z1392 u92 92),(R Z2408 u63 63),Z3575⟩,⟨(R u71 Z746 71),(R (R Z1629 u30 30) u64 64),(R u124 Z2688 124),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4048,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z948,(R u101 Z1940 101),(R u124 (R u121 Z3027 121) 124)⟩,⟨Z443,Z1187,(R u124 Z2255 124),Z3373⟩,⟨Z576,(R (R Z1496 u89 89) u125 125),(R u57 Z2499 57),Z3652⟩,⟨Z787,Z1726,Z2753,Z3881⟩⟩,⟨⟨⟨Z182,(R Z4096 u56 56),Z182,Z182⟩,Z1006,Z2059,(R u57 Z3110 57)⟩,⟨Z469,Z1233,(R u101 Z2317 101),Z3436⟩,⟨Z626,Z1544,(R Z2590 u113 113),Z3713⟩,⟨(R u65 Z840 65),Z1761,Z2798,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R u65 Z22 65),(R u65 Z22 65)⟩,Z892,Z1866,Z2908⟩,⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1098 u30 30),(R Z2168 u105 105),(R u128 (R u124 Z3296 124) 128)⟩,⟨Z503,Z1341,Z2374,Z3534⟩,⟨(R u7 Z707 7),Z1592,Z2663,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4026,(R u65 Z63 65),(R u65 Z63 65)⟩,Z912,(R u37 Z1908 37),(R u124 (R u121 Z2975 121) 124)⟩,⟨(R u71 Z369 71),(R u7 Z1148 7),Z2224,Z3323⟩,⟨Z541,Z1399,Z2430,Z3589⟩,⟨Z758,(R u128 Z1641 128),Z2692,Z3853⟩⟩,⟨⟨⟨Z141,Z4066,Z141,Z141⟩,Z961,(R u37 (R u7 Z1974 7) 37),(R u121 Z3037 121)⟩,⟨Z451,Z1199,(R u124 Z2259 124),Z3384⟩,⟨Z583,Z1527,Z2554,Z3658⟩,⟨Z795,Z1734,Z2770,Z3914⟩⟩,⟨⟨⟨Z186,Z4108,Z186,Z186⟩,(R Z1020 u92 92),(R u57 Z2074 57),Z3166⟩,⟨Z476,(R u57 Z1245 57),Z2333,Z3446⟩,⟨Z637,Z1554,Z2595,Z3721⟩,⟨Z864,Z1799,Z2833,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,Z899,Z1870,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z337 7),(R Z4152 u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1121,Z2189,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z514,Z1364,Z2379,Z3563⟩,⟨(R u7 Z723 7),Z1598,(R u124 Z2678 124),Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4032,(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,(R u37 Z1915 37),(R u121 Z2981 121)⟩,⟨(R u1 Z389 1),(R u71 Z1169 71),Z2230,Z3335⟩,⟨Z557,Z1406,(R Z2456 u64 64),Z3613⟩,⟨Z770,(R u37 (R u1 Z1666 1) 37),(R u37 Z2708 37),Z3868⟩⟩,⟨⟨⟨Z159,(R Z4075 u56 56),Z159,Z159⟩,Z970,(R u101 (R u71 Z2000 71) 101),(R u121 Z3041 121)⟩,⟨Z455,Z1212,(R u124 Z2265 124),Z3390⟩,⟨(R Z595 u92 92),Z1533,(R Z2563 u58 58),Z3668⟩,⟨Z801,Z1752,(R Z2776 u56 56),Z3926⟩⟩,⟨⟨⟨Z190,(R Z4113 u63 63),Z190,Z190⟩,Z1028,Z2126,(R (R Z3183 u30 30) u58 58)⟩,⟨Z480,Z1288,Z2341,Z3458⟩,⟨(R Z675 u30 30),Z1559,Z2618,Z3756⟩,⟨Z869,Z1818,Z2850,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3998 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,Z904,(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z341 7),(R Z4157 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1126,Z2195,(R u128 (R u124 Z3308 124) 128)⟩,⟨Z523,(R (R Z1388 u89 89) u92 92),Z2386,Z3569⟩,⟨(R u71 Z739 71),Z1614,Z2683,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,(R u101 Z1936 101),(R u57 Z3014 57)⟩,⟨(R u65 Z418 65),(R u71 Z1175 71),Z2238,Z3351⟩,⟨Z570,(R Z1469 u30 30),(R u128 Z2481 128),Z3618⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101),Z3876⟩⟩,⟨⟨⟨Z163,Z4086,Z163,Z163⟩,Z992,(R Z2034 u56 56),(R u128 (R u124 Z3089 124) 128)⟩,⟨Z460,Z1222,(R u124 Z2269 124),Z3430⟩,⟨Z599,Z1537,Z2583,Z3707⟩,⟨Z810,Z1756,Z2788,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4130 u63 63),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1058,(R Z2140 u58 58),Z3204⟩,⟨Z484,(R (R Z1313 u30 30) u58 58),Z2346,Z3509⟩,⟨Z685,Z1580,(R Z2642 u113 113),Z3760⟩,⟨Z878,Z1839,Z2857,(R Z3956 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3979 u63 63),(R u1 Z17 1),(R u1 Z17 1)⟩,Z884,Z1854,(R u128 Z2894 128)⟩,⟨⟨(R u7 Z304 7),(R Z4136 u56 56),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1089,(R Z2165 u105 105),(R u128 (R u124 Z3291 124) 128)⟩,⟨Z493,(R (R Z1337 u89 89) u92 92),Z2368,Z3521⟩,⟨Z703,Z1585,Z2650,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4021,(R u1 Z44 1),(R u1 Z44 1)⟩,Z909,(R u101 (R Z1904 u69 69) 101),(R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u125 125)⟩,⟨⟨(R u71 Z366 71),(R (R Z4164 u56 56) u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1135 7),Z2221,Z3319⟩,⟨Z535,Z1395,Z2415,Z3577⟩,⟨(R u71 Z748 71),(R (R Z1630 u30 30) u64 64),Z2689,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4049 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z950,Z1957,(R u124 (R u121 Z3028 121) 124)⟩,⟨Z446,Z1193,Z2256,Z3375⟩,⟨Z577,(R Z1497 u125 125),(R u57 Z2503 57),Z3653⟩,⟨Z788,Z1728,Z2758,Z3896⟩⟩,⟨⟨⟨Z183,Z4100,Z183,Z183⟩,Z1008,Z2061,(R u57 Z3111 57)⟩,⟨Z470,(R u57 Z1239 57),Z2329,Z3437⟩,⟨Z628,Z1545,(R Z2591 u113 113),Z3715⟩,⟨(R u65 Z843 65),Z1762,Z2799,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3987,(R u65 Z23 65),(R u65 Z23 65)⟩,Z894,Z1867,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z330 71),(R Z4143 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1102 u30 30),Z2170,(R u128 (R u124 Z3297 124) 128)⟩,⟨Z506,Z1349,Z2375,Z3545⟩,⟨(R u7 Z713 7),Z1594,Z2674,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,Z914,(R u37 Z1909 37),(R u124 (R u121 Z2976 121) 124)⟩,⟨(R u71 Z370 71),(R u71 Z1161 71),Z2225,Z3327⟩,⟨Z545,Z1400,Z2432,Z3609⟩,⟨Z764,(R u128 Z1647 128),(R u124 Z2693 124),Z3854⟩⟩,⟨⟨⟨Z155,Z4070,Z155,Z155⟩,Z964,(R u101 (R u71 Z1988 71) 101),(R u121 Z3038 121)⟩,⟨Z452,(R Z1205 u56 56),(R u124 Z2261 124),Z3385⟩,⟨Z587,Z1528,Z2557,Z3661⟩,⟨Z797,Z1735,Z2771,Z3920⟩⟩,⟨⟨⟨Z187,Z4109,Z187,Z187⟩,(R Z1021 u92 92),(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64)⟩,⟨Z477,(R u57 Z1248 57),Z2335,Z3452⟩,⟨Z644,Z1555,Z2597,Z3722⟩,⟨Z865,Z1813,Z2837,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3993,(R u65 Z33 65),(R u65 Z33 65)⟩,Z901,(R u37 Z1874 37),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z338 7),Z4153,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1123,Z2191,(R u128 Z3304 128)⟩,⟨Z515,Z1365,Z2381,Z3564⟩,⟨(R u7 Z725 7),Z1603,Z2680,Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4033 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,(R u101 Z1932 101),(R u121 Z2982 121)⟩,⟨(R u1 Z392 1),(R u71 Z1171 71),Z2232,Z3337⟩,⟨Z567,Z1408,(R Z2458 u64 64),Z3614⟩,⟨Z771,(R u37 (R u1 Z1677 1) 37),(R u37 Z2710 37),Z3873⟩⟩,⟨⟨⟨Z160,Z4077,Z160,Z160⟩,Z971,Z2011,(R u128 (R u124 Z3083 124) 128)⟩,⟨Z456,Z1215,(R u124 Z2266 124),Z3412⟩,⟨(R Z596 u92 92),Z1534,(R Z2565 u58 58),Z3670⟩,⟨Z802,Z1753,Z2780,(R Z3931 u56 56)⟩⟩,⟨⟨⟨Z192,(R Z4124 u56 56),Z192,Z192⟩,(R Z1049 u5 5),Z2132,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z481,(R (R Z1310 u30 30) u58 58),Z2342,Z3488⟩,⟨(R Z676 u30 30),Z1564,Z2619,Z3757⟩,⟨Z873,Z1819,Z2853,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4013 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,Z905,(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z342 7),(R Z4158 u56 56),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1127,(R Z2217 u105 105),(R u128 (R u124 Z3309 124) 128)⟩,⟨Z525,(R (R Z1389 u89 89) u92 92),Z2389,Z3570⟩,⟨(R u71 Z740 71),Z1623,(R u124 Z2684 124),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z938,(R u101 Z1937 101),(R u57 Z3015 57)⟩,⟨(R u65 Z424 65),Z1177,Z2241,Z3353⟩,⟨Z571,(R Z1470 u30 30),(R u57 Z2490 57),Z3619⟩,⟨Z777,Z1712,(R u101 Z2736 101),Z3877⟩⟩,⟨⟨⟨Z164,Z4088,Z164,Z164⟩,Z994,Z2054,(R u128 (R u124 Z3090 124) 128)⟩,⟨Z461,Z1224,(R u37 Z2281 37),Z3432⟩,⟨Z602,Z1538,Z2586,Z3708⟩,⟨Z811,Z1757,Z2790,(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4131 u63 63),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1064,(R Z2141 u58 58),(R Z3209 u125 125)⟩,⟨Z485,(R (R Z1314 u30 30) u58 58),Z2348,Z3510⟩,⟨Z694,Z1581,(R Z2644 u113 113),Z3762⟩,⟨Z879,Z1842,Z2858,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3981,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z887,Z1864,(R u128 Z2900 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4138,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1092,(R Z2166 u105 105),(R u128 Z3292 128)⟩,⟨Z497,(R (R Z1338 u89 89) u92 92),Z2372,Z3528⟩,⟨Z704,Z1590,Z2651,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,Z910,Z1905,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u71 Z367 71),(R Z4167 u63 63),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1137 7),(R Z2222 u105 105),Z3321⟩,⟨Z538,Z1396,Z2420,Z3578⟩,⟨(R u71 Z749 71),(R Z1631 u64 64),(R u124 Z2690 124),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4061 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z952,(R u37 (R u7 Z1962 7) 37),(R u124 (R u121 Z3029 121) 124)⟩,⟨Z447,Z1194,(R u124 Z2257 124),Z3380⟩,⟨Z579,(R (R Z1498 u89 89) u125 125),Z2541,Z3654⟩,⟨Z790,Z1729,Z2760,Z3904⟩⟩,⟨⟨⟨Z184,(R Z4101 u63 63),Z184,Z184⟩,(R Z1017 u92 92),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨Z472,(R u57 Z1242 57),Z2330,Z3439⟩,⟨Z631,Z1552,Z2593,Z3716⟩,⟨(R u65 Z849 65),Z1763,Z2803,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z895,Z1868,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z331 71),(R Z4146 u63 63),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1115,Z2179,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z509,Z1358,Z2376,Z3547⟩,⟨(R u7 Z719 7),Z1595,(R u124 Z2675 124),Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,Z916,(R u37 Z1911 37),(R u121 Z2979 121)⟩,⟨Z386,(R u71 Z1163 71),Z2227,Z3328⟩,⟨Z546,Z1402,Z2435,Z3610⟩,⟨Z765,(R u128 Z1648 128),Z2700,Z3861⟩⟩,⟨⟨⟨Z156,Z4071,Z156,Z156⟩,Z966,(R u101 (R u71 Z1997 71) 101),(R u121 Z3039 121)⟩,⟨Z453,Z1209,(R u124 Z2263 124),Z3386⟩,⟨Z590,Z1531,Z2560,Z3663⟩,⟨Z798,Z1749,Z2772,Z3922⟩⟩,⟨⟨⟨Z188,(R Z4110 u56 56),Z188,Z188⟩,(R Z1022 u92 92),(R u57 Z2080 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z478,(R u57 Z1250 57),Z2339,Z3455⟩,⟨(R Z647 u69 69),Z1556,Z2615,Z3724⟩,⟨Z866,Z1814,Z2839,Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3995 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z339 7),(R Z4154 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1124,Z2193,(R u128 Z3305 128)⟩,⟨Z520,Z1366,Z2382,Z3566⟩,⟨(R u71 Z733 71),Z1604,(R u124 Z2681 124),Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4035,(R u65 Z71 65),(R u65 Z71 65)⟩,Z926,(R u101 Z1933 101),Z2999⟩,⟨(R u1 Z398 1),(R u71 Z1172 71),Z2234,Z3339⟩,⟨Z568,Z1411,(R Z2460 u64 64),Z3615⟩,⟨Z774,(R u37 (R u1 Z1678 1) 37),(R u37 Z2714 37),Z3874⟩⟩,⟨⟨⟨Z161,(R Z4078 u63 63),Z161,Z161⟩,Z973,Z2022,(R u128 (R u124 Z3084 124) 128)⟩,⟨Z457,Z1220,Z2267,Z3417⟩,⟨(R Z597 u92 92),Z1535,(R Z2566 u58 58),Z3689⟩,⟨Z807,Z1754,Z2783,(R Z3932 u56 56)⟩⟩,⟨⟨⟨Z261,(R Z4125 u56 56),Z261,Z261⟩,Z1051,Z2135,(R u128 Z3199 128)⟩,⟨Z482,(R (R Z1311 u30 30) u58 58),Z2343,Z3505⟩,⟨(R Z678 u30 30),(R Z1577 u63 63),Z2620,Z3758⟩,⟨Z875,Z1830,Z2855,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4016 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z344 7),Z4160,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1128,(R Z2218 u105 105),(R u128 Z3314 128)⟩,⟨Z526,(R (R Z1390 u89 89) u92 92),Z2395,Z3572⟩,⟨(R u71 Z742 71),(R Z1627 u30 30),Z2686,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z945,(R u101 Z1938 101),(R (R Z3024 u60 60) u63 63)⟩,⟨(R (R Z436 u89 89) u105 105),Z1182,(R u124 Z2252 124),Z3357⟩,⟨Z572,(R Z1494 u89 89),(R u57 Z2493 57),Z3620⟩,⟨Z778,Z1723,(R u101 Z2742 101),Z3878⟩⟩,⟨⟨⟨Z178,Z4090,Z178,Z178⟩,Z996,Z2055,(R u128 (R u124 Z3095 124) 128)⟩,⟨Z462,Z1227,(R u101 Z2304 101),Z3433⟩,⟨Z605,Z1539,(R Z2588 u113 113),Z3710⟩,⟨(R u1 Z814 1),Z1758,Z2792,Z3940⟩⟩,⟨⟨⟨Z287,Z4132,Z287,Z287⟩,Z1067,(R Z2142 u58 58),(R u128 Z3246 128)⟩,⟨Z486,Z1331,Z2349,Z3512⟩,⟨Z699,Z1582,Z2645,Z3763⟩,⟨Z880,Z1843,(R u128 Z2887 128),(R Z3959 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
