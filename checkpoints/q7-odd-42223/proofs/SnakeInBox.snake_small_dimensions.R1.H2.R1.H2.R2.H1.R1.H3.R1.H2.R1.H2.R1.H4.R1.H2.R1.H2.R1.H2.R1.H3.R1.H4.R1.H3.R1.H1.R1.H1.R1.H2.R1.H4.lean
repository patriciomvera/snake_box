import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1661853 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12819325111) (lf 974899) (lf 141839281831940)) (node (lf 6641530511650192507012) (lf 1712209) (lf 1139548161054703836) (lf 6641530511650192507012)) (node (lf 12013838499) (lf 119311441666201) (lf 3342661) (lf 12013838499)) (node (lf 1387141674136125460) (lf 15772459235) (lf 139650460008506) (lf 1387141674136125460))) (node (node (lf 1188989885118226436) (lf 46734143692805) (lf 2056419) (lf 1188989885118226436)) (node (lf 10330573015638421454868) (lf 12544182333624451366932) (lf 211114689265760) (lf 10330573015638421454868)) (node (lf 1368103) (lf 53332555767837) (lf 3277149) (lf 1368103)) (node (lf 11437512780695877238806) (lf 9003074083391570215076) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 10134659219) (lf 1630279) (lf 974951) (lf 10134659219)) (node (lf 121508719730843) (lf 103367511432038939215151126) (lf 3211535) (lf 121508719730843)) (node (lf 15637880997) (lf 139103053717709) (lf 3285391) (lf 15637880997)) (node (lf 1531963) (lf 1908841) (lf 1531963) (lf 1531963))) (node (node (lf 83418980732527781374738436) (lf 1794253) (lf 2056315) (lf 83418980732527781374738436)) (node (lf 1827007) (lf 48934106505241) (lf 3375413) (lf 1827007)) (node (lf 3557187603) (lf 106389051217826615441096736) (lf 3441021) (lf 3557187603)) (node (lf 8389107765) (lf 8389501035) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 10872832132) (lf 17114325175) (lf 811059) (lf 10872832132)) (node (lf 47832447000599) (lf 5839167571) (lf 9335178535360133824700) (lf 47832447000599)) (node (lf 1351717) (lf 123709622395033) (lf 3244363) (lf 1351717)) (node (lf 103915996995733) (lf 15772442787) (lf 1736788) (lf 103915996995733))) (node (node (lf 13490135177) (lf 11953940561512800755716) (lf 1859763) (lf 13490135177)) (node (lf 7969822190145161576596) (lf 121510599237829) (lf 3252619) (lf 7969822190145161576596)) (node (lf 1324114368627269666) (lf 105181121531399715726917660) (lf 3293535) (lf 1324114368627269666)) (node (lf 9076626847213796245654) (lf 61029942616103) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 12013723795) (lf 14362935495) (lf 8523800631) (lf 12013723795)) (node (lf 8117414157133615939732) (lf 8191327264458147414166) (lf 3326223) (lf 8117414157133615939732)) (node (lf 3959775267) (lf 9298154428528259072156) (lf 3252619) (lf 3959775267)) (node (lf 9224227824150620029098) (lf 7047258185) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 99516339626131) (lf 1679437) (lf 8255135803) (lf 99516339626131)) (node (lf 53328528777241) (lf 53332287332377) (lf 3506485) (lf 53328528777241)) (node (lf 12282405043) (lf 123709890896033) (lf 3342721) (lf 12282405043)) (node (lf 16980091067) (lf 139104127590605) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 13221568645) (lf 17114325175) (lf 2056437) (lf 13221568645)) (node (lf 118207768879251) (lf 14698586323) (lf 1148555360443678942) (lf 118207768879251)) (node (lf 12148056227) (lf 14967087323) (lf 3391829) (lf 12148056227)) (node (lf 9002857885867424759956) (lf 13134568226422340206660) (lf 1835104) (lf 9002857885867424759956))) (node (node (lf 5167620109) (lf 125908377215173) (lf 16980549845) (lf 5167620109)) (node (lf 1269787) (lf 9003002018649834406084) (lf 3350935) (lf 1269787)) (node (lf 1368229) (lf 139103053766869) (lf 3228003) (lf 1368229)) (node (lf 12416639157) (lf 108203214782563847118798886) (lf 12416639157) (lf 12416639157))) (node (node (lf 46732801122323) (lf 57729259986953) (lf 17114783975) (lf 46732801122323)) (node (lf 1319063) (lf 9076798001593970114710) (lf 3293463) (lf 1319063)) (node (lf 15704998059) (lf 140202833862871) (lf 3449251) (lf 15704998059)) (node (lf 9224227823600260169882) (lf 1925227) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 99516339658901) (lf 15906513101) (lf 16980598971) (lf 99516339658901)) (node (lf 1843361) (lf 6510288969) (lf 3506487) (lf 1843361)) (node (lf 12550856883) (lf 1013431976446263456) (lf 1277980) (lf 12550856883)) (node (lf 16980091061) (lf 138554371768524) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 13221666949) (lf 1548449) (lf 2056439) (lf 13221666949)) (node (lf 118209782145171) (lf 46734814781461) (lf 1148553160883421374) (lf 118209782145171)) (node (lf 15369412773) (lf 53332555817045) (lf 3539285) (lf 15369412773)) (node (lf 1499191) (lf 9003074085041039229124) (lf 139653412798566) (lf 1499191))) (node (node (lf 2214731785) (lf 125907840311429) (lf 16443416757) (lf 2214731785)) (node (lf 102814874558611) (lf 9003002017000365523092) (lf 3547567) (lf 102814874558611)) (node (lf 1368201) (lf 123709890928797) (lf 3359079) (lf 1368201)) (node (lf 1515701) (lf 8781695141208057757862) (lf 1515701) (lf 1515701))) (node (node (lf 46732801155093) (lf 119310502125705) (lf 16577781943) (lf 46732801155093)) (node (lf 1564827) (lf 5973401685) (lf 3490077) (lf 1564827)) (node (lf 1466419) (lf 17114587355) (lf 3187075) (lf 1466419)) (node (lf 68723570860085) (lf 16846282987) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 117110136316053) (lf 13758931085) (lf 16846250171) (lf 117110136316053)) (node (lf 15100813465) (lf 119311441764553) (lf 3522875) (lf 15100813465)) (node (lf 12550824083) (lf 7181475939) (lf 1490998) (lf 12550824083)) (node (lf 1564735) (lf 16040935654) (lf 1564735) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 1564859) (lf 1007715) (lf 1204357)) (node (lf 7822122132367603810436) (lf 123709085556937) (lf 1139548161054703804) (lf 7822122132367603810436)) (node (lf 11476983971) (lf 123709622493385) (lf 3342663) (lf 11476983971)) (node (lf 1387137825643986964) (lf 15369789603) (lf 116561655005256) (lf 1387137825643986964))) (node (node (lf 10268778629) (lf 55531042086981) (lf 2056403) (lf 10268778629)) (node (lf 10330573011789929414664) (lf 12544200349672429617172) (lf 3162371) (lf 10330573011789929414664)) (node (lf 30239724199971) (lf 68725718556749) (lf 3211615) (lf 30239724199971)) (node (lf 7010591510958326464662) (lf 9003074085041038983332) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 10403094675) (lf 56630687899719) (lf 974935) (lf 10403094675)) (node (lf 121508719763613) (lf 103367511405016791359471638) (lf 3244303) (lf 121508719763613)) (node (lf 1908921) (lf 139103053717661) (lf 3482023) (lf 1908921)) (node (lf 94905178124558541550665770) (lf 7047274597) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 86321931657363) (lf 1925325) (lf 8389615675) (lf 86321931657363)) (node (lf 999903581619568790) (lf 5973401625) (lf 3391797) (lf 999903581619568790)) (node (lf 3959873587) (lf 123710025212121) (lf 3359103) (lf 3959873587)) (node (lf 68723570810909) (lf 8389501029) (lf 68723570810909) (lf 68723570810909)))) (node (node (node (lf 2483101701) (lf 2089151) (lf 679987) (lf 2483101701)) (node (lf 1252047977019793426) (lf 6107603027) (lf 1139544861982818492) (lf 1252047977019793426)) (node (lf 3557072931) (lf 6376104027) (lf 3260747) (lf 3557072931)) (node (lf 103915996881045) (lf 1876069) (lf 126458199326806) (lf 103915996881045))) (node (node (lf 109961364447364) (lf 11953940565911115702276) (lf 1728691) (lf 109961364447364)) (node (lf 7969822186296669536392) (lf 121510599237781) (lf 3285391) (lf 7969822186296669536392)) (node (lf 15503515811) (lf 123709890978005) (lf 3318163) (lf 15503515811)) (node (lf 9076653869361651826838) (lf 57731273252903) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 1220629) (lf 15436677319) (lf 7986798679) (lf 1220629)) (node (lf 8117414157133615939724) (lf 9076798002144061571222) (lf 3358995) (lf 8117414157133615939724)) (node (lf 7181131819) (lf 1826911) (lf 3375481) (lf 7181131819)) (node (lf 9224227824150620029082) (lf 15638257893) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 117108525670547) (lf 6241755205) (lf 17114833147) (lf 117108525670547)) (node (lf 1297089471455658000) (lf 5973385289) (lf 3522869) (lf 1297089471455658000)) (node (lf 12550840499) (lf 1013431976714764496) (lf 109961363914776) (lf 12550840499)) (node (lf 139100906021045) (lf 138554371817700) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 10000375941) (lf 12819341497) (lf 2007267) (lf 10000375941)) (node (lf 12282175639) (lf 14295916691) (lf 1148555360443678910) (lf 12282175639)) (node (lf 15369281699) (lf 16846135515) (lf 3424597) (lf 15369281699)) (node (lf 9002839869819446395028) (lf 13134568226422340206628) (lf 1867876) (lf 9002839869819446395028))) (node (node (lf 13691363460) (lf 117111478853765) (lf 16980549813) (lf 13691363460)) (node (lf 32437539397651) (lf 8117540287063797563540) (lf 3416479) (lf 32437539397651)) (node (lf 12416508069) (lf 139103053766813) (lf 3391845) (lf 12416508069)) (node (lf 1515703) (lf 108203214755541699262988326) (lf 1515703) (lf 1515703))) (node (node (lf 29139004497941) (lf 57729259970569) (lf 17114783959) (lf 29139004497941)) (node (lf 1564833) (lf 1777753) (lf 3408153) (lf 1564833)) (node (lf 7315218469) (lf 15101321431) (lf 3473785) (lf 7315218469)) (node (lf 1548349) (lf 7181459499) (lf 1548349) (lf 1548349))) (node (node (lf 117108525703317) (lf 14027432077) (lf 17114816747) (lf 117108525703317)) (node (lf 10805813401) (lf 6510288921) (lf 3522871) (lf 10805813401)) (node (lf 12282388643) (lf 1013430876934635680) (lf 1474612) (lf 12282388643)) (node (lf 16980091037) (lf 1957999) (lf 16980091037) (lf 16980091037)))) (node (node (node (lf 13221798021) (lf 104466222612640) (lf 2023651) (lf 13221798021)) (node (lf 14429905047) (lf 51132995510293) (lf 1040509) (lf 14429905047)) (node (lf 15369281669) (lf 68725718605909) (lf 3359063) (lf 15369281669)) (node (lf 34638307581975) (lf 9003074085041039229092) (lf 2064508) (lf 34638307581975))) (node (node (lf 5435957257) (lf 125908377182341) (lf 1135041811574325428) (lf 5435957257)) (node (lf 1286173) (lf 9003002018649834291348) (lf 3178761) (lf 1286173)) (node (lf 1908903) (lf 139103322218701) (lf 3408231) (lf 1908903)) (node (lf 12416622745) (lf 9076843046387410583718) (lf 12416622745) (lf 12416622745))) (node (node (lf 29139004465157) (lf 8560262138234951729288) (lf 16577650871) (lf 29139004465157)) (node (lf 1826971) (lf 48934106603545) (lf 3178785) (lf 1826971)) (node (lf 3691421747) (lf 17114587351) (lf 3219847) (lf 3691421747)) (node (lf 4094124061) (lf 16040943787) (lf 4094124061) (lf 4094124061))) (node (node (lf 99516339626117) (lf 15906611405) (lf 2072701) (lf 99516339626117)) (node (lf 2617548835) (lf 119311441764505) (lf 3277119) (lf 2617548835)) (node (lf 6863008549520194945170) (lf 6778806307) (lf 109963645616186) (lf 6863008549520194945170)) (node (lf 34638576148527) (lf 17047609578) (lf 34638576148527) (lf 34638576148527))))) (node (node (node (node (lf 1335429) (lf 17114325179) (lf 1007699) (lf 1335429)) (node (lf 1237015) (lf 14027423944) (lf 1139548161054572732) (lf 1237015)) (node (lf 12013854883) (lf 123709622493337) (lf 3490121) (lf 12013854883)) (node (lf 11363464594523139899412) (lf 15772475619) (lf 1638472) (lf 11363464594523139899412))) (node (node (lf 110511187370117) (lf 46734412128261) (lf 2056371) (lf 110511187370117)) (node (lf 10330573015638421438472) (lf 119311307530437) (lf 3195139) (lf 10330573015638421438472)) (node (lf 56628540137507) (lf 51132995575837) (lf 3244383) (lf 56628540137507)) (node (lf 9076653869361651925158) (lf 1892455) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 12013707411) (lf 179227241021511) (lf 974903) (lf 12013707411)) (node (lf 121508719730837) (lf 103367511432038939215052822) (lf 3260687) (lf 121508719730837)) (node (lf 1908873) (lf 139103053652125) (lf 3359091) (lf 1908873)) (node (lf 94905178124558541550665754) (lf 57731273498697) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 99516071190675) (lf 1925339) (lf 8523833403) (lf 99516071190675)) (node (lf 1318945) (lf 53332287332425) (lf 3424565) (lf 1318945)) (node (lf 3691405331) (lf 123710025212113) (lf 3383707) (lf 3691405331)) (node (lf 12685107381) (lf 8389501005) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 4630585349) (lf 140200551866551) (lf 13651140118577370775602) (lf 4630585349)) (node (lf 1252047979033059346) (lf 5704933395) (lf 2089087) (lf 1252047979033059346)) (node (lf 3557072901) (lf 6376087579) (lf 3342667) (lf 3557072901)) (node (lf 6936804533563976614036) (lf 57731139264581) (lf 1753174) (lf 6936804533563976614036))) (node (node (lf 1946296333) (lf 117111747322053) (lf 9224480056518695862450) (lf 1946296333)) (node (lf 7969822190145161576584) (lf 119311307415701) (lf 3318163) (lf 7969822190145161576584)) (node (lf 15503646887) (lf 139103322218715) (lf 3408225) (lf 15503646887)) (node (lf 9076653868811560468630) (lf 56631493189671) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 46730922074131) (lf 15436792007) (lf 7986798647) (lf 46730922074131)) (node (lf 8117414157133615890572) (lf 9076770979996205891734) (lf 3178773) (lf 8117414157133615890572)) (node (lf 12483649698) (lf 1576312652513886294) (lf 3408249) (lf 12483649698)) (node (lf 9224227824150619963546) (lf 15638257865) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 117110136283283) (lf 14027432133) (lf 16980599019) (lf 117110136283283)) (node (lf 1319069) (lf 48933972287513) (lf 3359031) (lf 1319069)) (node (lf 12148170915) (lf 1013431976714764448) (lf 116558433779736) (lf 12148170915)) (node (lf 139100906021021) (lf 130307833233612) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 13221601413) (lf 1564861) (lf 2007251) (lf 13221601413)) (node (lf 14429659287) (lf 14430134419) (lf 1148555360443547838) (lf 14429659287)) (node (lf 125906229436579) (lf 14832853147) (lf 3473749) (lf 125906229436579)) (node (lf 9002857884217955877012) (lf 13134550210374361710628) (lf 1884262) (lf 9002857884217955877012))) (node (node (lf 18119770128) (lf 125907571875973) (lf 16443547861) (lf 18119770128)) (node (lf 50031738724379) (lf 9003002018649834406036) (lf 3449251) (lf 50031738724379)) (node (lf 15637733541) (lf 123709890928845) (lf 3424613) (lf 15637733541)) (node (lf 12416639129) (lf 9076870068535266394310) (lf 12416639129) (lf 12416639129))) (node (node (lf 46731190542357) (lf 99135754527527676485877828) (lf 17114783927) (lf 46731190542357)) (node (lf 1826977) (lf 53332287348821) (lf 3490073) (lf 1826977)) (node (lf 3154468903) (lf 17114603743) (lf 3506553) (lf 3154468903)) (node (lf 4094124085) (lf 16040960235) (lf 4094124085) (lf 4094124085))) (node (node (lf 99516071190661) (lf 14832738501) (lf 17114816731) (lf 99516071190661)) (node (lf 123705863938201) (lf 5973286937) (lf 3359035) (lf 123705863938201)) (node (lf 12282388627) (lf 1859683) (lf 102266795671606) (lf 12282388627)) (node (lf 139100905971869) (lf 1648378493627318318) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1122313) (lf 1613893) (lf 2023635) (lf 1122313)) (node (lf 963870386017198226) (lf 12544200349672429731908) (lf 1040481) (lf 963870386017198226)) (node (lf 125906229436549) (lf 51133398294557) (lf 3490135) (lf 125906229436549)) (node (lf 11437512784544503578662) (lf 8707908163813707907236) (lf 2080894) (lf 11437512784544503578662))) (node (node (lf 1812111379) (lf 954875284611965060) (lf 2023543) (lf 1812111379)) (node (lf 85837127663781805736230924) (lf 1761367) (lf 3211529) (lf 85837127663781805736230924)) (node (lf 1515685) (lf 123709890863261) (lf 3457383) (lf 1515685)) (node (lf 12416622745) (lf 9076870068535266164902) (lf 12416622745) (lf 12416622745))) (node (node (lf 46732801187861) (lf 8560262142083443753096) (lf 860249) (lf 46732801187861)) (node (lf 1564823) (lf 6510288983) (lf 3309863) (lf 1564823)) (node (lf 3959857203) (lf 1843297) (lf 3391869) (lf 3959857203)) (node (lf 8389107771) (lf 9224444023324234498218) (lf 8389107771) (lf 8389107771))) (node (node (lf 117110136348821) (lf 14832738445) (lf 14020088513050138345532) (lf 117110136348821)) (node (lf 2886000675) (lf 123709622509769) (lf 3547567) (lf 2886000675)) (node (lf 1482805) (lf 13060772241828668530722) (lf 116560715481146) (lf 1482805)) (node (lf 69823216705591) (lf 974947) (lf 69823216705591) (lf 69823216705591))))) (node (node (node (node (lf 1335443) (lf 1564855) (lf 811091) (lf 1335443)) (node (lf 30238247673875) (lf 1728595) (lf 1139548160517701820) (lf 30238247673875)) (node (lf 8338730055520019054755) (lf 119311307448473) (lf 3195211) (lf 8338730055520019054755)) (node (lf 1387141674136010772) (lf 15504007331) (lf 139651399532616) (lf 1387141674136010772))) (node (node (lf 13490004101) (lf 55531042021381) (lf 1859795) (lf 13490004101)) (node (lf 6789122479188201341064) (lf 121510330785941) (lf 3227907) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 68725718556701) (lf 3277151) (lf 56628540203047)) (node (lf 9076653869361651925142) (lf 57731273482311) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 10403111059) (lf 127008023060679) (lf 8523800679) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 9076798002144061571270) (lf 3293455) (lf 6936696433977169445004)) (node (lf 1044936279761125512) (lf 8265136760400524181660) (lf 3539315) (lf 1044936279761125512)) (node (lf 7010609527555859234970) (lf 7047274569) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 117108257235091) (lf 15705260236) (lf 8255266875) (lf 117108257235091)) (node (lf 18143888220177) (lf 6510288981) (lf 3473717) (lf 18143888220177)) (node (lf 3959840803) (lf 123709890961617) (lf 3277185) (lf 3959840803)) (node (lf 12685107357) (lf 139104127639781) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 10000343173) (lf 17114325179) (lf 2023669) (lf 10000343173)) (node (lf 10268893331) (lf 14430150867) (lf 115457101795695841518534718) (lf 10268893331)) (node (lf 6778429477) (lf 104576584825608357357961242) (lf 3375445) (lf 6778429477)) (node (lf 9002857885867424759972) (lf 59930430971973) (lf 126458870415456) (lf 9002857885867424759972))) (node (node (lf 1946263557) (lf 125907840344261) (lf 16980549861) (lf 1946263557)) (node (lf 7969822190145161560200) (lf 121510330671253) (lf 3326211) (lf 7969822190145161560200)) (node (lf 126456052375714) (lf 123709890977949) (lf 3514795) (lf 126456052375714)) (node (lf 12416639157) (lf 108203214782563847118798918) (lf 12416639157) (lf 12416639157))) (node (node (lf 29139004465171) (lf 1646665) (lf 7986667575) (lf 29139004465171)) (node (lf 1319067) (lf 9076798002144061472918) (lf 3227927) (lf 1319067)) (node (lf 15704875170) (lf 1576329145188302934) (lf 3424633) (lf 15704875170)) (node (lf 9224218816401005428890) (lf 15638241481) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 86321931657349) (lf 14832771277) (lf 16980599003) (lf 86321931657349)) (node (lf 1319065) (lf 5973385241) (lf 3408183) (lf 1319065)) (node (lf 12148170899) (lf 1013431976714698912) (lf 1245208) (lf 12148170899)) (node (lf 12685058205) (lf 138554371817676) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 11074183301) (lf 1564857) (lf 2007219) (lf 11074183301)) (node (lf 118209782161559) (lf 1744981) (lf 1148555359906676926) (lf 118209782161559)) (node (lf 12148056197) (lf 1810525) (lf 3490133) (lf 12148056197)) (node (lf 9002857885867424645268) (lf 13134568226422339960868) (lf 138553901154406) (lf 9002857885867424645268))) (node (node (lf 1140957193) (lf 125908377247941) (lf 16443547829) (lf 1140957193)) (node (lf 12550643867) (lf 9002984002601856041108) (lf 3514795) (lf 12550643867)) (node (lf 1515687) (lf 139103322218709) (lf 3457381) (lf 1515687)) (node (lf 12416639129) (lf 9076870068535266394278) (lf 12416639129) (lf 12416639129))) (node (node (lf 46730922074117) (lf 99135754527523827993837576) (lf 16577781975) (lf 46730922074117)) (node (lf 1269911) (lf 48934106603593) (lf 3522841) (lf 1269911)) (node (lf 4228243495) (lf 140202699612375) (lf 3539321) (lf 4228243495)) (node (lf 33539064504349) (lf 15906726059) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 117108257235077) (lf 15906480325) (lf 17114816699) (lf 117108257235077)) (node (lf 15100813469) (lf 123709622509781) (lf 3391803) (lf 15100813469)) (node (lf 12550824099) (lf 6913040483) (lf 126456051843126) (lf 12550824099)) (node (lf 1135011022429913244) (lf 140203773485287) (lf 1135011022429913244) (lf 1135011022429913244)))) (node (node (node (lf 1188963496839159812) (lf 55531042054213) (lf 2023603) (lf 1188963496839159812)) (node (lf 1253401) (lf 12544200349672429731860) (lf 1024097) (lf 1253401)) (node (lf 1026919682161262724) (lf 53332555767885) (lf 3359067) (lf 1026919682161262724)) (node (lf 11437512784544503578646) (lf 9003056068993060733092) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 82814444134824463330082835) (lf 1026932878649892996) (lf 1040503) (lf 82814444134824463330082835)) (node (lf 103914386186389) (lf 52232641470487) (lf 3162383) (lf 103914386186389)) (node (lf 1351817) (lf 139103322218653) (lf 3211631) (lf 1351817)) (node (lf 1515673) (lf 9076870067985174806694) (lf 1515673) (lf 1515673))) (node (node (lf 46732801122309) (lf 181426532859980) (lf 206716105719896) (lf 46732801122309)) (node (lf 1826967) (lf 5973401673) (lf 3326247) (lf 1826967)) (node (lf 3557187619) (lf 53332690051105) (lf 3416479) (lf 3557187619)) (node (lf 4094074909) (lf 1941613) (lf 4094074909) (lf 4094074909))) (node (node (lf 117110136283269) (lf 15906480269) (lf 139104664527069) (lf 117110136283269)) (node (lf 11476967587) (lf 123709622509721) (lf 3227973) (lf 11476967587)) (node (lf 1387141674136125476) (lf 15504023779) (lf 1523770) (lf 1387141674136125476)) (node (lf 1432213954964701230) (lf 974931) (lf 1432213954964701230) (lf 1432213954964701230))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167e2c983c30b29 0x222d0c2310561 0x99a08bc111022e 0x138a2d1c47308ea) (w 0x169e2a685a58abe 0x12ba2d4c55f0a99 0x1392257c0010962 0x9941a444b5896a)) (q (w 0x129c2a485088693 0x14422d5c00104be 0xd0413345ad8abe 0x56c0c045af8662) (w 0x16ce2a185368b63 0x12a425345b589ce 0x156c26044a98002 0x13060008035094a))) (q (q (w 0x14e22dbc56509d9 0x7c424245398aca 0x15762af855c8b73 0x145a2ddc15d0301) (w 0x12d42b045bd896e 0x170610484948b7f 0x5fa2e1c21d0541 0x2c407145c5821e)) (q (w 0xd425884c88163 0x65603e81948993 0x8425f85590975 0x151420645c7806a) (w 0x17262de84e88a8b 0x172e271855f09a5 0x12e427545cd8146 0x12222e8c1810b9f)))) (q (q (q (w 0x15442a744898686 0x158e2b285628a9f 0x642279c4b909e5 0x120a2e9c16f00da) (w 0xd0c24245d588d6 0x109c152839e8baf 0x6f408c8146854b 0xb9c15145d9879e)) (q (w 0x14d62a885348bb7 0xe522eec0670011 0x15322efc3770786 0x178e15085e18b5a) (w 0x2aa2edc3210bb5 0x6422f2c30700ce 0x17a60b785e780ca 0xa822f5c4530595))) (q (q (w 0xada2f6c2d90512 0x10d421383830bba 0x17c623685ae8bdf 0x63a256c4ad09a1) (w 0x8140e544d182da 0x17d6088818e8be7 0x14ca2fbc55f0a65 0x107c0d545a98b52)) (q (w 0x14dc2a185148bf3 0x11140ad819c8a6f 0x16d62da83948bf7 0x17f610484550925) (w 0xe7a2ffc5cf0305 0x72a300c4350462 0x115c16646038832 0x11dc0e84605848e))))) (q (q (q (q (w 0x182622884948c0f 0x1202305c46b0901 0x1202306c27704ea 0xe62307c3df062e) (w 0x1724150461186fe 0xd0c0f984848c27 0x11bc13346158862 0x7b4242461788da)) (q (w 0x33c06981ca8c33 0x12c6258850c81a7 0x14361a884530929 0x69a30dc0b701c5) (w 0x12dc26c461d88aa 0x1366283825e896f 0x122a168c24705a1 0x67a243c4870822))) (q (q (w 0x144a245c44903fa 0x187e2b085138aa2 0xa82310c4650385 0x16417681810816) (w 0x95c01d825485db 0x95614482c08077 0x91c30284270775 0x18961ea83fa8c47)) (q (w 0x189e12683cd0491 0xac2314c3770725 0x96a315c5af045a 0xe62012c0250466) (w 0x8140a6462d8702 0xedc24983dd0256 0x11ac1bf83f707ce 0x46c11d839e829b)))) (q (q (q (w 0x8dc13343dd886a 0xac4236846f046f 0x18c60f885d48c5f 0x18ba319c2910571) (w 0x1564266462f8846 0x18600080610946 0x13ea266c11b028d 0x5fa262c4c50a82)) (q (w 0x8040e544fb83c2 0x159428d454182e2 0x18ce19886328c6b 0x65a31bc5a702fd) (w 0x117a0c6c18d082e 0x8f20cbc44505e2 0xe6c1cf82770022 0xf7408d8639828e))) (q (q (w 0x11f420183928c77 0x8d611a839e8807 0x142a26ac52f09a9 0x18aa255c25f0956) (w 0x185c23684230822 0x18ae235859c8a17 0xbac31ec3c708bd 0xfec1da463f8882)) (q (w 0x190e1e5839a8c83 0xa8a2ccc4410b31 0xa82322c2e5043e 0x1912323c395080e) (w 0xd7c05046498642 0x1444299864686bf 0x191e284825e8a67 0xa8204cc0990351)))))) (q (q (q (q (q (w 0xff41ff83950a6e 0x14cc259854d08be 0x12ce0dc818e87fb 0x178414f45338232) (w 0x14de221828908be 0x117a2f0c12d0349 0x12e426b46378c6e 0x224227819e8973)) (q (w 0x11f430f829e89af 0x192e205829e8c3f 0x13022ddc1d90b75 0x56c27d44c1810e) (w 0x14ce21b85328c9b 0xace15984150575 0x63215dc0590149 0x10ac15b464f83de))) (q (q (w 0x602328c4390326 0xac2329c05303ae 0x56c0d04655883a 0x2942e581808caf) (w 0x19661748059014b 0xa7a32dc1b90319 0x10b232ec1810b92 0x13fa32fc451070e)) (q (w 0x128c00046618a92 0x7640c244a38ab2 0xf6c0a7466382ba 0x21412a858c8ccb) (w 0x12540d3834b06a2 0x80423b84550366 0x126c2bf85790b3a 0xa7c28785650a36)))) (q (q (q (w 0x564200840b02b6 0x78418b81810b76 0x15fc07e81c284ab 0x12540fc8205033a) (w 0xdfc1cc808d0822 0x94c2ca80010146 0xbbc10e83c70442 0x163422983c100b2)) (q (w 0x28c04282ca811b 0x8a42c2800d05fa 0x129c26784ff011a 0x97c22985090a92) (w 0xbbc1aa85930b1a 0xf941f0859d00b2 0x11f424d83df07c6 0xa24146828b08be))) (q (q (w 0xa1c20583ff080a 0x158428b82a3053e 0x13b427a84d30a9a 0x15942af85510a5e) (w 0x138427184e509d2 0xbbc0f0831704aa 0x127c2c8408d80b2 0x1332046c08d0443)) (q (w 0x24c0d54027804e 0x9561f185928357 0xe721f0c2890585 0xd221cec3a30826) (w 0x106424b434984c6 0xd541b843a38932 0xfe21ffc2d307cb 0x7dc1a484770c12))))) (q (q (q (q (w 0xfdc13344978746 0x18d42a544998746 0xa24121863f0586 0x129e2c2858d0b2a) (w 0x10f4253808501c5 0x12641fc83d9092a 0x125c19e832f0182 0x5f4105821b0746)) (q (w 0xd8c17f829708f6 0x6fc1ff83e50612 0x2342b7822101f2 0x2bc06284968183) (w 0xa1410580290436 0x11ec0be81bf04de 0x15bc1b2836706d2 0x88404682970182))) (q (q (w 0x25e04b80ac811b 0xf640d2812d07f1 0x11541d18495084a 0xcbe06e821a8183) (w 0x167219ec43f0b31 0x23604683638936 0xa7a1b2c093034d 0xa641ca43678512)) (q (w 0xc540e54299880e 0x10940e343158626 0x131401a41c7839a 0x107416741cd83fe) (w 0xfdc24941ff8592 0x12fc2ac84da8593 0xa6414e42cf806a 0xda620f81c88533)))) (q (q (q (w 0x124a1ecc3c908bd 0x11e41ea83d706d2 0xffe01480ae86d3 0x144424bc64b0301) (w 0x153427e855f09d6 0xc4424a44998aae 0xa242c643138626 0x12fe2128494894f)) (q (w 0x131622d809b034d 0xfd4283855b0a7d 0x11e40e443f584be 0x133e2b28544899b) (w 0x137a26dc56509e9 0x13e212fc25f0962 0x16cc1cb44b189fa 0xfcc1d844df8aa6))) (q (q (w 0x6252800089c7 0xb0614480890581 0x129622b82470769 0x174a1d8c3770761) (w 0x10c431944e58872 0x13b601485d889d7 0x18a2245c1630915 0xc1c01244f58786)) (q (w 0x13e622b8622804b 0xb0215dc2ef0575 0xb6429b42c185b6 0x536228814c89fb) (w 0xd21b2c1b706c9 0x131c01a44c38986 0xfe265803e806b 0xdf2187c51f061d))))))) (q (q (q (q (q (q (w 0x151c206437d8a62 0xfe2b2803e881b 0x14f2187c565061d 0x14bc28244c78a86) (w 0x13fe297851c8997 0x227bc55f09ed 0x156c26c40018ab6 0xdf62a4837c89b3)) (q (w 0xd2282c52b0a51 0x113c16040358a56 0x5361e5814c8583 0xee61dc841b0779) (w 0xae21dec15b033d 0x71a283c4170856 0xe82284c203016e 0x107c3014511886a))) (q (q (w 0x146e23b85f28a2f 0xae228ec4770391 0x12a228fc27b04ee 0x16820afc15f02c2) (w 0x5dc0044161886a 0x834303452982f2 0xe04216452b82e2 0xb2c22b824a8a5f)) (q (w 0x169427741ff83fe 0xb2e0ad83bd0302 0x8f2224c4490339 0x8f61cf839b04ee) (w 0x14c627884ff0585 0xb040fc834b0929 0x4240c7453789ae 0x14fe0a585aa8a7b)))) (q (q (q (w 0x150e0b780690321 0xfa2a2c0590301 0xa7a01fc28d010e 0x13542de82c106be) (w 0xba427084e90c6a 0xfe2146c0890512 0xf9c13342e987aa 0xb3c075435f87d2)) (q (w 0xa2c185829e81d7 0xc3a185c34d059f 0xa2c05a831d059e 0x12ac2908328861f) (w 0xa7c13582a0863b 0xca6330822884d7 0x14860b481af0321 0xb3c14f826b0639))) (q (q (w 0x5a40d7818e859f 0x151e0ae8544863b 0x164c2a4c3e904cd 0x154e236846f0aa3) (w 0x5a40d782090349 0x55c0d041af88aa 0xb4622b82d08ab3 0x18722adc4330b71)) (q (w 0xbd42c1455f8412 0x191c1bd84a88acb 0x1ec034800886f7 0x158428982a280d3) (w 0x130e0fd84c280f7 0x13c21b3c2db06cd 0x101c14e44ff89fe 0x109c15b429d8722))))) (q (q (q (q (w 0x8c41cf85838826 0x5d40044599886a 0x6411f45a182e6 0x184c0c145b9856a) (w 0x20e00b80828ba7 0xbb62d285ad05d9 0xb02081c103029d 0x72a160c4d709fe)) (q (w 0x174a05cc1790172 0x220bcc00b001a 0x46432d423b8476 0x174e1bf83ba89ff) (w 0x19440b7816d0475 0x7c4299423b8326 0x13c62de84f08bb3 0xeba271c4e30925))) (q (q (w 0xcc415a45f38a72 0x181e1c2842c8c07 0xac21d7c407075d 0x12fc0d34609851e) (w 0x184e10e8390897f 0x3e0078017028d 0x12fa30ec21d0571 0x145225fc0d101aa)) (q (w 0x102c16144c7898e 0x187618b861c8a2b 0x56c02c85cd0a89 0x12422e6c2db0112) (w 0x86a188c31107f2 0x12fe1048455097e 0x1212311c49d0c55 0x9f40194629885e)))) (q (q (q (w 0xe62063c0c9018e 0x18ce1bf827d885e 0x12c10e85b5030d 0x2aa2dac2b50562) (w 0x2b2055c0af01a2 0xe4a068c1b70126 0x192e1ef83938b52 0x6ae0df82070355)) (q (w 0x117a1bdc37906f5 0xe4e20084090726 0xe4615084070721 0x10060ad84450c6d) (w 0x179a204c1db0389 0x13422f3c16f0376 0x68a268c437022a 0x96412441a38bf2))) (q (q (w 0x46c089800884b3 0x2660ba80988bf3 0x53a328c32706cd 0x1b4004466787ae) (w 0x5b42fa4669856a 0x19ae09681a88beb 0xadc15a8275047d 0x45c2158192847f)) (q (w 0x14d414e466d8526 0xa7623e85610a26 0xa2419380550c3d 0xe7c1bf812e8a27) (w 0x3e002800f0032 0x86a097c3d507dd 0xd14243466f81da 0xac0a3434583e6)))))) (q (q (q (q (q (w 0x19c610384c48057 0x170c1cf46738852 0x120a1bac375080e 0xf2c2e9440787ce) (w 0x1ae03580088b87 0x174e11883cf0c59 0x9a316c3cf0731 0x19cc1dd4027879e)) (q (w 0xf3422c812d048e 0x184e1ef86128ce7 0x19d610081710349 0x19de09684590b85) (w 0x19e620d840f0735 0x18d429c83af0585 0x73c07f814e875f 0x19ee136828481ff))) (q (q (w 0x8f233ec231056d 0xa8233fc40f0836 0xb5c10f83b3098e 0xa861bb82890486) (w 0xb5e26b84f30819 0x174a04cc45b0131 0x59401f43b3886a 0x5960ae8652807f)) (q (w 0x1422013c0270c75 0x10d411d440d83ce 0x116e21c86688477 0xeba263c1b30ce5) (w 0x11a418743af8896 0x5e602f8178861f 0xfc2188c2650621 0xfa1f5c3eb04c6)))) (q (q (q (w 0x11d4188403f809a 0x11e41eb81d0809b 0xa2416a865c8623 0x133216ac32100ba) (w 0x16fc23e43f187ae 0xf8c08784630cc6 0x87c14e446983c2 0x108424a429d87c6)) (q (w 0x13ce2ff8556899b 0xe4610f82eb0721 0x1472284c5b309e9 0x7f4224451d840a) (w 0x120c13d84848893 0x174e0ad84d68b7f 0x17fe23884310bad 0x282251c4a30975))) (q (q (w 0x80c33744bb8b96 0x10cc2fa45cb83ce 0x1424273463b8372 0x87c26f845e8a13) (w 0x20c29044df85d6 0x20e21981f1063a 0x112218ec1f1090d 0x7ac0c8444982c6)) (q (w 0x193e038864e8323 0x652329c0750319 0x2140d141958872 0x19a60b485d88cc7) (w 0xaa339c2f902c1 0xae1bf85f9004e 0x1a0615880190569 0x19ca015c3cb0055))))) (q (q (q (q (w 0x12c2e84673851e 0x175e31585d68ba3 0x182a341c0410101 0xd0621a834107d2) (w 0x163a342c4430b19 0x16722c7c597093e 0x5c40d64597887e 0xf242c241ad841a)) (q (w 0x1684216420d8b26 0x1a1e1e5837f07ba 0x4b4104809b0345 0x15e42cb86850366) (w 0x110c2c5409b888a 0xf9c1d044438882 0x1a161ad84948b17 0x10f4104844308d6))) (q (q (w 0x163c22284410aee 0x163e2cb809b0882 0xefa344c0df0929 0xeda345c3f7070a) (w 0x15921dfc3bf0c4e 0x9c41cc456585de 0x125421286708733 0x15dc1a882090366)) (q (w 0x11142cb809b0886 0x26e21e858f0882 0xe8a013c3cb004d 0x10f60fc83f30696) (w 0x2a2108c21106c9 0xd5c2484443812a 0x11dc05c435788ea 0xb2623982c888eb)))) (q (q (q (w 0xe7a248c12d0355 0x9c2d045778032 0x9e20b8429025a 0x7e12b803b003d) (w 0xee036807f0011 0xfea036c5c9030d 0x95e1dd83b9070a 0x6421dcc4710905)) (q (w 0xa6432241918866 0xa6610f85f70b5a 0xfee2d285ad092d 0x63a24bc4350cf9) (w 0x96a0f5c43303d6 0x96e0148231079e 0xada0c3c10f030d 0x6422c7c23f0036))) (q (q (w 0x11c4242419182d6 0x172602e85b08b2f 0x182207dc0fb0251 0x10e433645b98b72) (w 0x10c414886028c4f 0x162e1c0858a8c07 0x19160b780650325 0x222f7c0770bdd)) (q (w 0x17d42f481170ca6 0x1862336c1bd0ca7 0x5ac0f5461988e2 0x178622c85e083d7) (w 0xa7e14482d9053d 0x22150c3c50541 0x4a208ac115023a 0x4a60e1811d81fa)))))))) (q (q (q (q (q (q (q (w 0xf821e2c15b0a89 0x6ec3274545810a 0x18ee0f8863a8c9f 0xb22338c4510d15) (w 0x11540d642c988a2 0xd5e2298356835b 0xef22c5c42f0b15 0x10c42eb43bd8136)) (q (w 0xa9621a82a48baf 0x1242150c44b0541 0x26c31b449188b2 0xb2e04d82ca8c6f) (w 0x1a1a007c11b001d 0x114c342467d88b2 0xb5e22782d68d0f 0x9be1378271090d))) (q (q (w 0x842345c46b0c29 0x10d433e421188aa 0x137e1e484de8cfb 0xa8a14cc2e50531) (w 0x4a42244225844a 0x22a094c16308ca 0x19aa045c4dd095a 0x8fa0d8c1b108b2)) (q (w 0x2211fc0290046 0x6c00444ad80ee 0x18042f785988037 0x1a22f7c231079e) (w 0x1a60c6818f02da 0x135a22dc68108b5 0x14c16545158a2a 0x16dc31a85148cd7)))) (q (q (q (w 0x8b413345158112 0x49c09284c0845b 0x152a092c19d033e 0x42c27d41278be6) (w 0x18820afc4a902be 0xe520a4c1670292 0x11dc286416786f6 0x15e02b822486f7)) (q (w 0xb6c112c0890975 0xfe21cac059078a 0xf5413344c187b6 0x121418985bf0906) (w 0xfa431943138926 0x16a41c844fb8c1a 0x1972286c3c908be 0xca429245a982ba))) (q (q (w 0xe4430782a28653 0x14521c8c3c9043e 0xd7c2c9444f889e 0x17ce13882848a2b) (w 0x15d60ad815d0ae9 0x117a307c3c108bd 0x15432846338756 0x16b42fb83908ca3)) (q (w 0xe461e4845f0a9a 0x87c22f82ed0a99 0xbb604d82ef0792 0xc7c18c829b02cd) (w 0x89611285b082cf 0x16c214dc27b07dd 0x8bc13343198976 0x12ee2398606863f))))) (q (q (q (q (w 0x17c2fb81670531 0x117c1fe854d00a2 0x26c10f82e50792 0x17e17a863680a3) (w 0x19405341678792 0xc003808f023e 0x98413283ec8007 0x47e17a83d8811f)) (q (w 0x5fa130c2f308bd 0xa660ae810f03aa 0x15b2172c1e90771 0x10bc16982eb0c5e) (w 0x41e0a881068773 0x11dc0e484c10925 0xebc21e82c482a3 0xebe0448635089e))) (q (q (w 0xf662db85590399 0x19aa1f6c60304cd 0x103c32a43fd8112 0x113e171845e887b) (w 0x15662c682250add 0x15662ac81e30ae1 0x186420b80b70a35 0x24416641ed83da)) (q (w 0x11942674091852a 0x3ea14ac09b02ba 0x171c01a824309ba 0x2840ab800b0072) (w 0x6841f081830146 0x18d42e784b90ba6 0x26c28785190b6e 0x2e044805902b6)))) (q (q (q (w 0x51a01ac37f0c85 0x12ea07dc029079a 0x18741cb43e188a2 0x17dc2ae8402872f) (w 0xf1c12183ae8807 0x4440ca43af8882 0x81c10d44b982da 0x146e03f818c8977)) (q (w 0xdea266c41b0999 0x2cc01f437b840a 0x12262188488807f 0x15b614782fb0569) (w 0x174e0ae810f02cd 0x59e1e4839302cd 0x180e229820b0d09 0x17ba13bc27707dd))) (q (q (w 0xc0404b4607860e 0x96e183825a812f 0xaa615482af015d 0xabe22a846b0b81) (w 0x25e01480ef012d 0x17060bb80db0395 0x170433280db038d 0x170623b8493092a)) (q (w 0x6fc0f482030435 0x187617584008c33 0x1722139c2730509 0x10cc318464383ae) (w 0x171408785088c63 0xe94125450982b6 0x9361d2824c8497 0x16521bfc37f0b29)))))) (q (q (q (q (q (w 0xe942cf4385870a 0xed61da85948b3f 0x16521ddc3bb0b29 0xe941fc43b7876e) (w 0x116622c859487f3 0x16521e6c3cd0b29 0x115c2ca43cb8796 0x1146228859488af)) (q (w 0x1652096c12d0b29 0xfdc2ca4387870e 0x91e123859487ef 0x1652095c12b0b29) (w 0x5342ca45c58c0a 0x13e627c8594829b 0x1652302c65f0b29 0x12942ca46418c82))) (q (q (w 0x1361d2804c894b 0x16522e1c5c30b29 0x131c2ca42d185a2 0xae0158594898f) (w 0x16521dfc3bf0b29 0x19c42ca46558cfa 0x184630885948cbf 0xcf2164c2c90b29)) (q (w 0x9c2ca433d874a 0x12462488594804f 0x165212bc2570b29 0x17842ca466b8cee) (w 0x6c60d885948bc3 0xba227dc4fb0b29 0x3ec2ca42e9874a 0x5461d2815081f7)))) (q (q (q (w 0x16521f0c3e10b29 0xe942604035806a 0x10940f884b2874b 0x162c13482668967) (w 0x162410e822b09d6 0x7542e9422b8b26 0x18542a984868983 0x117a275c1f30686)) (q (w 0x36c24a455385de 0x165622a84770b17 0x14ac08186890359 0x6b622a84770b2a) (w 0x5c40d685950621 0x138407383d8835b 0x22417185b10ab2 0x26c04f805307fa))) (q (q (w 0x36c1d143d982b6 0x11562bf820507aa 0xc42295c2df0c79 0xc140b0829b08aa) (w 0x164420e841f07d6 0x16341ec856f093e 0x15cc2cd857108a6 0x74c0f281e903ce)) (q (w 0x15fc10281ad0af2 0xa2432e4311891a 0x115602e832705b2 0x12c28f828507c9) (w 0x14ac2ab85cf0b62 0x162418283110b0a 0x127c2c880f908aa 0x114c2c683d90ade))))) (q (q (q (q (w 0x1234207841d08a2 0x26c0f3857103a6 0x8140d6857902b6 0x7a42cd81e50ae6) (w 0x9c41b943118afe 0x3e4182829b07de 0x15bc249859107aa 0x12342c683d9093e)) (q (w 0x79c2b881d308ee 0x15e418881e90b36 0x7942b98205035a 0xdec110429b8afe) (w 0x7a42cd829b0443 0x8842c6429b8afe 0xa6c2c4822188aa 0x15cc2cd857102b6))) (q (q (w 0x74c0f281e903ce 0x15fc10281ad0af2 0x81422985c08537 0x165c20785c08623) (w 0xc442c6829f062e 0x13a42de82210b36 0x1740ad82050b92 0x8140d6857903be)) (q (w 0x9ec1998266835b 0x7b6102836903da 0x9c406580db06dd 0x3dc1b483ef04fe) (w 0x166c102849f0b22 0x15c40f6859b011a 0xfaa0d6c589035a 0x99a0f6c16b0a66)))) (q (q (q (w 0x7b42ad827b062a 0x6b42b9816b07e2 0x19920d6c20508ee 0x145c0e5849302ee) (w 0x166a0f6c20508ee 0x36c0f64221893e 0x12541d2845083db 0x81423b81ed0746)) (q (w 0x71c20f858a83db 0x81423b81ed0a3a 0x166a0f6c57f0536 0xcc4133429b86c6) (w 0xc4624d859a853f 0x10c42c883370b2d 0x167414d849d062b 0x22198c57f03da))) (q (q (w 0x68a199c0750bce 0x10bc203437b8126 0x10bc1f3860a87b3 0x61e0ef818687cb) (w 0x72a1f3c12d0345 0xc9402b43eb8406 0xc96238848880af 0xfbe0ae81d702fd)) (q (w 0x86a1b2c20706c9 0x7a41008541019e 0x1712100c1b308e2 0x178c22f440785f2) (w 0x2461238090883b 0xfe214ec3270539 0x10b2244c3a308e6 0x19c15b451786fe))))))) (q (q (q (q (q (q (w 0x46c1268009051e 0x10d42f7825b0226 0x6d404b42318462 0x6d61e78234812f) (w 0x5b408881b90325 0x8d622c86748223 0x1600380050101 0x8c2003c2f50c79)) (q (w 0x26c22f4231860e 0x91c1dd445985e2 0xc0c2c8451d88ae 0x3de07b85908607) (w 0x164219bc3370b21 0xcfc2c84305860a 0x3d607a8590867f 0x164219cc3390b21))) (q (q (w 0xcec2c842838506 0xcd619a85908677 0x16421a8c3510b21 0xd4c2c8435586aa) (w 0xc26184859086a7 0x164217ec2fd0b21 0xbdc2c842ff85fe 0x3e607c859085ef)) (q (w 0x1642195c32b0b21 0x3c42c8432d865a 0xdce1b9859081e3 0x16421b5c36b0b21) (w 0xdbc2c8436d86da 0xdc61b8859086df 0x142a1a3c35d068d 0x6cc25d435d8606)))) (q (q (q (w 0x24618080908977 0x1152225c44b0a55 0xb841d7445583c6 0x4a60fe812885c3) (w 0x1212092c44d0249 0x11361ae83af866e 0x142e1c3812b0a39 0x121a28fc54b0895)) (q (w 0xa3c2dc452b8676 0x156607c80a88a83 0xe8a2c5c1190c89 0xba41d1459186aa) (w 0x7c4318821b01aa 0x122430140d58372 0xeb40d0435b86b6 0xa2404484cf0586))) (q (q (w 0x18d42db844505de 0x44c0358570875b 0xe2c2a88511002e 0x108c2d782b90842) (w 0x10bc236846f046e 0x11bc2368548802f 0x10bc2ee82b880d7 0x11b423782370846)) (q (w 0x60a244c5f10ade 0x155c0d485cf0aea 0x2ec040845f0082 0x11c420c8425002e) (w 0x15cc084804b0782 0x10bc31782b905a6 0x11b423782370846 0x11b42d7846b067a))))) (q (q (q (q (w 0x5c04f8488802f 0x44c09a81410232 0xe8200bc3cb0236 0x108421780170a92) (w 0x5e236846f046e 0x108400b854904f9 0x5e236846f046e 0xd9209ac42f0965)) (q (w 0x16220a0c419084a 0x5c1a2857100ba 0xbac20e41a987d2 0x102c0ae857d0af6) (w 0x3e41dc856a846f 0x117c169856506e6 0x6042d2849d0a9a 0x10fc23881a9046e))) (q (q (w 0x8bc10e80170c56 0xf041d0827504da 0x108421783e90736 0x6a6237846d04ce) (w 0x11c40d481d50afd 0x14fa09ac1350ae6 0x52408680b50166 0x12c40c284090386)) (q (w 0x4d205ac15d0b9e 0x188c29541a98232 0x264124423780d6 0x15ba04cc66b025a) (w 0x2641e3805f0282 0x6cc2c2857f02ba 0x240e9810908e2 0x17e09a811b0226)))) (q (q (q (w 0x44e2c4861d0af1 0x5540a5825f0251 0x136c18784490386 0x2d427085190b6e) (w 0xbac0fe805d0306 0x16242bf85790ae2 0x16142ba8113078e 0x18ac238846100be)) (q (w 0x9a409a8109002e 0x5e2b981f303a6 0x5c02fc22f0c59 0x8dc0358421085e) (w 0x154a00bc1a90c2e 0xa8a035c05909e6 0xe6c10e810900da 0x3aa036c42f04fa))) (q (q (w 0x17340fd80b58072 0x16dc14684d7072a 0x3ae0ae818109c2 0x44e22984730a5d) (w 0x125209ac1ef0a85 0x19320a0c45306a2 0x13b431c4183821e 0xdfc08c84370796)) (q (w 0x3dc1a8836e8353 0x8de1a882c6845f 0x86a12fc2490769 0xd32134c1b901e2) (w 0x71426e830d0a0a 0x4a60b184650252 0x9d60348543022d 0x9f60f2820504d1)))))) (q (q (q (q (q (w 0x11e40e385f5029d 0x86c06980cf0822 0x2ba067c1b902d6 0x6f405540d381ea) (w 0x4641cf80110032 0x4621b837f0796 0x49a055c3f90b21 0x49e1e3844b0486)) (q (w 0x162a0a7c10f0801 0xc120dec437037a 0xa36127858f093e 0xb1e21981f10cd9) (w 0x9d2069c07101a5 0xfaa13ac1ef0372 0x146c004430d816e 0xcf627285f5022e))) (q (q (w 0x6e41a2c1f10872 0xe561e7860086cb 0xeda1d0c09b0cad 0xe40e643b586fe) (w 0x13a426a80a30632 0x66c0ab80530b62 0x6cc09682348073 0x43c1f1816682af)) (q (w 0x28405a80a282cf 0x66e07884ba816b 0x7362cd81f50ae5 0x7d60148307015d) (w 0x6d211ac37f0735 0x4c065411b8236 0xc241ff40138192 0xee6118859e836b)))) (q (q (q (w 0x13e2033c0670959 0xf042cf820d05fa 0xea422b83b4879f 0xed609083c107e6) (w 0xf1c1c0831f0b09 0xd7c11a839b073a 0xa1211ac3c1085e 0xc7e1b7836d0612)) (q (w 0xcee19d832d04cd 0x221d7c431075d 0x19c2c143e98526 0xc560f4831487d7) (w 0x16721ffc67b0565 0x4e40d54401893a 0x19242c24409883e 0xa242c6809705fe))) (q (q (w 0x138427484cf0b7a 0x7540878377030a 0x16242b8859308ca 0x5c40ac84910afe) (w 0x167422381690ae6 0x1dc0378019073e 0x105c21484910b42 0x34420f81ab0276)) (q (w 0x6dc04980a70096 0x138a03bc0ef0812 0x167c0c284e10a72 0x164c0ea810f06ee) (w 0x25e02585730afe 0x25a00cc0190b41 0x1dc00c839f0882 0x24c090813b014e))))) (q (q (q (q (w 0x6dc0d580ef040e 0x105c0ac84290922 0x5c40b48425083e 0x15dc33f40778812) (w 0x167403b8210812f 0xdea0b8c49d01a3 0x3bc25d81b7042a 0xa418480ac830b)) (q (w 0x84609c81848357 0x25e207841b012d 0x16142c482a10b25 0x4840d3813b012e) (w 0x6ac18282150096 0x12ec03b849102e2 0x84405380ad030a 0x1de0778093036e))) (q (q (w 0x844056849d05fd 0x3440778093036e 0x2ba03bc0770b1a 0xdea049c0f9060a) (w 0x4c403b4097840e 0x151203bc1b7012e 0x197c08340978482 0x37c15740d1870e)) (q (w 0xf8c28941078abe 0x1a0c15a413b85b6 0xce41b641718d02 0x15620c2c0f5060a) (w 0x9b41b941a7860a 0x3dc19c86090a82 0x8462178516836f 0x142a136c3830729)))) (q (q (q (w 0xec409642a1879a 0x7a42df42af8242 0xd541b7437b8862 0x7c421985208763) (w 0x102e00b86288813 0x27604e83550c35 0x11dc10280b90282 0xe09f80028173)) (q (w 0x6da1ffc3ff06e5 0x4d400d41b785ee 0x10e425c81b90cb6 0xbdc15a401b80fa) (w 0xd541b64135851e 0xada20ec0f10837 0x1fe21c823300fe 0x67c0ac853d0725))) (q (q (w 0x11142a9854b0b6e 0x82c0a0419f85de 0x108e07786188727 0x124a223c4310899) (w 0x164286444d8416 0x47c2a685ad05ea 0xdbc06d80ca88c3 0xd0c243826f04fe)) (q (w 0xebc236846f04ce 0x45c0ca426f81ee 0x1f415c85070526 0x65624e858080fb) (w 0xa642d2854d08b1 0x1a2c2ff81950792 0x1f20cac26f09d6 0x10c41a185730036))))))))) (q (q (q (q (q (q (q (q (w 0xf6200dc1f3032a 0x6c2c4407d88da 0x111c24e85d68037 0x12742c341958b12) (w 0x6c0ca826f0d16 0x86a00dc1f30b12 0x6fc07781958416 0x3e007800884df)) (q (w 0x10cc2ec84ff02de 0xc4a13fc63b03e2 0x10cc0f8846b0416 0xc4e10580d48573) (w 0xae618984510571 0x742189c2050b81 0x125424980db074a 0x7cc1a341d1841e))) (q (q (w 0x98c132807d07ca 0x264096802a841f 0x58c0fe86208057 0x9961aa84948133) (w 0x5760ae81d705a9 0x164a16ac3870011 0xd0e22883bb06fe 0x149c14a82bf0699)) (q (w 0xfd4255837d091e 0x14c215fc5630c8e 0xa2404484d705b6 0x454199818c85b7) (w 0x7c40dd85e709a2 0x11ac1084115885e 0xb8428f41bb88a2 0xda414f85968423)))) (q (q (q (w 0x11c4218820506f6 0xa7e0f484310baa 0x48e0fd81230bf5 0x9a20b0c30302c1) (w 0x16fc1a342698416 0x19cc2c242e18ab6 0x168a199c3370b1a 0x105c1724347866a)) (q (w 0x2ba0e5c1e90396 0xa6a1a6c0ad0082 0x2208ac593022a 0x91c1e682a1004a) (w 0x110a012c4570122 0xb32048c1bf01de 0x139408b424b8496 0x17d42f480088543))) (q (q (w 0x15cc2cd81cd0866 0x43c02842cd893e 0x8c0148585059a 0x166a028c0f3015e) (w 0x155c2e7801b0306 0x7d41068585032e 0x1dc2bc838b01e6 0x1a20c1c0510b12)) (q (w 0x8fc15480c30542 0x10e431382b7056a 0x1442c481830ae6 0x11c08b40518716) (w 0x15cc0f7818d018e 0x3d405780230152 0xce41ff404780a2 0x2a419781f30876))))) (q (q (q (q (w 0x14407a838b036a 0x1632034c04702fa 0xbac16f8589036e 0xe2c10681d3029e) (w 0x1a419780c38b0a 0x2a402380770af2 0x11e02880f5036a 0x8f2028c0f3065d)) (q (w 0x1a61aa8185099a 0x167424f8145027e 0x8c1de848b03f2 0x31e01480770af2) (w 0x7f42ce814500d1 0x8c03b857903f2 0xc8c32340698052 0x11f4030815f0636))) (q (q (w 0x7140a58153007a 0x4340c084630386 0x1a201ec17f0216 0x5fc084803d093e) (w 0x13bc2d284f70aba 0x79c2cd857f018e 0x2ec02881d303e6 0x15e40ad8085013e)) (q (w 0x106c1b1403d80ee 0x166c2c4808d093e 0x2bc01e842f086a 0x11c2c980f30152) (w 0x127c01180d2807b 0x6340b681cd0012 0x6f408c84370326 0x11c2c9803d0ae6)))) (q (q (q (w 0x13fc0018116807b 0xe07981ef0c9e 0xdfc22881310775 0x18dc1e0820d078e) (w 0xe72023c15b0212 0x98c13883f90796 0xdbc1d182850cf6 0x9bc0da821506aa)) (q (w 0x164c21d80c280a3 0xd8c137804700a2 0x16242c28249011a 0xb4c18282ff036a) (w 0x15e423d80f3007a 0xc2b981e100ee 0x9bc2004003893e 0xc2cd81f3007b))) (q (q (w 0x86c06c80c880a3 0x166c0f98051067e 0x1612001c0f30006 0xf7c0d5810f09be) (w 0x102c243832f0b26 0x26c0398589067e 0xc038857301e6 0x166c137836280a3)) (q (w 0x38a028c21500a2 0xeec124809506aa 0x4ac1b183c108a2 0xbac31f845f05aa) (w 0x153404d8009049e 0x15e40ad81810b4a 0x10742ce406180ee 0x6ac18480850916)))))) (q (q (q (q (q (w 0x13842db80610b0a 0x79c0c0859b0afe 0x74c0f980c5017e 0x162403780630096) (w 0x15e40ad80f300e6 0xc038857300ee 0xe028866f00a2 0x127c2cd81f3007a)) (q (w 0xdb2001c1bf0006 0xca01ec2f706a2 0x56159801504f2 0xc0c1b182730761) (w 0x3dc19c80cd002a 0xd413b839e802b 0xb241e585c30266 0x10d4108837f08a2))) (q (q (w 0x161412481670b26 0x1462c682e30b36 0xf402883030839 0x6cc2bc81b90ae6) (w 0x3dc00a82130536 0x764001856f0672 0x15fc2cd81b90ae6 0x2d200ac59b093e)) (q (w 0x22417184d703f6 0xce407b803d0b1a 0x16dc26a849f06c6 0x12c0c084e109d2) (w 0x2ec2cd81d9002a 0x15e40ad80030ade 0x15fc0dc85730366 0x27200ac2970036)))) (q (q (q (w 0x3dc1028475007a 0x166c24f83630672 0x7040f38331064a 0x560d98003002a) (w 0x127c1b180f70171 0x199c0e5401b83ce 0xc3405b840d02ee 0x166c23881e7042e)) (q (w 0x6e0d980030036 0xa1433d82710739 0xf0417e820d027a 0x8bc1a8855306da) (w 0x3dc1b1858d0a9a 0x16ec24f80eb0b4a 0x26c05d808d03b2 0x162402c81b30af2))) (q (q (w 0x15cc001856f002a 0x14600d857f0372 0xb0416b8379059d 0x1640ad82890016) (w 0xbf41a9836c8017 0x11842c2800b0b1a 0x121c20583df0b26 0x16742008465067e)) (q (w 0x15e405d81f90416 0x6e42b9809b0366 0x15bc00a858905de 0x7cc00d857f0006) (w 0x2c2005c0510b36 0x122c1a981c5010a 0x1674200846503fa 0x184235860280c3))))) (q (q (q (q (w 0x13842c685b709b6 0x2c0ea83c501d6 0x6cc2bc815b0176 0x15bc00a858900b2) (w 0x15fc0dc85730006 0x3b4028859b0036 0x5607681950017 0x6e10483550181)) (q (w 0x59c02385110b25 0x19ec2c2824904e2 0xdb41b78303050a 0xb8c0ee8355099a) (w 0xce4076803d0b1a 0x15cc24f801b0af2 0x540f780030ade 0x854005868b0b36))) (q (q (w 0x172c2bf4015802a 0x65200ac00b002a 0x11e00580ed03de 0x10442d1867b0731) (w 0x18fc1bf820b04ca 0xdb417e8585041a 0x16342298351045e 0x117c2bc83c101d6)) (q (w 0x127c046854d0036 0x7cc2a3859b0b4a 0x172c0ca857f03aa 0x11c2b9809b00b2) (w 0x3b400a858905de 0x2c001856f0176 0x1002023c363002b 0xa0c0194051802a)))) (q (q (q (w 0x1614065801306de 0x164c26080d901c2 0x172c337840b0afe 0x7cc02880f7067e) (w 0xc2b780470b36 0x10cc14d40038016 0xc2b982750017 0xbdc2f54003802a)) (q (w 0x56012858c8027 0x6cc2cf82070bc1 0xc0ed8570804b 0x15cc1fd853a8067) (w 0x6940f88441055e 0x12fc2cd83f30bc2 0x100424f85fd0412 0x15bc02a82ef0642))) (q (q (w 0x103c001857100ee 0x15fc0d980330822 0x11e20b80250b26 0x1460b285a70aa5) (w 0x1044207820904c9 0x144005857280b3 0x11c02c859d087e 0x15bc0018571004a)) (q (w 0x2e2bf841700ee 0x166c24f805906c5 0x6a005c00b085e 0x4c4331401b8366) (w 0xa541d383750586 0xbbc262858d0512 0x1441e0800b00aa 0x16f42708635087e))))))) (q (q (q (q (q (q (w 0x15c42bf816509d2 0x178403b856f0006 0x19a42b9859d0366 0x11e103801b0536) (w 0x11a02cc3c70b09 0x1672031c579093e 0x1a62cd849d020e 0x15e40d9804700c6)) (q (w 0x46c02c40478b12 0x9c2b9800900a2 0x5a40b981750136 0xc2b880470852) (w 0x1dc2b781b30afe 0x2e2c485790016 0x68c1dd80970b19 0x18d40968207098e))) (q (q (w 0x13842c283c10b3e 0x75c0b282ed00a2 0x107c0b4809b0ae6 0x15fc00185710852) (w 0x1dc2b782ef0366 0x26c02840278b26 0x20c0208408808f 0x4b40d881af0536)) (q (w 0x9c01280470ae6 0x15e403b856f0016 0xc2b8857f0b12 0x7c424e819a8083) (w 0x11c2b9859d0536 0x15c42bf80770ade 0x127c00d40518006 0x14410480d50b36)))) (q (q (q (w 0x9c01280470ae6 0x15e403b856f0016 0xc2b8857f0b12 0x15427e400b8082) (w 0x98c1a4831e804f 0x15bc07c80ab06aa 0x82c1ad858d004e 0xc2b8859b064e)) (q (w 0x9ec1b540278b12 0x10442d1805f0506 0xd4417e83930842 0x19441d6850e8083) (w 0xdb41a480aa80a3 0xc241aa80f90416 0x1042c680510ade 0x9c2cf83c70b0a))) (q (q (w 0xc2b8859b08c6 0x15fc00581630b12 0xe8431982c2804f 0x163404282d90512) (w 0x18fc2c283930356 0x16942db86350a9a 0x7c42b985c909c2 0x3e40df826f0066)) (q (w 0x11142bf80030ae2 0x1234013862b0016 0x5e42e340518b12 0xff42e680e703f6) (w 0x1540b181d7044a 0x7c4134405f8512 0x1be1c9858c80c7 0x15cc02383c700be))))) (q (q (q (q (w 0x1442b782ef00c6 0xc2b880270c56 0x123400585890afe 0x49433084c2804f) (w 0x3401680310452 0x58c07482bb017a 0xfec26984ef0c7e 0x126422f83c3096e)) (q (w 0x176c22282e70642 0x75c2e484e90b7a 0xca41a7402d80ba 0x2f41b08031005e) (w 0x2bc1a6800e805f 0x974140802f01ca 0x15bc0df80290602 0x8742168383005a))) (q (q (w 0xf0c2ed862b085e 0x114c2c283c10b3e 0x14b425b85bd0b36 0xa2c2c6863f08be) (w 0xfec274849f050e 0x17242d4815d0932 0x11140cc81d700ba 0xc84246857f0016)) (q (w 0x9c17380030ae2 0x23c170400f8b12 0x10cc2ec81f10c62 0x15cc110848d0c56) (w 0x3e0018027001e 0x156c0f8804d05c1 0x14541fc8356804f 0x167c1e1806d041e)))) (q (q (q (w 0x57422f858d0782 0x15cc0eb805d0932 0xb9c24f859b004e 0x15fc00185710642) (w 0x10a400584450b12 0x3c212841f082e 0xb631f8584804f 0xc2b8845500dd)) (q (w 0x9c1058264805f 0x3e007841f084a 0x117a013c1f10535 0xeb416b854b074e) (w 0xa2416c844505b6 0x45432185728063 0x155c26785cf06ee 0xc2b8845f0a96))) (q (q (w 0x15bc14482d9088a 0x167423281fd0062 0x2c2bf8163001e 0x6ac2c2404d8b12) (w 0xb2c0268085078e 0xc2b881d700ba 0xc42b781bf01f2 0x3c2ce846503fa)) (q (w 0x1624005857f02c6 0x10cc0f88652809b 0x6fc02685730536 0x58c2c480310ade) (w 0x3c2ce81fd08ca 0x92a018c57f0016 0xcbc20784150356 0xbfc0df80f90cda)))))) (q (q (q (q (q (w 0xc42c6800f004e 0x6ac2a6802c804f 0xb2c0c080850b4a 0x9c2b981d700ba) (w 0xc2b880f9037e 0x16740fe81630b12 0x9e2bf800b001e 0x148c254805709b1)) (q (w 0x52c247830b0a4a 0x26418781490752 0x136c2b185bd0bf6 0x21c27084e90b6e) (w 0x75c165804702ca 0xc40fe8465088a 0x9c2b782ef00aa 0x15fc00185710016))) (q (q (w 0xb62c4800f0b3a 0xa8c11182270b55 0x133c2d681490516 0x21c2a5854d09b6) (w 0x67c1bb81db0aa6 0x1f41ef85150b3e 0xcb419d848307a2 0x10cc2ad81f1062e)) (q (w 0x166c01685730372 0x15bc17780550936 0x16240018571004e 0x7f42328163088a) (w 0x15fc005800f0b3a 0x121c084864a8063 0xcec0c783770aa6 0x11b40f885930b3e)))) (q (q (q (w 0x6e424d859b002e 0x15bc2b984250822 0x1624013802d0062 0x3c2ce800b088a) (w 0x3e007859d093a 0x167200bc0330afd 0x127411080278572 0x164c106829c805b)) (q (w 0x161417580030ae2 0xbfc097825e8063 0xe7c20f80110472 0xf2c1bf8193047a) (w 0xc421b8119006a 0x3e40dc8589036a 0xc2008c2c70b36 0x2409581a901f6))) (q (q (w 0x440328075022e 0x15fc163859b08c6 0x5c0dc800f0b12 0xc742cd4011805a) (w 0xa8c1ef8317064e 0x87c2a685ad0a1a 0x15c402a82ef023e 0x11b419d40318006)) (q (w 0x135a019c483090e 0x12942c6836709e2 0xc5c19d838507aa 0x91c16d858c809b) (w 0x106423686410482 0xcc026855b0842 0x10cc0f8802703fa 0x15fc0b1844500c6))))) (q (q (q (q (w 0x15c42c48055005a 0x2c008856f0006 0x8da013c00f079a 0x1634143824705fa) (w 0x114412a813b0c3e 0x118c193849b0b3a 0xc42c280270b36 0x3c222857f0b26)) (q (w 0x154177802d002e 0x15bc00185710b12 0x11f2013c00b0022 0x166c231832700f6) (w 0xe7c1ef827f043a 0x46401a83cb06fe 0xbbc02a8027086e 0x6e400b80110ade))) (q (q (w 0x16242bf80030ae2 0x46007800b0332 0x164c30884110c05 0xa8c1e0821d071e) (w 0x16f400782ef008e 0xa6c22a858d09d2 0xc9c23e83df08f6 0x60425a856108c6)) (q (w 0xc2b8805d03ae 0x16242bf800b02c6 0xdb2013c0110ae6 0x9c2b780f905fe) (w 0x2342c6829b06a2 0x162423d8455093e 0x15fc001857102c6 0x9e00580110ae6)))) (q (q (q (w 0x11ac13782150281 0x474059808a805b 0x122c04c81c502aa 0x167423281fd0892) (w 0x16dc00782bd005a 0x75c0c084e109b6 0x58c001857100ba 0x15cc2c4857f0016)) (q (w 0x15bc013859b0022 0xe341e982be805b 0x26414a815501fa 0x11940fe84490916) (w 0x992018c4db0b6e 0x18ac228826f042a 0x117c13580310b3a 0xb6414485ed061e))) (q (q (w 0x3c222802d0b1a 0x153427485bd09c2 0x1740eb81810b4a 0x2c0b180030ae2) (w 0x442b985890afe 0xb62b780270b36 0x163413782150d0d 0x12740ae859d0c56)) (q (w 0xc2b8856f005a 0x442b985890afe 0x128a016c0270b36 0xdc2e380210246) (w 0x196405e8253001a 0x12dc19085db01d2 0xfc02384e90b7a 0x75c0c084e10b6e)))))))) (q (q (q (q (q (q (q (w 0x12aa006c16300ba 0x1014233856704d6 0x55404c81c30942 0x860b181fb033a) (w 0x14dc018c6030b19 0x166c2ce862b08a2 0xf3c1da848e806b 0x484042858d0252)) (q (w 0x7f4224848b07fa 0x34010803508ca 0xb41778047061e 0x18d42b185bd004e) (w 0x138427485b709b6 0x15cc0eb805d0302 0x11140b1800f0022 0xc2b885890016))) (q (q (w 0xd2c0ff400b8afe 0xcdc1da8673091e 0x158c22f829b079e 0x6042d2854d09c2) (w 0xa3c17b8121091a 0xac41bb8612801b 0xcdc1ae85930902 0xa6c22e83330862)) (q (w 0x16142c6828f05ee 0xbd42c285c5001f 0x163417b828f001a 0x112424583fd010a) (w 0x2c246846503fa 0x16cc27085b7088a 0x15c40eb818109ce 0x362bf81630006)))) (q (q (q (w 0x10442d1833502e1 0xa3c1a883930026 0xc16982e30b1a 0xf2008c09f0016) (w 0x7e40728141068e 0x4c04282cb0632 0x1612009c28f06a2 0xfdc003859f0766)) (q (w 0xcd423e826707be 0x12d42b083170656 0xd0a010c5a50a9a 0x161412483c70792) (w 0xe8c010836d0606 0xeac12240218782 0x841a582c504a2 0x140c2b484a108c6))) (q (q (w 0x138431a800b0afe 0x16942a6845f0b3a 0x1322010c1210b1a 0x394073802103f6) (w 0x8940fc81a10146 0x4c2c684d70112 0x2c006859d0022 0x13842db817d088a)) (q (w 0x75c0c084e909aa 0x15fc0b180030ae2 0xd5419b836c801b 0x9bc07c830503ee) (w 0x112c12b401182fa 0x514030858d0492 0xc2b881d702c6 0x15fc2ce84490242))))) (q (q (q (q (w 0x19ec21e80e10b0a 0xa6c19b836d06e6 0x122c04281ab015a 0x6fc07c80110b3a) (w 0x1534006856f060a 0x13842d285b709b6 0x75c0b1800b0302 0x362bf80030ae2)) (q (w 0x3e4182833707fd 0x5f40fb832e8023 0x6fc0fa8011034e 0x15c4029856f01f2) (w 0x2c006804b0006 0x4608c823a801b 0xab41b785f30a21 0xcd414240138556))) (q (q (w 0xd54009836d06e2 0xe0c24d859d0432 0x10e419e803b04da 0x6e400583450b36) (w 0x4e00685730232 0xf741e5821106c5 0x15bc2c2858d0012 0xc0c17b842902de)) (q (w 0x4440088193060a 0x166c21c81190026 0x15cc0dc800b068a 0x8c0494011801a) (w 0x135c0fc82648027 0x11f418b81350b1a 0x152c2a685b70aba 0x11142c2829b023e)))) (q (q (q (w 0x15fc231801702c6 0x166c00882550b26 0x15bc212841f068a 0x4440b780090026) (w 0x342b981b90872 0xc0c03f40218016 0x189c0b780090042 0x2c21c81110372)) (q (w 0xd8a010c00d0ae6 0x158429a84f507c2 0xc5c195822d08fa 0x5c181845b056e) (w 0x9542c9857f08c6 0x189c1a2859b0022 0x840c981090222 0x342b984390372))) (q (q (w 0xe5c20140238016 0x15bc08f854d0bee 0x8c2c2820d051a 0x189c01081930212) (w 0x9542c98017088a 0xd142cd84390022 0x342b981b90016 0x84409580d08043)) (q (w 0xc5c01e858d0492 0x47c2a6855d08fa 0x118c22285850432 0x62c0c4803b04aa) (w 0x1e42b7849b0b3a 0xcf400885930042 0x2c1a2859b0872 0x342b980170372)))))) (q (q (q (q (q (w 0x113c2c640238afe 0x18141c9854f0b3e 0xa9c23e85a30ac2 0xc0c20e8317066a) (w 0x15bc24d859d0046 0x8401d80790312 0x166c231801104aa 0x5c1a28439067a)) (q (w 0x111400685730372 0xa6a006c00b0afe 0x15e400d800b066e 0x18ec1884011801a) (w 0x1603b8003000a 0xb8c2c6800f098d 0x10fc127800b08be 0x153427385b30b3a))) (q (q (w 0x15c42bf81650b4a 0x15e403b856f0006 0xf741f4400f801a 0xf040128161084e) (w 0x1401d8573001e 0x2c00d859d0022 0x166a002c00d0af2 0xc5c19b859308d2)) (q (w 0x15cc04082b10236 0x10ac0b481750032 0xc0c0028429082e 0x1dc005857f0006) (w 0x16025800d0af2 0x47c00386550b25 0x15cc0b285a50a9a 0x109421581690136)))) (q (q (q (w 0x2c2bf80030ae2 0x164a008c0770ade 0x10c408f80070056 0x5942d2829b0a9a) (w 0x15bc00580030ae2 0x15fc0d9858500ee 0xa6a00cc59d087e 0x6c00c8573068a)) (q (w 0x15e40d9800b000a 0x10241884005801a 0x1412780190ae6 0x342bc801b0b3a) (w 0x14204829a8033 0x8600685790036 0x125c2cc82930bf1 0x15cc00783c1004a))) (q (q (w 0x642c283030042 0x15e400d80050016 0xc0c15b400f801a 0x4400485850466) (w 0x105c215817302ea 0x342bc8005001e 0x167c1f340058016 0x824050845f010a)) (q (w 0x169420084d50a9a 0x594029811b09d2 0x242c282f301d2 0x5d4008856f0ae6) (w 0x1dc0d9816902e6 0x142bf80030ae2 0x2604d84170852 0x360dc83450441))))) (q (q (q (q (w 0x24002800b02f6 0x15343078146801f 0x14c05285a5003a 0x75c17980e902ca) (w 0x2b404a858c8023 0xee40a780ef05ba 0x15bc014830701f6 0x26c0ac80050022)) (q (w 0xc2b881d7020a 0x15e40b685730afe 0x4041ca85930012 0x117a008c4290016) (w 0x16342a684070b3e 0xc6411285a5010a 0xbcc074816500a6 0x75c00881bf0ade))) (q (q (w 0x5b40808573072a 0x2c2bf80030ae2 0x26c2158429000a 0x167a008c0090af2) (w 0x101c17c845f092e 0x8942d2858d0a9a 0xbcc074816500a6 0x26c21580050016)) (q (w 0x15c40eb8049008a 0x5bc2b9857f0006 0x242bc8011001e 0x6fc01485e48033) (w 0x3c02480190ade 0x29a007c00b0022 0x2c03381bf01de 0xd641af839a8023)))) (q (q (q (w 0x105c214813f028a 0x164c1bb81268033 0x51409c80190776 0x82c24a849307e6) (w 0xaf424e82490b3a 0x166c212841f0852 0x140078585093e 0xbec04840198136)) (q (w 0x19c00880190b1a 0x17442ab40118016 0xf040778197014e 0x8d200cc1bf028e) (w 0x153422f820d06b2 0x16742d2820b092a 0x107c025849d0302 0xbc424f859b084a))) (q (q (w 0xc2b881d70136 0x4040b685730afe 0x56400785850022 0xba41cd401d800a) (w 0x53c10584930b26 0xeec24e83c70b3a 0x3bc05482fb04b2 0x105c214800b028a)) (q (w 0xbc40df8425083e 0xc2b881d70032 0x4040b685730afe 0x3c2c28011020a) (w 0x140ac80090af2 0x12542ce4011803a 0x107c06f80dd093a 0x460088005084a))))))) (q (q (q (q (q (w 0x127411280310b39 0x15bc074842500a6 0xbc400485790022 0x1400b800f0b0a) (w 0x15ca004c0030ae2 0x127c2cd800906ca 0x2a004c0050016 0xfb2006c005001a)) (q (w 0xf2c0a684fb054a 0x11ac14c85930376 0x42400584310012 0x342b9857f07de) (w 0x832007c0030ae2 0x117c14784070376 0xc642a6858d010a 0x59402985a5044a))) (q (q (w 0xc2b882f301d2 0x5c002800b0afe 0x342b9809b0012 0x83403381f48023) (w 0x11ac00481bb0c0a 0x97200cc00b0862 0x9c41068029060e 0x99c24083410c1a)) (q (w 0xa4422683f70b5e 0x10c422883c10032 0x6623580ef0016 0x117c2c282dd0029) (w 0x26c002800b032e 0x16c4025800e802b 0x6400a85570b9e 0x10042cd80110ade)))) (q (q (q (w 0x15cc00b8005093e 0x44c2d7400f801a 0x90c2c6828f0ada 0x8ac17883c7003e) (w 0x181c28084bd0b0a 0x42c2c984af0002 0x12c027805b0212 0x132c2d883ef0532)) (q (w 0x15c42ab85550b9e 0x1414b857f0006 0x342b98009002e 0x62b7800b0862) (w 0x177c1c4821d07d5 0x139c2da85b30b5e 0x43c14c8377085a 0x16342c9828f08a6))) (q (q (w 0x161416982dd0462 0x142bf819708be 0x15cc04d8009002e 0x11ac0058431001a) (w 0x661dc8058802b 0x15bc00c80010029 0x3c00284010016 0x19ca000c0050442)) (q (w 0x167c2c283810b5e 0x114c1308007085a 0x15342358007851e 0x16942ce858d0862) (w 0x14c24e82250b36 0xbcc074849f02ca 0xc2b8800f0002 0x5c002800b0afe))))) (w 0x342b9809b0012 0x3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12483756087),(1,157),(2,1523808),(3,4192887227379923081120051868730898941840465945),(4,1523891),(5,1736890),(6,1523893),(8,9408978990559022997529),(9,7859141721854277886048),(11,1523773),(12,117108256874599),(13,17114259552),(23,77078244935472200347459634),(25,1139544861982556256),(28,20937125941656127322554442301927825433),(32,1148543813490909280),(52,828762948696506465),(53,35667148984234000980934681),(59,1499289),(73,7859141721854277910624),(77,119),(85,1148546560591454304),(103,104466222637237),(120,1319008),(124,10805780576),(127,75566497648920365718872218),(129,15704875175),(139,12148056210),(160,1148555358362910816),(167,3837377679276489760821),(168,77078097654304170831134823),(171,12550856806),(178,1387141124380139545),(195,1387164214124322836),(200,1139513522411446420),(214,1148548211335987387),(227,855787295844155546),(232,9408965512751194980455),(245,1139513522411446436),(246,17114701882),(256,16980074679),(262,15302459497),(274,217903743264660562530653118484),(294,14362927207),(298,15301845101),(301,1031441426146705561),(306,1148555360443285600),(308,140200350490720),(318,140200283381856),(335,140204712829115),(356,140203504681062),(360,8191322758109136601190),(370,139104597409979),(386,119311307055200),(393,140204242862267),(394,139102516633696),(406,139103053766752),(408,130306423619642),(413,139103926198368),(426,17114587232),(433,2080893),(440,999917878492004448),(456,5132068673492344190401825829625876),(464,1396146124611698710),(475,9076870068534930358374),(479,9076870065235590168678),(486,15638012006),(504,8744815141316982169778),(510,26296424243129542303260697),(512,2080865),(517,139103590645948),(529,16980074649),(552,17114783846),(554,4612077878327770497053),(560,35667296630261778424963097),(579,139104060407996),(595,14361993299),(644,3984960646212246495285),(650,139104127500388),(654,8560307181928007909478),(660,12550824068),(665,125906699329714),(681,1693418338057363481),(715,1139544860908814523),(719,15301681255),(722,3416373),(728,1387141674270367764),(731,3383607),(743,3547445),(746,1148557009576886460),(786,17047609581),(814,227807566732857313112256561172),(828,1112518865903722660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1661853,get4 s1661853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1661853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x153423580070021 0x16942ce858d0862 0x14c24e82250b36 0xbcc074849f02ca) (w 0x15c400081bf0ade 0x14005857f0006 0x15cc04d8009002e 0x127c0344001801a)) (q (w 0x2400085790366 0x10c41724001800a 0x40f481c10662 0x7a40d685d4800b) (w 0x14540ef8508800f 0xcc2cb83df065a 0x1c2ce849d0013 0x15e40f480030ae2))) (q (q (w 0x2e00280010402 0x164c2cf810f00d5 0x11040ad800b085e 0x162400082010af2) (w 0xf5c1724005800a 0x45c02181cf01fe 0x6440b5843303d6 0x11c40f480050ae6)) (q (w 0x242b840058002 0x8042bc81e90006 0x6e42b9849d0002 0x173c0c34005800a) (w 0x167c02a85530aae 0x10bc2c485730b26 0x15c400284310866 0x542002c4410006)))) (q (q (q (w 0x105c20781e9040a 0xa7c00340098b3a 0x14004859d0002 0x16dc1d040058002) (w 0xff4044803909c2 0x40e085790b62 0xb8c001857100a6 0x15cc2c681e30036)) (q (w 0x11dc13e82050282 0x15c424f83630936 0x166c003c0010006 0x19e40e84005800a) (w 0x4c0498529028a 0x11dc002856f037e 0x127c049813f0002 0x15c4025805d0b12))) (q (q (w 0x15bc0df83df0006 0x164c24d859d000a 0xb7c12d85848013 0x117c2c6824d0b12) (w 0x127c2a68141005e 0x164c00485b10b4a 0xc2b881e30882 0x15bc03b857902b6)) (q (w 0x16741028477000a 0x261f180010936 0x127c2c6804106c5 0x642c2858908aa) (w 0x56c004859f078e 0xc2b880770af2 0x952004c0050ade 0x40b581e50a66))))) (q (q (q (q (w 0x9a2004c0090ae6 0x126c2ce81e5093e 0xa141b8400b8002 0x96c1aa8263060a) (w 0xbc12680ab0b12 0x81424f814101f2 0x424d859d08ee 0x78c284859302b6)) (q (w 0x15e400480030ae2 0x15bc005857300ee 0x108c0004009800a 0x166c002856f0017) (w 0x114413240058012 0xd8c23b8205093e 0x14000800b0b36 0x24003856e8013))) (q (q (w 0x121c164833a800f 0x140e081ed040a 0x4003859b03d2 0x83428e83be8017) (w 0x77c0a781370286 0x164c1ed80f10436 0x103c217833b0392 0xb942438413082e)) (q (w 0x7a423880030ae2 0xbbc00281570af2 0x166c00083150b12 0x36004856f000e) (w 0x161432e82d1094d 0xe440ef80d701b6 0xfc428a81c70856 0xcec196847f07ae)))) (q (q (q (w 0x11140f48471062e 0x56c001857100a6 0xbbc00281570af2 0x166c00083150b12) (w 0x34004856f000e 0xf3408183b68007 0x18941f884610b0a 0x105c20785930392)) (q (w 0xc242840b0826 0x7a4238800d07be 0x140ab8579088a 0x16242b980090ade) (w 0x1c2cd8001062a 0xe000800b0406 0xc20084510625 0x14003859b03d2))) (w 0x80c06740038002 0x1c2cd81e90006 0x2 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h56 h58 h60 h64 h84 h88 h96
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u22 := (R (R (R Z4013 u56 56) u86 86) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u79 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u87 87) u103 103)
  have u15 := (R u79 Z705 79)
  have good : Claims4 f s1661853 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u96 Z1580 96),(R u57 Z2922 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z487,Z2011,(R Z3205 u128 128),Z487⟩,⟨(R u65 Z845 65),Z2258,Z3641,(R u65 Z845 65)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u121 Z2519 121),Z4064,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1727,(R u121 Z2939 121),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z569 u28 28),(R Z2141 u58 58),(R u64 (R (R Z3288 u32 32) u56 56) 64),(R Z569 u28 28)⟩,⟨Z917,Z2342,Z3746,Z917⟩,⟨(R Z1365 u28 28),Z2592,(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨(R u65 Z415 65),Z1765,(R u60 (R u57 Z3001 57) 60),(R u65 Z415 65)⟩,⟨Z688,Z2193,Z3384,Z688⟩,⟨(R u84 Z1011 84),Z2372,Z3823,(R u84 Z1011 84)⟩,⟨Z1447,Z2647,Z1447,Z1447⟩⟩,⟨⟨Z462,(R u101 Z1891 101),Z3105,Z462⟩,⟨(R u79 (R u71 Z751 71) 79),Z2232,Z3563,(R u79 (R u71 Z751 71) 79)⟩,⟨(R u57 Z1245 57),Z2457,Z3876,(R u57 Z1245 57)⟩,⟨(R u22 Z1518 22),(R u22 Z2762 22),(R u22 Z1518 22),(R u22 Z1518 22)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u96 Z1586 96),(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z503,(R u57 Z2067 57),Z3209,Z503⟩,⟨Z864,Z2267,Z3665,Z864⟩,⟨Z1320,(R u121 Z2532 121),(R (R Z4136 u56 56) u120 120),Z1320⟩⟩,⟨⟨(R u84 Z187 84),(R Z1735 u33 33),(R u121 Z2943 121),(R u84 Z187 84)⟩,⟨Z595,Z2154,Z3322,Z595⟩,⟨(R (R Z940 u3 3) u20 20),Z2353,Z3755,(R (R Z940 u3 3) u20 20)⟩,⟨Z1391,Z2601,Z1391,Z1391⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3012 57),(R u65 Z427 65)⟩,⟨Z701,Z2218,Z3390,Z701⟩,⟨(R u22 Z1028 22),Z2380,Z3854,(R u22 Z1028 22)⟩,⟨Z1495,(R u60 Z2661 60),Z1495,Z1495⟩⟩,⟨⟨Z472,Z1905,(R u57 Z3124 57),Z472⟩,⟨Z771,Z2236,Z3569,Z771⟩,⟨(R u121 Z1265 121),Z2476,Z3892,(R u121 Z1265 121)⟩,⟨(R u96 Z1530 96),Z2796,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u79 Z1598 79),(R u121 Z2931 121),(R u65 Z65 65)⟩,⟨Z523,(R u121 Z2096 121),(R Z3258 u128 128),Z523⟩,⟨(R u84 Z892 84),(R u101 Z2304 101),Z3708,(R u84 Z892 84)⟩,⟨Z1337,(R Z2562 u58 58),(R (R Z4149 u56 56) u120 120),Z1337⟩⟩,⟨⟨(R u22 Z267 22),Z1752,(R u121 Z2978 121),(R u22 Z267 22)⟩,⟨Z599,Z2164,Z3328,Z599⟩,⟨(R u88 (R u84 Z997 84) 88),Z2361,Z3769,(R u88 (R u84 Z997 84) 88)⟩,⟨(R u84 Z1422 84),Z2616,(R u84 Z1422 84),(R u84 Z1422 84)⟩⟩,⟨⟨Z450,Z1828,(R u121 Z3036 121),Z450⟩,⟨(R u79 (R u71 Z736 71) 79),Z2222,Z3428,(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u87 87),Z2414,Z3861,(R (R (R Z1073 u69 69) u86 86) u87 87)⟩,⟨Z1499,Z2700,Z1499,Z1499⟩⟩,⟨⟨Z478,(R u101 Z1934 101),(R u121 Z3138 121),Z478⟩,⟨(R u96 (R u79 Z794 79) 96),(R u60 Z2240 60),Z3578,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u121 Z1274 121),(R Z2486 u128 128),(R (R Z3976 u56 56) u120 120),(R u121 Z1274 121)⟩,⟨(R u96 Z1539 96),(R (R Z2805 u86 86) u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u96 (R u88 Z1646 88) 96),(R u121 Z2935 121),(R u65 Z70 65)⟩,⟨Z535,Z2126,(R Z3262 u128 128),Z535⟩,⟨(R u84 Z905 84),Z2330,Z3715,(R u84 Z905 84)⟩,⟨Z1341,Z2588,Z4161,Z1341⟩⟩,⟨⟨(R u7 Z339 7),Z1757,(R u121 Z2982 121),(R u7 Z339 7)⟩,⟨Z631,Z2168,Z3339,Z631⟩,⟨(R u88 (R u84 Z1002 84) 88),Z2368,Z3784,(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z2643,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩⟩,⟨⟨Z456,Z1853,(R u121 Z3040 121),Z456⟩,⟨(R u79 (R u71 Z745 71) 79),(R u60 Z2226 60),Z3456,(R u79 (R u71 Z745 71) 79)⟩,⟨Z1235,(R u79 Z2424 79),Z3866,Z1235⟩,⟨Z1507,(R u101 Z2740 101),Z1507,Z1507⟩⟩,⟨⟨Z482,(R u101 Z1938 101),(R u121 Z3149 121),Z482⟩,⟨(R u96 Z803 96),Z2251,Z3596,(R u96 Z803 96)⟩,⟨(R u121 Z1280 121),(R u57 Z2493 57),(R (R Z4046 u56 56) u120 120),(R u121 Z1280 121)⟩,⟨Z1553,(R (R (R Z2855 u87 87) u103 103) u120 120),Z1553,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 (R u79 Z1582 79) 96),(R u57 Z2923 57),(R u65 Z21 65)⟩,⟨Z488,Z2048,(R Z3206 u128 128),Z488⟩,⟨(R u65 Z849 65),Z2260,Z3651,(R u65 Z849 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2523 121),Z4105,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u84 Z181 84),Z1729,(R u121 Z2940 121),(R u84 Z181 84)⟩,⟨(R Z570 u28 28),(R Z2143 u58 58),Z3317,(R Z570 u28 28)⟩,⟨Z928,Z2346,Z3752,Z928⟩,⟨Z1388,Z2593,Z1388,Z1388⟩⟩,⟨⟨(R u65 Z418 65),Z1773,(R u60 (R u57 Z3002 57) 60),(R u65 Z418 65)⟩,⟨Z694,Z2194,Z3385,Z694⟩,⟨(R u88 (R u84 Z1014 84) 88),Z2374,Z3830,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1469,(R u60 Z2649 60),Z1469,Z1469⟩⟩,⟨⟨Z467,(R u101 Z1892 101),(R u57 Z3112 57),Z467⟩,⟨(R u79 Z754 79),(R u60 Z2233 60),Z3564,(R u79 Z754 79)⟩,⟨(R u57 Z1248 57),Z2462,Z3880,(R u57 Z1248 57)⟩,⟨Z1519,(R u22 Z2771 22),Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 (R u79 Z1589 79) 96),(R u57 Z2928 57),(R u1 Z38 1)⟩,⟨(R (R Z515 u3 3) u15 15),(R u57 Z2070 57),(R Z3210 u128 128),(R (R Z515 u3 3) u15 15)⟩,⟨(R u22 Z869 22),(R u37 Z2278 37),Z3666,(R u22 Z869 22)⟩,⟨Z1331,Z2541,Z4142,Z1331⟩⟩,⟨⟨(R (R Z189 u67 67) u72 72),(R Z1737 u33 33),(R u121 Z2944 121),(R (R Z189 u67 67) u72 72)⟩,⟨Z596,Z2156,Z3324,Z596⟩,⟨(R u84 Z947 84),Z2356,Z3756,(R u84 Z947 84)⟩,⟨Z1392,Z2604,Z1392,Z1392⟩⟩,⟨⟨Z440,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3013 57),Z440⟩,⟨Z702,Z2219,Z3401,Z702⟩,⟨(R u22 Z1032 22),Z2382,Z3858,(R u22 Z1032 22)⟩,⟨Z1496,(R u84 Z2677 84),Z1496,Z1496⟩⟩,⟨⟨Z473,(R u37 Z1910 37),(R u121 Z3132 121),Z473⟩,⟨(R (R Z782 u15 15) u32 32),(R u60 Z2237 60),Z3570,(R (R Z782 u15 15) u32 32)⟩,⟨(R u121 Z1268 121),(R Z2482 u128 128),Z3948,(R u121 Z1268 121)⟩,⟨Z1533,(R (R Z2801 u86 86) u120 120),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 Z1633 96),(R u121 Z2932 121),(R u65 Z66 65)⟩,⟨(R u79 Z525 79),(R u121 Z2100 121),(R Z3259 u128 128),(R u79 Z525 79)⟩,⟨(R u84 Z894 84),(R u101 Z2310 101),Z3710,(R u84 Z894 84)⟩,⟨Z1338,(R Z2563 u58 58),(R (R Z4154 u56 56) u120 120),Z1338⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z1753,(R u121 Z2979 121),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z605,Z2165,Z3331,Z605⟩,⟨(R u84 Z998 84),Z2365,Z3776,(R u84 Z998 84)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z2618,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩⟩,⟨⟨Z452,Z1834,(R u121 Z3037 121),Z452⟩,⟨(R u79 (R u71 Z739 71) 79),Z2223,Z3433,(R u79 (R u71 Z739 71) 79)⟩,⟨(R u22 Z1083 22),(R u79 Z2415 79),Z3862,(R u22 Z1083 22)⟩,⟨Z1500,(R u37 Z2719 37),Z1500,Z1500⟩⟩,⟨⟨Z479,(R u101 Z1935 101),(R u121 Z3142 121),Z479⟩,⟨(R u96 Z796 96),(R u60 Z2242 60),Z3579,(R u96 Z796 96)⟩,⟨(R u121 Z1276 121),(R Z2487 u128 128),(R (R Z4030 u56 56) u120 120),(R u121 Z1276 121)⟩,⟨(R u96 Z1542 96),Z2806,(R u96 Z1542 96),(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R u96 Z1655 96) u128 128),(R u121 Z2936 121),(R u65 Z71 65)⟩,⟨(R u79 Z538 79),Z2135,(R u64 (R u60 Z3265 60) 64),(R u79 Z538 79)⟩,⟨(R u84 Z906 84),Z2335,Z3716,(R u84 Z906 84)⟩,⟨Z1358,Z2589,(R (R Z4163 u56 56) u120 120),Z1358⟩⟩,⟨⟨(R u7 Z341 7),Z1758,(R Z2998 u124 124),(R u7 Z341 7)⟩,⟨Z652,Z2169,Z3351,Z652⟩,⟨(R u88 (R u84 Z1003 84) 88),Z2369,Z3786,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u96 Z1432 96),Z2644,(R u96 Z1432 96),(R u96 Z1432 96)⟩⟩,⟨⟨Z457,Z1868,(R u121 Z3041 121),Z457⟩,⟨(R u79 (R u71 Z746 71) 79),Z2227,Z3469,(R u79 (R u71 Z746 71) 79)⟩,⟨(R u57 Z1239 57),(R u79 Z2427 79),Z3868,(R u57 Z1239 57)⟩,⟨(R u22 Z1508 22),(R u101 Z2742 101),(R u22 Z1508 22),(R u22 Z1508 22)⟩⟩,⟨⟨Z483,(R u101 Z1939 101),Z3158,Z483⟩,⟨(R u1 Z814 1),Z2253,Z3610,(R u1 Z814 1)⟩,⟨Z1282,(R u57 Z2497 57),Z4053,Z1282⟩,⟨Z1564,(R (R (R Z2856 u87 87) u103 103) u120 120),Z1564,Z1564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z1583 96),(R u57 Z2924 57),(R u65 Z22 65)⟩,⟨Z493,(R (R (R Z2060 u72 72) u103 103) u120 120),(R Z3207 u128 128),Z493⟩,⟨(R u65 Z851 65),Z2262,Z3658,(R u65 Z851 65)⟩,⟨(R Z1313 u58 58),(R u121 Z2525 121),(R (R Z4110 u56 56) u120 120),(R Z1313 u58 58)⟩⟩,⟨⟨Z182,Z1730,(R u121 Z2941 121),Z182⟩,⟨(R Z572 u28 28),Z2145,Z3319,(R Z572 u28 28)⟩,⟨Z932,Z2347,Z3753,Z932⟩,⟨Z1389,Z2594,Z1389,Z1389⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 (R u57 Z3003 57) 60),(R u65 Z421 65)⟩,⟨Z697,Z2195,Z3386,Z697⟩,⟨(R u88 (R u84 Z1015 84) 88),Z2375,Z3833,(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1470,Z2650,Z1470,Z1470⟩⟩,⟨⟨Z469,(R u101 Z1901 101),(R u57 Z3118 57),Z469⟩,⟨Z758,Z2234,Z3566,Z758⟩,⟨(R u57 Z1251 57),Z2463,Z3881,(R u57 Z1251 57)⟩,⟨(R u96 Z1527 96),(R u22 Z2773 22),(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1592,(R (R u57 Z2929 57) u58 58),(R u1 Z39 1)⟩,⟨(R (R Z519 u3 3) u15 15),(R u57 Z2074 57),Z3211,(R (R Z519 u3 3) u15 15)⟩,⟨(R u22 Z881 22),(R u37 Z2291 37),Z3670,(R u22 Z881 22)⟩,⟨Z1335,Z2544,(R (R Z4143 u56 56) u120 120),Z1335⟩⟩,⟨⟨(R u22 Z261 22),Z1749,(R u121 Z2945 121),(R u22 Z261 22)⟩,⟨Z597,Z2158,Z3326,Z597⟩,⟨(R u84 Z952 84),Z2358,Z3759,(R u84 Z952 84)⟩,⟨Z1393,Z2610,Z1393,Z1393⟩⟩,⟨⟨Z444,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3014 57),Z444⟩,⟨Z704,Z2220,Z3412,Z704⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R Z2404 u15 15) u39 39),Z3859,(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨Z1497,(R u84 Z2683 84),Z1497,Z1497⟩⟩,⟨⟨Z476,(R u101 Z1932 101),(R u121 Z3136 121),Z476⟩,⟨(R u96 (R u79 Z787 79) 96),Z2238,Z3572,(R u96 (R u79 Z787 79) 96)⟩,⟨(R u121 Z1270 121),(R Z2484 u128 128),Z3951,(R u121 Z1270 121)⟩,⟨Z1536,(R (R Z2802 u86 86) u120 120),Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u96 (R u88 Z1634 88) 96),(R u121 Z2933 121),(R u65 Z68 65)⟩,⟨(R u79 Z526 79),(R u121 Z2106 121),(R Z3260 u128 128),(R u79 Z526 79)⟩,⟨Z899,(R u101 Z2311 101),Z3712,Z899⟩,⟨Z1339,(R Z2565 u58 58),(R (R Z4158 u56 56) u120 120),Z1339⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u39 39),Z1754,(R u121 Z2980 121),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u39 39)⟩,⟨Z609,Z2166,Z3333,Z609⟩,⟨(R u84 Z1000 84),Z2366,Z3778,(R u84 Z1000 84)⟩,⟨(R u96 Z1426 96),Z2641,(R u96 Z1426 96),(R u96 Z1426 96)⟩⟩,⟨⟨Z453,Z1839,(R u121 Z3038 121),Z453⟩,⟨(R u79 (R u71 Z740 71) 79),Z2224,Z3437,(R u79 (R u71 Z740 71) 79)⟩,⟨(R u7 Z1141 7),(R u79 Z2418 79),Z3863,(R u7 Z1141 7)⟩,⟨(R u22 Z1505 22),(R u101 Z2729 101),(R u22 Z1505 22),(R u22 Z1505 22)⟩⟩,⟨⟨Z480,(R u101 Z1936 101),(R u121 Z3143 121),Z480⟩,⟨Z797,(R u60 Z2243 60),Z3589,Z797⟩,⟨(R u121 Z1277 121),Z2488,Z4034,(R u121 Z1277 121)⟩,⟨Z1545,(R (R Z2829 u39 39) u56 56),Z1545,Z1545⟩⟩⟩,⟨⟨⟨Z141,Z1712,(R u121 Z2937 121),Z141⟩,⟨(R Z543 u67 67),(R Z2138 u58 58),(R u64 (R u60 Z3270 60) 64),(R Z543 u67 67)⟩,⟨Z910,Z2336,Z3722,Z910⟩,⟨(R Z1363 u28 28),Z2590,(R (R Z4164 u56 56) u120 120),(R Z1363 u28 28)⟩⟩,⟨⟨(R u1 Z392 1),(R Z1760 u97 97),Z2999,(R u1 Z392 1)⟩,⟨Z678,Z2170,Z3352,Z678⟩,⟨(R u88 (R u84 Z1007 84) 88),Z2370,Z3789,(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u84 Z1434 84),Z2645,(R u84 Z1434 84),(R u84 Z1434 84)⟩⟩,⟨⟨Z459,Z1870,(R u64 (R u60 Z3069 60) 64),Z459⟩,⟨(R u79 (R u71 Z748 71) 79),(R u60 Z2229 60),Z3505,(R u79 (R u71 Z748 71) 79)⟩,⟨(R u57 Z1242 57),Z2435,Z3874,(R u57 Z1242 57)⟩,⟨(R u22 Z1509 22),Z2748,(R u22 Z1509 22),(R u22 Z1509 22)⟩⟩,⟨⟨Z485,(R u101 Z1940 101),(R Z3183 u58 58),Z485⟩,⟨(R u1 Z823 1),Z2254,Z3620,(R u1 Z823 1)⟩,⟨Z1288,(R Z2511 u33 33),Z4056,Z1288⟩,⟨Z1566,(R u57 Z2920 57),Z1566,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 (R u79 Z1585 79) 96),(R u57 Z2926 57),(R u65 Z31 65)⟩,⟨Z496,Z2064,(R Z3208 u128 128),Z496⟩,⟨Z859,Z2264,Z3663,Z859⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2529 121),Z4113,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u84 Z183 84),Z1732,(R u121 Z2942 121),(R u84 Z183 84)⟩,⟨Z593,Z2150,Z3321,Z593⟩,⟨Z935,Z2348,Z3754,Z935⟩,⟨Z1390,Z2597,Z1390,Z1390⟩⟩,⟨⟨(R u65 Z424 65),Z1799,(R u57 Z3010 57),(R u65 Z424 65)⟩,⟨Z699,Z2217,Z3388,Z699⟩,⟨(R u84 Z1020 84),Z2377,Z3841,(R u84 Z1020 84)⟩,⟨Z1494,(R u60 Z2655 60),Z1494,Z1494⟩⟩,⟨⟨Z470,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3123 57),Z470⟩,⟨Z769,(R u60 Z2235 60),Z3568,Z769⟩,⟨(R u57 Z1253 57),Z2472,Z3890,(R u57 Z1253 57)⟩,⟨(R u96 Z1529 96),Z2784,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u79 Z1595 79),(R u121 Z2930 121),(R u65 Z63 65)⟩,⟨(R u79 Z520 79),(R u121 Z2093 121),Z3237,(R u79 Z520 79)⟩,⟨(R u22 Z882 22),Z2299,Z3707,(R u22 Z882 22)⟩,⟨Z1336,Z2553,Z4148,Z1336⟩⟩,⟨⟨(R u22 Z264 22),Z1750,(R u121 Z2977 121),(R u22 Z264 22)⟩,⟨Z598,Z2161,Z3327,Z598⟩,⟨(R (R Z969 u67 67) u87 87),Z2359,Z3763,(R (R Z969 u67 67) u87 87)⟩,⟨(R u96 Z1421 96),Z2615,(R u96 Z1421 96),(R u96 Z1421 96)⟩⟩,⟨⟨Z446,Z1818,(R u57 Z3015 57),Z446⟩,⟨(R u79 (R u71 Z733 71) 79),Z2221,Z3425,(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R Z2408 u15 15) u39 39),Z3860,(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨Z1498,(R u84 Z2689 84),Z1498,Z1498⟩⟩,⟨⟨Z477,(R u101 Z1933 101),(R u121 Z3137 121),Z477⟩,⟨(R u96 (R u79 Z790 79) 96),(R u60 Z2239 60),Z3574,(R u96 (R u79 Z790 79) 96)⟩,⟨(R u121 Z1271 121),(R Z2485 u128 128),(R (R Z3956 u56 56) u120 120),(R u121 Z1271 121)⟩,⟨(R u96 Z1538 96),(R (R Z2803 u86 86) u120 120),(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 (R u88 Z1637 88) 96),(R u121 Z2934 121),(R u65 Z69 65)⟩,⟨Z529,Z2117,(R Z3261 u128 128),Z529⟩,⟨(R u84 Z904 84),Z2329,Z3713,(R u84 Z904 84)⟩,⟨Z1340,(R Z2567 u58 58),Z4160,Z1340⟩⟩,⟨⟨(R u7 Z335 7),Z1755,(R u121 Z2981 121),(R u7 Z335 7)⟩,⟨(R u79 Z628 79),Z2167,Z3337,(R u79 Z628 79)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z2367,Z3780,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u84 Z1428 84),Z2642,(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨Z455,Z1842,(R u121 Z3039 121),Z455⟩,⟨(R u79 (R u71 Z742 71) 79),Z2225,Z3439,(R u79 (R u71 Z742 71) 79)⟩,⟨(R u7 Z1146 7),Z2420,Z3864,(R u7 Z1146 7)⟩,⟨Z1506,(R u101 Z2736 101),Z1506,Z1506⟩⟩,⟨⟨Z481,(R u101 Z1937 101),(R u121 Z3144 121),Z481⟩,⟨(R u96 Z800 96),Z2250,Z3591,(R u96 Z800 96)⟩,⟨(R u121 Z1279 121),(R u57 Z2490 57),Z4045,(R u121 Z1279 121)⟩,⟨(R Z1551 u86 86),Z2843,(R Z1551 u86 86),(R Z1551 u86 86)⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z1726,(R u121 Z2938 121),(R (R Z162 u3 3) u20 20)⟩,⟨Z546,(R Z2140 u58 58),(R u64 (R u60 Z3276 60) 64),Z546⟩,⟨(R Z915 u86 86),Z2340,Z3733,(R Z915 u86 86)⟩,⟨(R Z1364 u28 28),Z2591,(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨Z410,(R Z1761 u97 97),(R u60 (R u57 Z3000 57) 60),Z410⟩,⟨Z684,Z2183,Z3382,Z684⟩,⟨(R u88 (R u84 Z1008 84) 88),Z2371,Z3820,(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z2646,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩⟩,⟨⟨Z460,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 (R (R Z3076 u28 28) u58 58) 60),Z460⟩,⟨(R u79 (R u71 Z749 71) 79),(R u60 Z2231 60),Z3506,(R u79 (R u71 Z749 71) 79)⟩,⟨(R u57 Z1244 57),Z2439,Z3875,(R u57 Z1244 57)⟩,⟨(R u22 Z1517 22),Z2753,(R u22 Z1517 22),(R u22 Z1517 22)⟩⟩,⟨⟨Z486,(R u101 Z1941 101),Z3201,Z486⟩,⟨(R u65 Z843 65),Z2256,Z3635,(R u65 Z843 65)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u121 Z2516 121),(R (R Z4061 u56 56) u120 120),(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R Z1577 u15 15) u32 32),(R u57 Z2921 57),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
