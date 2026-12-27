import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2039369 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 2080903) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 123709085556881) (lf 140203907735727)) (node (node (lf 927837191354318982) (lf 138551351017536) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607889) (lf 68725718605853) (lf 2072827)) (node (node (lf 981871590655615122) (lf 138555109113976) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472885) (lf 59930430971973) (lf 9482770504547611443392)) (node (lf 1017906985415508131) (lf 1630279) (lf 136904835899561) (lf 3260747))) (node (node (node (lf 4630814725) (lf 17046896664) (lf 4630814725) (lf 4630814725)) (lf 130304007577765) (lf 5704818709) (lf 9445818464107209818288)) (node (node (lf 10403094675) (lf 116561655005256) (lf 10403094675) (lf 10403094675)) (lf 103366241058964) (lf 123709890928797) (lf 141304224522429)) (node (lf 8117414155484147122316) (lf 17114341567) (lf 1062977070777794724) (lf 3195149)) (node (lf 95119098552483) (lf 8560226109437932765320) (lf 9224444023324234498218) (lf 3359079))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 6510272597) (lf 2056403)) (node (node (lf 99516339626131) (lf 123159530176596) (lf 99516339626131) (lf 99516339626131)) (lf 12819341467) (lf 140202833862871) (lf 70926889590881)) (node (lf 35736342732825) (lf 141300197744817) (lf 62129454243941) (lf 3408169)) (node (lf 6641602578041397330052) (lf 6241787981) (lf 110016382146554406048989228) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 125356405981236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 91882494582086001678942224) (lf 8120967241) (lf 2023639)) (node (node (lf 7822230220957683957892) (lf 131956428636256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661785629) (lf 1013431976714698912) (lf 141304358904033)) (node (lf 123705863938201) (lf 55530236715013) (lf 62129453998121) (lf 3277119)) (node (lf 15503581351) (lf 8707854109071898083468) (lf 130307497500845) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 105563317338136) (lf 1597573) (lf 1597573)) (lf 11745468587) (lf 132506252353681) (lf 8855513644349823500462)) (node (node (lf 5435957257) (lf 14228676692) (lf 5435957257) (lf 5435957257)) (lf 1482805) (lf 68725718556749) (lf 2056427)) (node (lf 85837127663781805736280084) (lf 103915996946589) (lf 13134568226422340206628) (lf 3195139)) (node (lf 29140078338083) (lf 7896134315035445444742) (lf 132506789159081) (lf 3244369))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (lf 8707709974640019669132) (lf 120960574963908) (lf 974947)) (node (node (lf 29139004465171) (lf 131954818023496) (lf 29139004465171) (lf 29139004465171)) (lf 2015398) (lf 139103053717709) (lf 1139548160517701820)) (node (lf 4228112411) (lf 1564831) (lf 108203214755541699262988326) (lf 3244303)) (node (lf 125905692565667) (lf 12175328519692063703106) (lf 68726792478821) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 138549740404776) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 6510272585) (lf 8121147495)) (node (node (lf 99516339658901) (lf 136353669906516) (lf 99516339658901) (lf 99516339658901)) (lf 104466222497946) (lf 140202699579551) (lf 70926889394241)) (node (lf 35736342700049) (lf 9445602264933595480224) (lf 66528037642343) (lf 3326251)) (node (lf 56627600613411) (lf 5167947789) (lf 132507057873069) (lf 3449251))) (node (node (node (lf 95117487743109) (lf 138550545711156) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 1794139) (lf 13872528070710259417144)) (node (node (lf 88520954912905) (lf 126459138850916) (lf 88520954912905) (lf 88520954912905)) (lf 12953559221) (lf 1859683) (lf 141304224751841)) (node (lf 106113677861009) (lf 125907840344261) (lf 128108608659657) (lf 3473729)) (node (lf 89464347790445215167578120) (lf 1712335) (lf 8855504637150434525356) (lf 1695879)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 14295916691) (lf 1974385)) (node (node (lf 10805715081) (lf 15301640259) (lf 10805715081) (lf 10805715081)) (lf 11363464596172608782356) (lf 123709890978005) (lf 70926889492573)) (node (lf 88521223397517) (lf 1564735) (lf 128108474425541) (lf 3326211)) (node (lf 55528357437477) (lf 5436416069) (lf 7449976939) (lf 3318163))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 4228243499) (lf 120960574849172) (lf 1007699)) (node (node (lf 46732801155093) (lf 14227767375) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023605) (lf 9298167940976811344076) (lf 9445881521099734106334)) (node (lf 12819095707) (lf 17114325151) (lf 128108608413863) (lf 3490077)) (node (lf 125905692598437) (lf 1925325) (lf 62129722662989) (lf 3285391))) (node (node (node (lf 92919001325701) (lf 117659287601196) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446959) (lf 5839069209) (lf 16712130791)) (node (node (lf 117110136316053) (lf 125358687682646) (lf 117110136316053) (lf 117110136316053)) (lf 137451705548954) (lf 53332555735073) (lf 70926084087873)) (node (lf 88521357631641) (lf 581699) (lf 66528037642341) (lf 3522861)) (node (lf 11342766243) (lf 14027432133) (lf 139104396091621) (lf 3219847))) (node (node (node (lf 95118293049477) (lf 13893107776) (lf 95118293049477) (lf 95118293049477)) (lf 97318390276241) (lf 14832853147) (lf 16712122600)) (node (node (lf 10268868744) (lf 17047519332) (lf 10268868744) (lf 10268868744)) (lf 12685058221) (lf 15504023779) (lf 141304224555201)) (node (lf 8265006124671624773776) (lf 125907571875973) (lf 132506789404841) (lf 3178821)) (node (lf 92919941079177) (lf 62127843418185) (lf 62129856897071) (lf 15033171975)))) (node (node (node (node (lf 1409359877) (lf 126454038577176) (lf 1409359877) (lf 1409359877)) (lf 97318390292645) (lf 8043744303020015894674) (lf 132507192074417)) (node (node (lf 14027202705) (lf 16913031292) (lf 14027202705) (lf 14027202705)) (lf 103366241058964) (lf 121510733455517) (lf 14020088513050138345532)) (node (lf 121506840682645) (lf 12953575583) (lf 1062977070778040516) (lf 3514795)) (node (lf 29140078338053) (lf 128106595147913) (lf 16846266603) (lf 3391845))) (node (node (node (lf 581639) (lf 109962437656616) (lf 581639) (lf 581639)) (lf 11879702699) (lf 135254830145746) (lf 2056439)) (node (node (lf 83418980732527781374738436) (lf 16913129596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953443865) (lf 9298167940976408625308) (lf 9445881518900173848766)) (node (lf 1318945) (lf 96718788228421268288241696) (lf 9076843046387410583718) (lf 3178789)) (node (lf 99517413499013) (lf 1925339) (lf 68726792429645) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 138550008840236) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446957) (lf 6510256153) (lf 17114783959)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311925) (lf 123710025212065) (lf 141304359002305)) (node (lf 123705863954585) (lf 1859779) (lf 66527500738601) (lf 3424565)) (node (lf 15503532199) (lf 15906480325) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 1302673) (lf 125357211287616) (lf 1302673) (lf 1302673)) (lf 132503030833297) (lf 9224371956933029675162) (lf 8389615707)) (node (node (lf 10671595675) (lf 17047535718) (lf 10671595675) (lf 10671595675)) (lf 16980091053) (lf 15504007331) (lf 141303419248833)) (node (lf 11476967587) (lf 125908377182341) (lf 136905372803301) (lf 3227975)) (node (lf 97318121808009) (lf 101553310987325458780586000) (lf 140203907735787) (lf 15436144742))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 132506252353737) (lf 140203773485287)) (node (node (lf 1187857) (lf 17047224384) (lf 1187857) (lf 1187857)) (lf 8855301943827497287824) (lf 68725987057749) (lf 17114816747)) (node (node (lf 1286173) (lf 17047683192) (lf 1286173) (lf 1286173)) (lf 106115557073053) (lf 59930430971941) (lf 9482761497348356702400)) (node (lf 1351717) (lf 56630687899719) (lf 128108474212521) (lf 3293515))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (lf 6936768500368374268044) (lf 12544200348022960848916) (lf 9445818464106941382832)) (node (node (lf 115459056894099) (lf 117661166649416) (lf 115459056894099) (lf 115459056894099)) (lf 1556646) (lf 139103322218701) (lf 1153060609606910172)) (node (lf 8117414157133615890572) (lf 140200686117039) (lf 1892455) (lf 3244301)) (node (lf 99517145063587) (lf 1044945627757707400) (lf 1941613) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 126455112319016) (lf 22541666164741) (lf 22541666164741)) (lf 16040452267) (lf 5839167561) (lf 1859795)) (node (node (lf 117108525670547) (lf 125358553464916) (lf 117108525670547) (lf 117108525670547)) (lf 12819194011) (lf 123710025162911) (lf 70926889590849)) (node (lf 53328528777241) (lf 869299194305052832) (lf 66527500755045) (lf 3424553)) (node (lf 8412490009117514285188) (lf 5436448781) (lf 110016824881924623630434348) (lf 3375481))) (node (node (node (lf 1155085) (lf 126455917625396) (lf 1155085) (lf 1155085)) (lf 97318524526761) (lf 6510157849) (lf 2039929)) (node (node (lf 1253401) (lf 136354475212896) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 1153045214564941984) (lf 141304358904001)) (node (lf 106113677893777) (lf 55531042021381) (lf 66527500509225) (lf 3350935)) (node (lf 8486285992611741450374) (lf 663631) (lf 139104127393965) (lf 12886007872)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (lf 11611234467) (lf 1728595) (lf 9372026984762365821102)) (node (node (lf 3288604689) (lf 14362894422) (lf 3288604689) (lf 3288604689)) (lf 33538930286613) (lf 68725718556701) (lf 2056411)) (node (lf 85837127663781805736280076) (lf 139100905971885) (lf 13134550210374361710628) (lf 3227907)) (node (lf 55528894275619) (lf 8486430125394151096454) (lf 136904835670185) (lf 3424597))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 120960574963860) (lf 974931)) (node (node (lf 46732801122323) (lf 136352864600136) (lf 46732801122323) (lf 46732801122323)) (lf 16510337190) (lf 121510330736797) (lf 1153060608667254972)) (node (lf 10805829787) (lf 2089151) (lf 128108608643271) (lf 3260687)) (node (lf 125906229436579) (lf 1695949) (lf 59930565189677) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 17047027752) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8781505959783715651750) (lf 8120967255) (lf 8121147479)) (node (node (lf 117108525703317) (lf 138552693194836) (lf 117108525703317) (lf 117108525703317)) (lf 137451705696426) (lf 9371954918371161129118) (lf 70926621089889)) (node (lf 53330676293657) (lf 1153027620231053472) (lf 62129454243913) (lf 3391789)) (node (lf 56628003282983) (lf 7315628109) (lf 139104127639781) (lf 3473785))) (node (node (node (lf 95118293082253) (lf 17047126068) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849705) (lf 14967087323) (lf 140754200477928)) (node (node (lf 87971199090824) (lf 131956697071716) (lf 87971199090824) (lf 87971199090824)) (lf 12953559213) (lf 6913040483) (lf 141304224751809)) (node (lf 123705863905425) (lf 112713432342661) (lf 128108608659625) (lf 3506497)) (node (lf 89464347826474012186542088) (lf 1695943) (lf 9298240007367613317292) (lf 14227767303)))) (node (node (node (node (lf 1597603) (lf 117657945423896) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 14698602707) (lf 70926084202605)) (node (node (lf 11879456905) (lf 15302418532) (lf 11879456905) (lf 11879456905)) (lf 11363446580124630417428) (lf 139103322218715) (lf 14020102025499227553884)) (node (lf 121506840682651) (lf 174826577051678) (lf 130307766132901) (lf 3350935)) (node (lf 29139809902597) (lf 44535120437257) (lf 7315742819) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 17046929436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 1761367) (lf 1007667)) (node (node (lf 29139004465157) (lf 15033172047) (lf 29139004465157) (lf 29139004465157)) (lf 31339638497305) (lf 8265136760400524181660) (lf 9445881521099734106302)) (node (lf 14966579355) (lf 1581121) (lf 9076870068535266394310) (lf 3522845)) (node (lf 99517145063557) (lf 1794255) (lf 62129722662957) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 123156845821996) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605737) (lf 8120885273) (lf 16712130775)) (node (node (lf 99516339626117) (lf 126458199326806) (lf 99516339626117) (lf 99516339626117)) (lf 1548349) (lf 106390194929471084095471648) (lf 141304359002361)) (node (lf 106113677910173) (lf 1614019) (lf 62129454227529) (lf 3244337)) (node (lf 127004935774371) (lf 14832771277) (lf 132507057823949) (lf 3375485))) (node (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833321) (lf 14967070931) (lf 17181909224)) (node (node (lf 10738671752) (lf 131956831289446) (lf 10738671752) (lf 10738671752)) (lf 12685058205) (lf 15772459235) (lf 141303956250849)) (node (lf 1335331) (lf 125908377247941) (lf 136904835915977) (lf 3227973)) (node (lf 97318121824393) (lf 62128917192781) (lf 13503521126143666798638) (lf 15033491552)))) (node (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 97318390292621) (lf 1744981) (lf 141303419314353)) (node (node (lf 7674638256168252833928) (lf 2080835) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12617949348) (lf 139103053766813) (lf 14020102025498287898684)) (node (lf 6936696433977169445004) (lf 17114341567) (lf 1062977070778040484) (lf 3547567)) (node (lf 55528894341157) (lf 128106595131529) (lf 15906726059) (lf 3424613))) (node (node (node (lf 1122439) (lf 116559507521576) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 135254360342726) (lf 2023651)) (node (node (lf 86321931657363) (lf 2080847) (lf 86321931657363) (lf 86321931657363)) (lf 66524816023593) (lf 1826911) (lf 9408965512754617893054)) (node (lf 35736342749213) (lf 96718788228421268019740704) (lf 9076870068535266164902) (lf 3211559)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 68726792429613) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 17047060524) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 8120868937) (lf 2089207)) (node (node (lf 6641530511650192507012) (lf 17047404630) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35738221912093) (lf 141302345490593) (lf 141304358969585)) (node (lf 123708011454623) (lf 1613893) (lf 57731139051561) (lf 3473717)) (node (lf 11745419427) (lf 13758931085) (lf 132507057627309) (lf 3473789))) (node (node (node (lf 1433745) (lf 126456722931776) (lf 1433745) (lf 1433745)) (lf 106114751733905) (lf 1810525) (lf 17114833147)) (node (node (lf 10537361555) (lf 136355548954736) (lf 10537361555) (lf 10537361555)) (lf 16980091037) (lf 15772442787) (lf 9482770506747171700960)) (node (lf 15235063971) (lf 7822338331541218279556) (lf 132506789388489) (lf 3342663)) (node (lf 792726454291169416) (lf 123709085556937) (lf 132507192090799) (lf 16644104312))))) (node (node (node (node (node (lf 1204357) (lf 94568200896536) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 123709085524113) (lf 140203773452463)) (node (node (lf 2214731785) (lf 13422362691) (lf 2214731785) (lf 2214731785)) (lf 3557187619) (lf 68725987057741) (lf 17114816731)) (node (node (lf 51129505521685) (lf 17047715964) (lf 51129505521685) (lf 51129505521685)) (lf 139101174472877) (lf 59930162274341) (lf 3162371)) (node (lf 29139809902627) (lf 98530627489893313900199942) (lf 136905372803273) (lf 3178833))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488486564) (lf 121510330785989) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (lf 16510337190) (lf 123709890863261) (lf 1153060609606910140)) (node (lf 1302559) (lf 140200686117023) (lf 108203214782563847118798918) (lf 3162383)) (node (lf 125905424130211) (lf 1044949476249747592) (lf 62129722712165) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 131952670539816) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 8120885333) (lf 137455464104146)) (node (node (lf 117110136283283) (lf 126458065109076) (lf 117110136283283) (lf 117110136283283)) (lf 16845889691) (lf 140202833862815) (lf 70926889525345)) (node (lf 35736342732817) (lf 1153027620231151792) (lf 57731273498697) (lf 3457321)) (node (lf 8412526037914533249156) (lf 6241755205) (lf 132507057873125) (lf 3408249))) (node (node (node (lf 24740957921293) (lf 131953475846196) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783085) (lf 8120967193) (lf 8658034807)) (node (node (lf 18143619751945) (lf 138553498501216) (lf 18143619751945) (lf 18143619751945)) (lf 68723570810909) (lf 1153045214564843680) (lf 141304358772929)) (node (lf 123705863938193) (lf 97926090784102505085681668) (lf 132506789404901) (lf 3408193)) (node (lf 1384489) (lf 647239) (lf 9298240007368016167116) (lf 1597575)))) (node (node (node (node (lf 1335431) (lf 109961363914776) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 14430150867) (lf 9372026984762097385646)) (node (node (lf 5436088337) (lf 15033172035) (lf 5436088337) (lf 5436088337)) (lf 33538661720085) (lf 68725718491165) (lf 2072701)) (node (lf 85837127663781805736230924) (lf 139100905971869) (lf 13134568224772871192612) (lf 3252619)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 8855486620552901755048) (lf 3490133))) (node (node (node (lf 11074183301) (lf 125354795368476) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 117112082825364) (lf 974899)) (node (node (lf 29139004497941) (lf 138551887888456) (lf 29139004497941) (lf 29139004497941)) (lf 35737953542185) (lf 139103053717661) (lf 141304358887615)) (node (lf 12819112095) (lf 17114325167) (lf 128108608643239) (lf 3326223)) (node (lf 99517413531813) (lf 1679555) (lf 68726792478765) (lf 3211631))) (node (node (node (lf 92918464454789) (lf 105564659515436) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 6510272537) (lf 7986798679)) (node (node (lf 99516071190661) (lf 17047388244) (lf 99516071190661) (lf 99516071190661)) (lf 137451705696410) (lf 9371950412022486253726) (lf 70926621089857)) (node (lf 53330676293649) (lf 1153027620096835744) (lf 62129454243881) (lf 3440941)) (node (lf 10846892702916925472774) (lf 6241755149) (lf 130307900350637) (lf 3539321))) (node (node (node (lf 112710479126669) (lf 13087801408) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 14832853203) (lf 140754200477928)) (node (node (lf 87971199090824) (lf 136354743648356) (lf 87971199090824) (lf 87971199090824)) (lf 12953559197) (lf 7181475939) (lf 141304224686305)) (node (lf 123708011454617) (lf 125908377215173) (lf 136905372803303) (lf 3522881)) (node (lf 89464347826477860678582280) (lf 1827023) (lf 1957999) (lf 14228185172)))) (node (node (node (node (lf 873787397950718084) (lf 123155503644696) (lf 873787397950718084) (lf 873787397950718084)) (lf 90673421238059478307651620) (lf 14430134419) (lf 111225898279995991999184944)) (node (node (lf 14026940553) (lf 15436636262) (lf 14026940553) (lf 14026940553)) (lf 11363464594523139899412) (lf 123709890977949) (lf 14020102025499227553852)) (node (lf 121506572230805) (lf 1581247) (lf 128108474179749) (lf 3449251)) (node (lf 55528894308389) (lf 4899512329) (lf 7449960491) (lf 3514795))) (node (node (node (lf 73735) (lf 98967321215016) (lf 73735) (lf 73735)) (lf 7449468967) (lf 1108007568553951430) (lf 811059)) (node (node (lf 46732801187861) (lf 15301640271) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119913) (lf 9298167940976811344028) (lf 9445881521099733975230)) (node (lf 14966841503) (lf 96716463925156082222497824) (lf 9076870068535266394278) (lf 3178785)) (node (lf 125906229469349) (lf 1794243) (lf 68727060930637) (lf 3408241))) (node (node (node (lf 110512261111941) (lf 125355869110316) (lf 110512261111941) (lf 110512261111941)) (lf 26941055115281) (lf 6510256201) (lf 2040055)) (node (node (lf 117108525670533) (lf 131955757547606) (lf 117108525670533) (lf 117108525670533)) (lf 35738221977645) (lf 123710025212113) (lf 141304359002353)) (node (lf 123705863954589) (lf 1630403) (lf 62129454227497) (lf 3375413)) (node (lf 11745435815) (lf 15906513101) (lf 132507057823917) (lf 3391869))) (node (node (node (lf 918828891648401540) (lf 117660629778496) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766673) (lf 14967070875) (lf 2056315)) (node (node (lf 87971199090824) (lf 136354877866086) (lf 87971199090824) (lf 87971199090824)) (lf 16980091061) (lf 15369789603) (lf 141303956250817)) (node (lf 2886000675) (lf 117111747289221) (lf 136904835915945) (lf 3342661)) (node (lf 128104984289447) (lf 62128917192777) (lf 13503516619794991923246) (lf 15301640199)))) (node (node (node (node (lf 4630618117) (lf 136349643374616) (lf 4630618117) (lf 4630618117)) (lf 103915460059301) (lf 6241820741) (lf 9445818464107210014928)) (node (node (lf 1204243) (lf 2080963) (lf 1204243) (lf 1204243)) (lf 12617949332) (lf 123709890928845) (lf 141304224653533)) (node (lf 8117414157133615939732) (lf 12953575599) (lf 1044961022799544484) (lf 3178761)) (node (lf 55528894275589) (lf 1044949476249747652) (lf 16846282987) (lf 3457381))) (node (node (node (lf 1368199) (lf 117659019165736) (lf 1368199) (lf 1368199)) (lf 12819243183) (lf 135254830145734) (lf 2023635)) (node (node (lf 99516071190675) (lf 2080975) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023577) (lf 123710025195735) (lf 2105473)) (node (lf 35736342749209) (lf 96718788228420168508112928) (lf 9076870067985174806694) (lf 3227943)) (node (lf 125905692565637) (lf 1679437) (lf 59930162339885) (lf 3539313))) (node (node (node (lf 110512261243017) (lf 105565196386356) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 5704851481) (lf 16577781975)) (node (node (lf 7822122132367603810436) (lf 125359358771296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723839311917) (lf 141302345474209) (lf 141304358969569)) (node (lf 88521223381137) (lf 55530505183301) (lf 66528037642313) (lf 3506485)) (node (lf 127005338427555) (lf 15906611405) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 1302663) (lf 131954281152576) (lf 1302663) (lf 1302663)) (lf 132504104607913) (lf 68725987057755) (lf 16980599019)) (node (node (lf 14698127515) (lf 138554572243056) (lf 14698127515) (lf 14698127515)) (lf 106115557138605) (lf 8634112179769926238370) (lf 9482770506747171700928)) (node (lf 11476983971) (lf 8412634141899923931268) (lf 132506789388457) (lf 3195211)) (node (lf 1044931881915957412) (lf 114912724066449) (lf 140203907735783) (lf 16912539772))))) (node (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 1342130966160039970) (lf 132505178546321) (lf 9372026984762366017742)) (node (node (lf 3288473609) (lf 14227767363) (lf 3288473609) (lf 3288473609)) (lf 3557187603) (lf 68725987057693) (lf 2089211)) (node (lf 51131384602653) (lf 139101174472861) (lf 13134568226422340206660) (lf 3187075)) (node (lf 55528088969251) (lf 127008023060679) (lf 136905372803241) (lf 3211601))) (node (node (node (lf 13221568645) (lf 116558702215196) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488486540) (lf 117112149942421) (lf 1007735)) (node (node (lf 29138736029715) (lf 125357748158536) (lf 29138736029715) (lf 29138736029715)) (lf 2015422) (lf 139103322218653) (lf 1153060609606779068)) (node (lf 4228128799) (lf 1564847) (lf 108203214782563847118798886) (lf 3211535)) (node (lf 99517413499043) (lf 1044949476249731208) (lf 68727060930667) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 136350717116456) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 5839167513) (lf 2023543)) (node (node (lf 86321931657349) (lf 131955623329876) (lf 86321931657349) (lf 86321931657349)) (lf 16845725851) (lf 140202699612375) (lf 70926889525313)) (node (lf 53330676293661) (lf 1153027620231151776) (lf 57731273498665) (lf 3522857)) (node (lf 1368103) (lf 7315497029) (lf 139104396091627) (lf 3424633))) (node (node (node (lf 9887797121270329483268) (lf 136351522422836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849709) (lf 8120770585) (lf 8658034793)) (node (node (lf 2214797333) (lf 17047486560) (lf 2214797333) (lf 2214797333)) (lf 68723570745373) (lf 1153045214430625952) (lf 141304224751857)) (node (lf 123708011454621) (lf 117111747322053) (lf 136904835916005) (lf 3440961)) (node (lf 89464347826477860678582308) (lf 909391) (lf 9298240007368016167084) (lf 13422362631)))) (node (node (node (node (lf 1335443) (lf 13892780056) (lf 1335443) (lf 1335443)) (lf 15772000427) (lf 14698586323) (lf 9372022478413690945710)) (node (node (lf 10805715085) (lf 15033983072) (lf 10805715085) (lf 10805715085)) (lf 11363464596172608782372) (lf 105180088500219139439820828) (lf 68727732019293)) (node (lf 88521223397525) (lf 139100905906333) (lf 13134568226422339960868) (lf 3285391)) (node (lf 24741763391493) (lf 1646665) (lf 1925227) (lf 3277149))) (node (node (node (lf 13221666949) (lf 136349911810076) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 990909030104334484) (lf 1007715)) (node (node (lf 29138736029701) (lf 17047289928) (lf 29138736029701) (lf 29138736029701)) (lf 35737953542169) (lf 139103053652125) (lf 141304358756543)) (node (lf 14966595743) (lf 17114325167) (lf 131407277777063) (lf 3178773)) (node (lf 95119098552453) (lf 1794253) (lf 68727060930661) (lf 3244399))) (node (node (node (lf 110510650499205) (lf 116559775957036) (lf 110510650499205) (lf 110510650499205)) (lf 35737416622121) (lf 8120885321) (lf 17114800375)) (node (node (lf 117108257235077) (lf 123159664394326) (lf 117108257235077) (lf 117108257235077)) (lf 137451571331226) (lf 1843297) (lf 70926620958785)) (node (lf 87046200935750735069642768) (lf 565315) (lf 66527500754985) (lf 3457325)) (node (lf 10847144907794593103878) (lf 7315496973) (lf 139104127639725) (lf 3187075))) (node (node (node (lf 112711552868493) (lf 109964048269376) (lf 112711552868493) (lf 112711552868493)) (lf 106114751766697) (lf 16846135515) (lf 17181909238)) (node (node (lf 10738671764) (lf 138553766936676) (lf 10738671764) (lf 10738671764)) (lf 16980123837) (lf 6778806307) (lf 141304224686273)) (node (lf 123708011454609) (lf 117111478853765) (lf 132506789404873) (lf 3547567)) (node (lf 89464347826477860678565896) (lf 1958095) (lf 62129856929895) (lf 14362402902)))) (node (node (node (node (lf 1089541) (lf 125354526933016) (lf 1089541) (lf 1089541)) (lf 90673421238059478307602444) (lf 14698569875) (lf 111225898279994892218925104)) (node (node (lf 11879587985) (lf 16644595832) (lf 11879587985) (lf 11879587985)) (lf 11363464596172608667668) (lf 139103053766869) (lf 14020102025499227422780)) (node (lf 121506572230797) (lf 12953575599) (lf 130307497435301) (lf 3482023)) (node (lf 55528088969221) (lf 114912455614661) (lf 16040960235) (lf 3375461))) (node (node (node (lf 319495) (lf 105564391079976) (lf 319495) (lf 319495)) (lf 7449600047) (lf 122060220809414) (lf 13651140118577370775602)) (node (node (lf 46732801122309) (lf 16644694136) (lf 46732801122309) (lf 46732801122309)) (lf 66524279119897) (lf 9298154428528259072156) (lf 9445881521099197104318)) (node (lf 999903581619609754) (lf 96718788228421268288241712) (lf 8781695141208057757862) (lf 3277089)) (node (lf 125905424130181) (lf 1925315) (lf 68727060930605) (lf 3441009))) (node (node (node (lf 92919001391241) (lf 136350985551916) (lf 92919001391241) (lf 92919001391241)) (lf 62125695672361) (lf 8120967253) (lf 17114783975)) (node (node (lf 117110136348821) (lf 136353804124246) (lf 117110136348821) (lf 117110136348821)) (lf 35738221977629) (lf 141302345490653) (lf 141304359002337)) (node (lf 106113677910169) (lf 1728707) (lf 66527500738633) (lf 3391797)) (node (lf 127005338443943) (lf 14832738501) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 123158187999296) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607917) (lf 14698569883) (lf 8389615723)) (node (node (lf 50029725442067) (lf 138553901154406) (lf 50029725442067) (lf 50029725442067)) (lf 12684992669) (lf 15772475619) (lf 141303956119745)) (node (lf 11208532131) (lf 125907840311429) (lf 128108608430249) (lf 3211591)) (node (lf 128104447402121) (lf 62127843385361) (lf 132507192090855) (lf 15301927012)))) (node (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (lf 130303739125925) (lf 6241820693) (lf 9445818464107210014896)) (node (node (lf 3422724115) (lf 13422420040) (lf 3422724115) (lf 3422724115)) (lf 12148048020) (lf 139103322218709) (lf 141304224653501)) (node (lf 8117414157133615939724) (lf 12953575583) (lf 1062975421309026468) (lf 3227913)) (node (lf 88255274378863047984037892) (lf 936859236700815496) (lf 15772442795) (lf 3539301))) (node (node (node (lf 1630343) (lf 123156577386536) (lf 1630343) (lf 1630343)) (lf 11745452199) (lf 1108007568553951430) (lf 2056419)) (node (node (lf 117108257235091) (lf 117661971955796) (lf 117108257235091) (lf 117108257235091)) (lf 66524279021593) (lf 140202833862875) (lf 70926889590897)) (node (lf 53330676293663) (lf 106115691421873) (lf 1908841) (lf 3326247)) (node (lf 125906229436549) (lf 5436448837) (lf 68726792233005) (lf 3359091))) (node (node (node (lf 6198790635083801870468) (lf 109963242962996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62126769446929) (lf 8120868889) (lf 2023655)) (node (node (lf 7822230218758660702340) (lf 126458870415456) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723839311901) (lf 1153045214564942032) (lf 141304358969537)) (node (lf 106113677893785) (lf 55531042054213) (lf 66528037642281) (lf 3522869)) (node (lf 15503515811) (lf 14832738445) (lf 139104127590573) (lf 3383707))) (node (node (node (lf 1433759) (lf 136352327729216) (lf 1433759) (lf 1433759)) (lf 132503030800529) (lf 68725718605909) (lf 16980599003)) (node (node (lf 10671579283) (lf 17047617648) (lf 10671579283) (lf 10671579283)) (lf 106115557138589) (lf 1876069) (lf 9482770506746634698944)) (node (lf 15235113123) (lf 8412670172895966150788) (lf 136904835899593) (lf 3244363)) (node (lf 8560081976655523119240) (lf 132506252353741) (lf 132507192058031) (lf 2080775))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a2483c259066d 0x1194409490986da 0xedc00a490b8896 0x24360bc8211076f) (w 0x243e2b881d90405 0x24460b281550101 0xb0e17b82c3044d 0x1f143abc7d70ead)) (q (w 0x24563eb87c49227 0x245e34a86690faa 0x1a8a48cc7150eb1 0x1f043bf491b893e) (w 0x247600083a90e16 0x1db248fc3310101 0x1eec3ce49218e36 0x1424492c75b1247))) (q (q (w 0x4386870a924f 0x1c363e487668e17 0x161c33649298f8e 0x1400781c29257) (w 0x24b60f182a88387 0x1f523d0c7df0f41 0x24c63b2892f8fae 0x1e32499c7d70ec9)) (q (w 0x24643ec49358e32 0x24e61268624926f 0x20249dc71b0f99 0xa3a49ec15b02de) (w 0x2506171893f8336 0xa3a4a1c06b0135 0x1ac0404945831a 0x1dc389872c928f)))) (q (q (q (w 0x1ac11547138ef6 0x252606b82a08e5b 0x20231bc7bf0c6d 0x104421547bf82d6) (w 0x10d24a6c0bf1297 0x1c6c3af494f881a 0x228a4a9c29112a3 0x12541dd495588a6)) (q (w 0x103c3224957894a 0x256e25686a892b3 0xcf24aec40d0871 0x15ac29a495f8282) (w 0x1044322496189e2 0x1f1e3e487c692c7 0xa7219dc2b90675 0x259e06889658602))) (q (q (w 0xa6a4b4c2f50539 0x31414e496b85ea 0x25be49787b492db 0x10ea4b8c6550ce1) (w 0x14542164973881a 0x1e4e3ca87928a2b 0x19b23cac9310679 0x1a92498c6510ace)) (q (w 0x12b435349758cf6 0x1c9c3e8877c92ef 0x19ba4bcc0770752 0x34414e497b8ca6) (w 0x25fe32a866e92fb 0x230446686dd1191 0x260e36b88769303 0x1d343cdc7c90f35))))) (q (q (q (q (w 0x261620880a28e9b 0x19a24c3c0bf0029 0x222400a49898a92 0x262e05f80f09113) (w 0x1a924c6c7570ec9 0x24cc3cc498f8bbe 0x264605e829c9267 0x19a23a5c7d70e95)) (q (w 0x10e23b6c76d1276 0x261c216493b8cb2 0x4324c3c64309ea 0xdfa4c9c2e5090e) (w 0x26561d283a307a2 0x143a4cbc40f0855 0x1d362dd82170e9a 0x1e624ccc1a30535))) (q (q (w 0x143c3da899b8fae 0x9a4040499d8c2e 0x1e6648a8798933f 0x1cca3a7c7bb0e9d) (w 0x1c5c3ad471b8e36 0x245618e82a28e67 0x8f44d0c12d0101 0x24560ea89149347)) (q (w 0x142a18cc3190101 0x269e14989a5924a 0x26a61a983550745 0x26ae190865b0d65) (w 0x26b627585430a15 0x14724d7c1d10551 0x1eec3ed49b186da 0x26d631c82cc9367)))) (q (q (q (w 0x194c1c649b7854e 0x18c434b49b98ca2 0x1db419e46318846 0xe1c32e843a9377) (w 0x19a438b87ca937b 0x26e433849bf8f3a 0x270e2fe86b29383 0xa6a4e2c67b0d45)) (q (w 0x76410049c78616 0xf641eb86a29393 0x196c19882a69397 0x273e4c68296939b) (w 0x69c4e349d1867a 0x274e0d382a0938f 0x19a24eac4f10a31 0xfc4e049d79226))) (q (q (w 0x27664c6833c9383 0x2024edc1a50401 0x6c410249dd8482 0xb6442c49df84e6) (w 0x9ac10149e185aa 0x279616c89d093c7 0x279e32786d30cd5 0x2024f4c315054d)) (q (w 0x26b24f5c323064a 0xc1c35349ed937e 0xfec27349ef895a 0x27ce321842a93e3) (w 0xa8a4fac5850cd5 0xa9a4fbc1d5064e 0xbec35349f98656 0x27f632a82a693f7)))))) (q (q (q (q (q (w 0x27724ffc2630101 0x277616682cf025a 0x26da18cc3170631 0x2412500c0f90652) (w 0x10aa501c6810d0e 0x281e2568a05881a 0x82c1674a098196 0x283607c80809417)) (q (w 0x283e26086590d69 0x247a508c1c70301 0x196c153432d865a 0x284e36986a6923f) (w 0xb2a398c7190e61 0x1df41d44a15864e 0x261607d89848efb 0x10fa50bc1ad0535))) (q (q (w 0x1b644ba443f870e 0x286633082a692eb 0x283250dc36d0a31 0x82450a4a0d8412) (w 0x3e419482cc942b 0x287e50a8081143b 0x18c2510c6330d2d 0x1c5438c87d90f1a)) (q (w 0x1e2a318c7590eba 0x65447647198f92 0x2494147478b90ce 0x18cc433c50b0f1b) (w 0x11d42654a238c5e 0x190c29c41338266 0xb2a23ac387137a 0x165c30582490486)))) (q (q (q (w 0x28963e487d88487 0x1422513c9370d29 0x101c0404a2989d6 0xa0413680809457) (w 0x270e33d89c2945b 0xc84299863f0d65 0x28c620689bc945f 0x1462519c0cf0859)) (q (w 0x28de2e28a3589e6 0x10e2135c26b0101 0x13541ce4a39897a 0x10344a7836d0852) (w 0x12f420984349477 0x17dc27b8532947b 0x29062e3861c947f 0x28b419284c50d71))) (q (q (w 0xc962fe86570c46 0x290e0db83790a39 0x2fc21584d70871 0x15a428e4a45881a) (w 0x1a9a523c4f106da 0x103c2174a498602 0x1c143e7872e9497 0x20205cc0010172)) (q (w 0x4be097872f812e 0xc4c39587b10ec1 0x1241fc431380ee 0x1c1c39a8785029e) (w 0x7bc11980770e4a 0xa6a046c08d03ce 0x9ec1a5470785d2 0x166c1dd476182d2))))) (q (q (q (q (w 0xb8c147478587ba 0x293e18a82cc949b 0x292a528c0b1052d 0x244c1474a4b892e) (w 0x52c3ca869494a7 0x18bc34a4a558d92 0x15a429c4a578a12 0x2966278865d070e)) (q (w 0x8a23dfc1590f7d 0x142252dc2f9041e 0x1e7452ec6990c5e 0x1d6c38a87170fb2) (w 0x1cc11547158eb2 0xea4387878094bf 0x63c0f7470f8f1e 0x1e061b9851e831f))) (q (q (w 0x23e23c7c1d10549 0x1892530c649137a 0x192447c4a638b12 0x299e2bf866a94cb) (w 0x1422534c25d13a1 0x79a535c4eb0b66 0x154c2874a6d838e 0x13ac2834a6f86be)) (q (w 0x29ce4cd874094e3 0x1b3447f4a758a1e 0x29e60a0833894ef 0x1d0a3bfc77f0751) (w 0x1ba4473470d8e1a 0x29f62b2851a94f7 0x7ba3a1c7c90e85 0x914153470d8e1a)))) (q (q (q (w 0x18e4007892d0552 0x24b6375866c8f93 0x297a53fc1d90549 0x1c5c3a24a818bc6) (w 0x2a0e03982288e2f 0x10a2542c5730cd5 0x2a1e32084e707a2 0x220a393c72700ed)) (q (w 0x16bc34a4a89855e 0x2a3617e829a9517 0x1a4c3cec9b30f39 0x9d413280809367) (w 0x2a461c18528951f 0x1472549c1630631 0x3e41644a958b02 0x23fc2d788f0952f))) (q (q (w 0x1d1254cc5870b02 0xd7c53847338e66 0x29c615782968e8b 0x19ca54dc1c70551) (w 0x1e742844a9d8b0a 0x18cc31a8699153f 0x31c05d80149543 0x2a9617f82989547)) (q (w 0x2682553c2f31065 0x268615482a7048a 0x216a23cc49708f1 0xbec1664aa985f2) (w 0x2ab609689fc9557 0x4b41534aaf9206 0x6542aa81ee9563 0x19bc2c286fe9567))))))) (q (q (q (q (q (q (w 0xbc41504ab58ce2 0x2ae623288e6956f 0x198455dc45311b5 0x20845588aad1206) (w 0xa8c0be82d0955b 0x28c00a8639025a 0x2ac431e812b01d2 0x2ab4400889d00a6)) (q (w 0x2ac62298820955b 0x118441087bf11cd 0x2af640088bd08ce 0x220a55fc2d91105) (w 0x2332560c83305ae 0x1fc55e4ac3816a 0x2ab65578aad115e 0x2572557c6550cd9))) (q (q (w 0x112446688db0ca6 0x104c2654abd88aa 0x14ca562c43b087a 0x1aca563c6570bfa) (w 0x1f0438f43318662 0x2b260ec82a88e3f 0x23b9c7c10ee5 0x48a382c7cf0e0a)) (q (w 0x3aa565c06b02ba 0x80a566c15d00ae 0x80e13f805b80b6 0x88a567c20b0301) (w 0x1a5a568c1a10416 0x247a3acc759144a 0x13c45634a25862a 0x1d663ac8290958f)))) (q (q (q (w 0x12d2569c1d914b1 0x146225ac4b9075e 0x157c33444b98af6 0x21da56bc6bf15ab) (w 0xfd430b4ad9944a 0x2b7619082a695b7 0xeb61d683b50961 0x20321dac2ed0599)) (q (w 0x29fa569c81915a6 0xfa43114a7f8656 0x115c56c43e987de 0x1ae431c86b695b3) (w 0x20401d80f28d6f 0x1ae627283ed098a 0x21bc56fc05d01e5 0x1b9426e880908b6))) (q (q (w 0x3cc0b589a095c3 0x196c22d886f00ba 0x1822571c7e310e2 0xfbc2ce82a503b2) (w 0x2b9632d86b70d6a 0x9a457284d50d71 0xc843b0834b04fa 0x267a134cae302da)) (q (w 0x13141a5827d84f6 0x1a1c35a44d589b2 0x1f84407832109aa 0x196c57082691012) (w 0x21d2134cad908be 0x196c35a84c1088a 0xcac56c8a250d0e 0x19a4316894489ab))))) (q (q (q (q (w 0x1f5c3b787c50ebe 0x157c34d87d50fba 0x1af4370887d0b6e 0x289441b82b509aa) (w 0x9a456c82e308f6 0x27ac26286b684d3 0xd4c1aa839c89ab 0x1d7e33089e88d73)) (q (w 0x2b5a3b0c319054d 0x111446d47d5856a 0x203e134875f0faf 0x267e1eb83d30739) (w 0x9a6134880f1105 0x11b6236846b0869 0x212a407c45711cd 0x116c4574ad99592))) (q (q (w 0x57c0b684b495c3 0xf742cb83ba95c7 0xa92572c6230c4a 0xbb44194ae78632) (w 0x2bae2d1852095d3 0x2bb6149873303cd 0x2bbe2b785fd0c45 0x12da1bfc35306fd)) (q (w 0x2bc604d83df00d6 0x46a35cc6b915c9 0x101c4a14ae580d6 0xeac1d984b09287) (w 0x11bc23882cc95e7 0x46c506822695eb 0x12d457a84b107be 0xf742584a0d95e6)))) (q (q (q (w 0x2052506caf5141a 0xb2240ac45708be 0x44c0a980810412 0x12d41818af3141a) (w 0x1cae3d8872a941b 0x82c10d8aa30235 0x3b23d8c0f90592 0xecc25b4aa38082)) (q (w 0xe1c21e43ab8756 0x18f421e43b38cba 0x2d43ac4437886e 0x2406f443d85ca) (w 0x86c4ab811b0022 0xc6407c82c9041e 0x99418181670102 0x1f3c39a40df84ea))) (q (q (w 0x283231ec0770e4a 0x188208cc1630232 0x2a8c0f747258b46 0x1a242cd82ca8e6b) (w 0x28360128af08b37 0x8aa551c5d50a41 0x24c0194a0d941a 0xf5c1e98a0d0432)) (q (w 0x45c07d84b1002a 0x82c3c28113022a 0xb2c1668a1f15ea 0x2bcc1d686870656) (w 0x106c3f1888305ee 0x4641a141178d1a 0x1a3420d8303062a 0x12c60ca88ea8233)))))) (q (q (q (q (q (w 0x46413b845711c1 0x283601e82a28f0b 0x1e1608b83150f0a 0xd2208cc119022d) (w 0x196c1da86fb0226 0xf418a82ab0c72 0xc0c331868d0232 0x4663c28611022e)) (q (w 0xc0c1d687b11029 0x2bcc04081530632 0x99413a868d0836 0x1e1618a82a2875b) (w 0x45c08c83ad007a 0x4661958882822f 0xeb6344820f0595 0x255c08c87b185ee))) (q (q (w 0x21c608b887110da 0xc0c0b383150685 0x4dc08a80ee92af 0x2bc65068080826f) (w 0x2bc403e813701bd 0x106c144834709ae 0x255c1328275062a 0x1cd203ec30302ce)) (q (w 0x1aca06fc0a5051a 0x22f4372865b0d0e 0x21c418a807d07de 0x247c441407d822e) (w 0x1afc47f41178232 0xec07080ea8233 0xd0a09bc00b0006 0xd12146c31505d6)))) (q (q (q (w 0x12d4175834309ba 0x1cd618a868d0836 0x89a438c45f1041 0x1ad248fc3dd07be) (w 0x382237c46f08d6 0x78c0778957800e 0xa9c15180ff0cbe 0x20409b82eb136e)) (q (w 0xa245718137062a 0x9bc346841b0756 0x4de39a827504ca 0x2b8e1758315068d) (w 0x21c2579c15b15e1 0xeac5798ae30dca 0x12d41328275062a 0x1cd409b868d0836))) (q (q (w 0x1a5a03ec07d022e 0x196c42d41378fb2 0x1f44268315054e 0x8340c0407d84d2) (w 0xeae02c894284d3 0xb2a25ac6890595 0x99c04047358416 0x1f7c31b426784f2)) (q (w 0x3ec34582cc8c6f 0x250e13880808fbf 0x27e2571c6350525 0x18d42844af38cb6) (w 0x2be627a818095ef 0x268a57dc6390549 0x8ec1554097812e 0x2bf610682249347))))) (q (q (q (q (w 0x1c2a384c7090001 0x2bfe14382850326 0x2c0632d86870d75 0x1da21ec48b0879) (w 0xa3408b472b8e56 0x19741c38532822f 0x1b9426084e2851b 0xc84371834a9607)) (q (w 0x4ce1f68132960b 0x183a1c5c3550715 0xd541c4460f87de 0xe361aa838c8713) (w 0x13f2266c3ed0999 0xfbc30644fd86b2 0x182e1f7860a8c1b 0xdf2303c3ef0c0d))) (q (q (w 0xd5c20c437d86a6 0x132e1f684ca8833 0x78a304c3ef0c11 0xec02f41e3807a) (w 0x18601d806080bf 0x26e21bdc35306f5 0xfb409749b986aa 0x2a763798a9c825f)) (q (w 0xfe2580c32b1601 0xe41c243f987c6 0x12e01a804a870b 0x17d21b2c34f06c9) (w 0xf9c2f945f587ce 0x73601b81cc87cf 0x277a0e7c037039d 0x150c51445f38afa)))) (q (q (q (w 0x296e2e78a5a93bf 0x80a23cc40f08f1 0xc541da42038b12 0x27061aa89c0876b) (w 0x2a1a23ac65d08e9 0x26a44ca4a87893a 0x261e1ac8986932b 0xc92121c3ef0485)) (q (w 0xfa435c43258dca 0x37e14580de87d3 0x2046c3e30119 0x1ca403b40018e22) (w 0xa2e3c183a880ef 0x1ee21d4c7bb0f45 0x1dbc3a843e38f76 0x1c463b787468d73))) (q (q (w 0x1c82394c7cf0f55 0x1f4438447218fa2 0x1d1e3e8877c8e13 0x1cf23a8c7c10ef1) (w 0x1e44145473d8f82 0x1cfe3b1873e8517 0x23a4c7630e91 0xd6400a40018ec6)) (q (w 0xd4e1a9801486b3 0x521abc3570029 0x227400a435586aa 0x1dbe44980148ec7) (w 0x523bcc8950029 0x21b400a477d9116 0x1e4644b80148f07 0x523d1c80b0029)))))))) (q (q (q (q (q (q (q (w 0x223c00a47ab9132 0x4600883ba802b 0xeea004c0090775 0x1f941dd40138026) (w 0xf941a883848777 0xe161f5838a86a3 0xe321c4c3eb0711 0xfac4dc438b87d6)) (q (w 0xd5601f8354871b 0x11e21ddc7e90775 0x20043b143e58cfe 0x1d8e3fb876e88f3) (w 0x1df23b7c7f90ef1 0x1fb444447798fde 0x1e0e3f187828efb 0x1e8a3c8c7fb0f21))) (q (q (w 0x1ff43d547a38fc2 0x563f980148f57 0x287a1f5c3eb1381 0x2c3e447b985ee) (w 0x236093808c8f77 0x175400980090389 0x71611382230b92 0x1ce43bf85b9033d)) (q (w 0x14ea0cfc7050e16 0x10b229bc5370c76 0x19dc3bf453b8c82 0x1a6c34a8481091a) (w 0xc6454b80808e73 0x104407f80a28f83 0x21042d788448f93 0x99413a87c08f9f)))) (q (q (q (w 0x13404d47d185d6 0x1f9634382ca8fc3 0xca416447e98656 0x77c23c47ed81f2) (w 0xa1c38547ef94ca 0x1a2c1da47f3850a 0x13cc32243b581fa 0x113c23388128fef)) (q (w 0x1fe44aa880c8ff3 0x202e23388ae8ff3 0x112c46d486d9042 0x11943d1488991ce) (w 0xeb4008488b802a 0x82c25a8012911f 0xb2c10581e2896b 0xa8c15386390cbe))) (q (q (w 0xc42f2822a9127 0x9bc1a145e586f2 0xd0c1328892912b 0x225618a82eb112a) (w 0x3ac4fb80570101 0xaa2075c0bf0f92 0x6840e881810c76 0x1abc270463b8416)) (q (w 0xbdc396489789ce 0x9442d389789133 0x2556320842a913b 0x26a617b806b0445) (w 0x26e646e8559107d 0x1944373856d0cd5 0x146c1ec837a9383 0x168c28449f78a3a))))) (q (q (q (q (w 0x2a5e12c8616943f 0x185a535c19114d5 0x443c84b0784ae 0xe1c1cf4b098026) (w 0x19fc2f18b089617 0x2c3635386ab0cfa 0x22542c6511509 0x1aac33e867f0bc6)) (q (w 0x30414e4b0f8d4e 0x2c4e0d3829a9623 0xa42537c5b314dd 0x1d5c4a24b158162) (w 0x1b4c4414b178eca 0x19410b4b198dd6 0x15840f7406584aa 0x2c3c58642558092))) (q (q (w 0x245844b0d916e 0x2c3e2b985349613 0x19c258dc4eb0a51 0xfd44ce4b1d8ae6) (w 0x182a4cec2570b66 0x2c7e2998539048e 0x2c86007800701b9 0x2c8e27885670a35)) (q (w 0x7b2592c24503c5 0x6442844b279536 0x13ac2a385089653 0x2cb60c689d09657) (w 0xa4c29283a90eb5 0xea63a887f306a2 0x1c8a3a8c73303dd 0xc7c54747238ee6)))) (q (q (q (w 0x1a9a597c34d068e 0x26341474b31861a 0x19f42e586a89667 0xda42b48518966b) (w 0x12e61b484b8966f 0x19c239ec73d039d 0x29cc0f44b398afe 0x2cee18f8a2c94e7)) (q (w 0x1dfa59ec305165d 0x168c3514b3f8b62 0x2d0e0dc82989683 0x177c3544b4581a6) (w 0xd5c1ac8644968f 0x1b5c36a88e09693 0x23fc37688e69697 0x260c4414b4b9696))) (q (q (w 0x1b6437888e69307 0x2d360a383388de3 0x1dfa0c3c1870a11 0x17443514b4f8fe6) (w 0x2400887aa96a3 0xa9245cc8b90026 0x2d5632d8b538642 0x7ba5abc0710065)) (q (w 0x63a5acc043032e 0x2cec1a340438086 0x197421f418f869a 0x2d6e0bb82a49677) (w 0xcda5aec4130c89 0xc845074b5f9252 0x22443fa897896c3 0x13bc0c347f5916a)))))) (q (q (q (q (q (w 0x123e387848e830f 0xcf2277c4671141 0x25e20a4c25b0292 0x1ea2387c7ff1136) (w 0x25e2145c5c10516 0x19e4244813d046e 0x1a6c19e83370cee 0x79a2e0c1490d2a)) (q (w 0x1df23d4c235045e 0x2ca2448c0d30182 0x170430a44ed89da 0x9d439645c184ba) (w 0x22bc20184e684eb 0xda4008472d91ce 0xe742fb802706a6 0x77c29983a5147a))) (q (q (w 0x13c42018a59070e 0x200445e88af11b6 0xda6323864b14ca 0x26f2450c25d12bd) (w 0x194c59c48b5882a 0x2d8e2bf897092bf 0xa72335c6530cd5 0x16ec5944b6585fe)) (q (w 0x1a5449b828e96cf 0x2da62d78195126f 0x2dae49187db0d29 0xd2613b83030691) (w 0xa7414d81a71121 0x1f642e04b6d8612 0x1d5c48c83e30eca 0x16bc0ca8a510eb6)))) (q (q (q (w 0x25bc30a45c18572 0x1e563ca869a92df 0x14745b7c6430859 0x19844b94b7186da) (w 0x13b62d584ec96e7 0x14ee29d83d712a9 0x16ae24e83ff09cd 0x10ac5bac02f06f9)) (q (w 0x275e4eb829096ef 0xd425bcc403074d 0x149c29281cb0e26 0x19c39087268e27) (w 0x1c86084810d0252 0x27a25bdc6550551 0xb406e4b7d8caa 0x6b4178829a81bb))) (q (q (w 0x9ae13f826a96ff 0xb32108c17d0421 0x1cd43d54b8181f6 0x67414947ab9702) (w 0x84611f82109707 0x1da25c2c653129d 0x162c3384b8787c6 0x3c40ae80e09713)) (q (w 0x1a045a840e181e6 0x1c36386833c96a3 0xeda5c5c4f10a71 0x9521dbc1a9037a) (w 0x19ba5c6c2b904ba 0x2c944fe4b8f8da6 0x19ae374866a9723 0xcea5c9c73304a9))))) (q (q (q (q (w 0x16cc30a433b8296 0x2e5e4c68290972b 0x2e6632885750cd9 0x10aa595c1951655) (w 0x9c0784b9b892e 0x2e7e27b8644973b 0x10a25d0c0cb01e9 0x169459f4ba3881a)) (q (w 0x2cfe186829c8b4b 0x10dc56281351431 0x2e9e5478344974b 0x2ea632f81df0555) (w 0xa7a5d5c2dd066d 0x1e7434d4bad81a2 0x60c1698509175f 0xa7a5d8c29f053a))) (q (q (w 0x1abc1534bb38376 0x2bfc14846af886e 0x19dc34a4aff852e 0x94444e8979176b) (w 0x22762d38bb484a3 0x6542878a2316d5 0x15542e04bb5855a 0x16a43bf45c18d8e)) (q (w 0x2ee63178692976f 0x2eee32a85810cd9 0x58c0a98319174d 0x16bc0ca8a28974f) (w 0x2ef657b828e9453 0x29c414780af0fe5 0x29423d842a977f 0x24ae32a892a9783)))) (q (q (q (w 0xcf25e1c7a907cd 0x19c25e2c25b029a 0x1dfa5e3c6510ace 0x1a5c34a83cb08fa) (w 0x2f2e33c86969793 0x19ba5e6c5810ce1 0x19b25e7c64f0dba 0x2e225e8c64f0db6)) (q (w 0x24bc3a04bd38ca6 0x2f5e065843097ab 0x2c725ecc35b0851 0x2f0434b4b1d8ca2) (w 0x1b2419e4bc18522 0x16b434a4bdb8296 0x186426a45ad8cee 0x19a226ac281145a))) (q (q (w 0xcc230cc6490a9e 0x2b1a198c5fd0cae 0x22430b4ac78aca 0xcc45154087810e) (w 0x54c040408995de 0x17dc27b85349457 0x17dc27b828c8a6b 0x28ae0b18a2a851b)) (q (w 0x2bbe25785d70d51 0x9825eec56513a9 0x62c38542618336 0x9860ca826097bf) (w 0x2f8614786350a15 0x19a25f1c0a90521 0x18d42ac819514a6 0x195c4e14a538c52))))))) (q (q (q (q (q (q (w 0x197c1524be58daa 0x8b42934be783b2 0x1a04353422d845e 0xd6c4d28296845f) (w 0x26962158429014a 0x142c28483c706c9 0x181419186b297d3 0x2fb6510828e97d7)) (q (w 0x1dc6382877106c9 0xd6c0528ae30a15 0x222571c4290856 0x195c4e18a2d0646) (w 0x1d82044c67b0662 0x18cc34a43238cbe 0xcc60cd85bb149a 0x1a54240848d176d))) (q (q (w 0x18cc1428a210e16 0xa5c14780a90166 0x12045e5476185ca 0x2ede32b8bea9387) (w 0x76432f820315cd 0x2b9e320842e8407 0x2f2e33b85a90d29 0x36a5f5c3091291)) (q (w 0xa6a06dc0110012 0x9140c04bef8356 0x1a2c45c42418482 0x4ac3974bf18d02) (w 0x172c2ee8b088e5f 0xab419b4bf3916e 0x2fde16c8bf584ba 0x6dc0d283550a71)))) (q (q (q (w 0xb5c44041b789e2 0x8f44a14bf985ca 0x7f404982009287 0x1b2436888fc8403) (w 0xacc4044bfb9106 0xabc4014bfd855a 0x78a5fecbfd106e 0x8c0794bff800e)) (q (w 0x1840794c0181de 0x12fc34286b49807 0x301e2c58970980b 0xa62307c5970c1d) (w 0xabc4404c098612 0x1b7c37a88fe9817 0x2a26544886a981b 0x303e27585410a11))) (q (q (w 0xc541a24c118b5e 0x10a406283529827 0x92c5154c158856 0x1b6c43e424b8686) (w 0x2b22606cc0d1106 0x11644734c178caa 0x2164369885a9833 0x96458c888090b3)) (q (w 0x1b4c47f4c1b90b2 0xcac4fe4c1d91fa 0x1d8c060882c983f 0x308e179829c9843) (w 0x213a612c311054d 0x1b4c466484f96da 0x6cc23c4b6d9196 0x30a64b68c278346))))) (q (q (q (q (w 0x2262615c32b0549 0x190c2174c2d84e2 0x3042617ca4301aa 0xa925b5c5af16d6) (w 0xaa2618c1d5065e 0x302c4344c33807a 0x10ac1eb837c9817 0x2ebc2834c35885a)) (q (w 0x10b4215835b08f6 0x12ac24c8008986f 0x290c1bc8c2f09e6 0x20b40698c20985f) (w 0xd741b0891c9843 0x15142758a9086bb 0xbdc07d812086c3 0x161e2c386709523))) (q (q (w 0x19c258dc5451635 0xe1421d46538ca6 0x1954329840d0aea 0x66c2d98c0e9873) (w 0x75419382a49877 0x30fe18c8a18987b 0x1a921c4c03f0711 0x15ac5c54c418b96)) (q (w 0xdb42c18a349717 0x310e2c18518946b 0x8aa622c3150549 0x197c5c54c478bbe) (w 0x11cc2654b8b83b2 0x44c0804473826a 0x87c166809b07c2 0xc4012821d0432)))) (q (q (q (w 0x235a002c069000a 0x2ed2034c8c9081a 0xae4450421d8b5e 0x228600b8478843f) (w 0x22f4009801108f1 0x124424e8012976b 0x42e1e7810a9893 0x3c21e7c5cf0d49)) (q (w 0x2ab40b84c4b80ba 0x2ab61b6842c82e3 0x11e2626c09500bd 0x83c1674c4f9622) (w 0x314e048806098a3 0x24ae47f8c0d1255 0x265406681b3053d 0x3bc0b08832932b))) (q (q (w 0xa3a62ac0a5016a 0x5845604c578e66 0x11ac2664ac182da 0x316e2bf88f098b3) (w 0x2ed262ec17d03c5 0x11e25dac8bd0012 0x48c08e807101f6 0x6a457e4c5f85ee)) (q (w 0xe1601f838495fb 0xe321c5c03f0715 0x1a245f8438d807e 0x1f2605f87c897e3) (w 0x260a45bc8b71611 0x35c44849838de2 0x2c262e88bdc9123 0xaa2146c56f0519)))))) (q (q (q (q (q (w 0xc0c13a4bdd8cc2 0x12e62e984b884eb 0x29f259bc4f1166d 0x198421d4a7d89e2) (w 0x30c632d8c3098c3 0x2bf22a2c5450e89 0xae40a447458b9a 0x6de2b581b68293)) (q (w 0x26820b8c09102e1 0xbb43e049a19866 0x1c3e45d870e8f83 0x2223d5c2f70f55) (w 0x186c26a40898daa 0x186e1a7877089ab 0x2e9a3b8c54d1451 0x197c15443038606))) (q (q (w 0xd761a7835c9453 0x179210ec2d90439 0x15844ce402b8056 0x94612f82508bcb) (w 0x97e2f383b10bd5 0x3aa2f3c65f1591 0x1b1c10e40eb8016 0xae1ba802a843b)) (q (w 0x9422f2c1910bc9 0xdb45b742518d8e 0x2dbc28c45eb9436 0x2bf63218518933b) (w 0x22e25b7c0fd0241 0x2b3a5d3c5db0b92 0x53a631c4f90342 0x195c517463d8c7a)))) (q (q (q (w 0x64c0c2870a945f 0x31962c28670830b 0x19a2611c0c91845 0x121434d4c678d86) (w 0x2efe16c8bbe98d3 0xb320cfc195033d 0xb3a635c68b01fa 0x3f408f4c6d8d12)) (q (w 0x31c60dd8bea98df 0x31ce31183d50c3d 0xb222f2c35f0bc9 0xc6c3f24c75862e) (w 0x14243148ad68fcb 0x31de2af879b0f8e 0xbdc07e868b1415 0x177c33f86a89417))) (q (q (w 0x2cc3f94c79861e 0x24bc510829098f7 0x23c03a4c7d8eae 0x23ea03ac11d0242) (w 0x1b8648188e30dc2 0x31fe44186dd10ed 0x1fc63ff86dd0fe1 0x216a640c6270d29)) (q (w 0x1a9a641c8570dba 0x2742642c6a507ba 0x1f02643c0ad0282 0x5dc0be81dd1352) (w 0xd9c25584288f83 0x16bc53a82549913 0x21e441b8bfd0ab6 0x2024437885d1102))))) (q (q (q (q (w 0x16bc287425590fa 0x218416c829694eb 0x322e3ab899b14ea 0x2e3442f821d114d) (w 0xa5a42fcc8b0e82 0x22a416c80490ea2 0x206a3a8c85f10ca 0x8764038817043a)) (q (w 0x87610e82b90ea1 0x1d46475855b1151 0x1d442aa8561114d 0xa5a10ec21d0ea3) (w 0x154c53a885f924a 0x21044228bfd05b2 0x87610e88351072 0x1d043ab899b15c5))) (q (q (w 0x23f43a88c0b171a 0x207c456886911de 0x2a3c12a821d1092 0x60c0d0824d04ce) (w 0xf641b98a83044e 0x32c06b842906b6 0x12ac03980f9014a 0x12d416486810a76)) (q (w 0x3450582f70e6a 0x1954322421d8416 0x25c08f82c504ab 0xf6c541822702f6) (w 0x1c1be83d907ae 0xf6e10582f7001a 0x12ac08a8c6d0025 0xbdc61a83db0852)))) (q (q (q (w 0x87410580071416 0x12ac2e68012822b 0x13d40d484290a3e 0x8a4098894687b7) (w 0xdcc00985cd18da 0x6a427a824107b6 0x282c17b821d022a 0x210a08ac20b001a)) (q (w 0x87642088450a82 0xf6e2a3855511e5 0xf6c474854d11d5 0x1a2412a421d843a) (w 0x454644801309f6 0x178400942559416 0x14ee0d38bea87b7 0x71611385db0389))) (q (q (w 0xc9c0bb89a90101 0xbdc00687ed0552 0x173c00947518416 0x12b435488698bc6) (w 0x229e50582f70d02 0x2024a3c6ff0cd9 0x31b41208c898262 0x26a4039801309f6)) (q (w 0x282c17b81a115a2 0x1ee24d4c20b001a 0x1cc03580130d12 0xe22645c00d1416) (w 0x1914121853d081a 0x32360bb8b7a8487 0x322c10582f70446 0xf6e2e683da991f))))))))) (q (q (q (q (q (q (q (q (w 0x47c63684ab0025 0x32461058a0b05ee 0x90a649c40d04a9 0x19b264ac4f903be) (w 0x1fa437f8c950b1a 0x195450582f707b6 0xb1410587d1114e 0x99c11e808104e2)) (q (w 0x322c04b8c910262 0x8a2647cc8f001a 0x322c1058c8f191a 0x9744704c8f85ee) (w 0x2d6c1114c95907e 0x6a42f08780992f 0x323e64789fc8f03 0x282c13389a90389))) (q (q (w 0xb3c0988c8b001a 0x326610582f70596 0x1d944cd877111e1 0x16343384c9b97ee) (w 0x88c0bb8242993b 0x202121c20b044e 0x25c11e84e10132 0x4c400684cd0486)) (q (w 0x90e10582cb059e 0x13860d483db0451 0x195419582431939 0x326432184a11926) (w 0xb2c64584e10a76 0x82c64781150c82 0x202121c2f71416 0x68456882710482)))) (q (q (q (w 0xb3c64581310486 0x45432186410596 0x45610582f7001a 0x90621384250245) (w 0xe9c1cf85730715 0x20404980990482 0x1d42120c097047a 0xb3c09882410caa)) (q (w 0xb2c645800d1926 0x45412a820b0c82 0x1194480411585ee 0x326a120c8e5103e) (w 0x220c43588f917f6 0x212c12088e711fe 0x90e34089768483 0x9040ae83270101))) (q (q (w 0x2442120c12d0622 0x2a4c1958241064e 0x14ec04b89a9038a 0x82c64584e1022a) (w 0x90617b800d1416 0x220c12acc9b10d5 0x2fdc63b8766884b 0x23a4431887b055a)) (q (w 0x1e644ef4751884a 0x23ac47982ad18ce 0x4643a8886510fa 0x212c481890514ca) (w 0xc54188832b043a 0x207e17b82430ea3 0x23b447d85af1201 0x26a625583e092ef))))) (q (q (q (q (w 0x1fa430685a10026 0x1f144cd850b06b6 0xaec366861909d6 0x16bc424888111ee) (w 0x1f44114817b043a 0x4c411e80810132 0x32644bb85a3044e 0x14ec1208c91058a)) (q (w 0x282c1058c8b09c2 0x2a4e08a82f7001a 0x1afc30c892917e9 0x23a41568bfb85b2) (w 0x2184477884110f2 0x89c3e883111526 0xb1464c89770b46 0x138429d82411922))) (q (q (w 0x34505820b1916 0x1862549c11505ee 0xab416c86c316be 0x23f4432887d11e6) (w 0x1f444bb8a93108a 0x207c2d18227049a 0x82c2708311022a 0xb1464c800d1416)) (q (w 0xbdc12182411922 0x219240fc53b1916 0x23a2258c8450962 0x654477887917f6) (w 0xcac4354845856a 0x319a422c311108a 0x192415883371252 0x210c41b86bf05b2)))) (q (q (q (w 0xc4442288351092 0x20d43c58846906b 0x88c12687d10962 0x45410e881f0306) (w 0x34505820b09c2 0x90464882c51932 0x14ec64582f70486 0x207c4a18ad0903f)) (q (w 0x90c1208c910262 0x90664582f7001a 0x25c11e8c891921 0xbdc0068ad104e2) (w 0x128444b481f9916 0x20404c87030dfa 0x324416281311932 0x14ec04b823d0fa2))) (q (q (w 0x82c64588a7022a 0x1d4204bc241001a 0x88c0e285a30306 0x45429d8097044e) (w 0xbdc505820b09c2 0x25e64588a7103e 0x1cd431c8a8f192d 0x3450584b500e6)) (q (w 0x82c17b82c901f2 0x1cd43438902838b 0x45604b811505ee 0x1cd2120c4ab12a9) (w 0x244c53842c59406 0xaec16c8c67032a 0x220c43588210dfb 0x714162868714ca)))))) (q (q (q (q (q (w 0x12d412080a50196 0xbdc04b87351416 0x23c408a854f0a76 0x282c25a87810d0e) (w 0xbdc04b87350c7e 0x20642ac86fc8e07 0x1c0c474886310f6 0x29406581c5058a)) (q (w 0x14ec08a8a650482 0x282c25a87810d0e 0xbdc04b87350c7e 0x2b4413889fe822b) (w 0x45442581c5801a 0xb24343807301f2 0xbdc04b8735096a 0x212a04bc20b1416))) (q (q (w 0x318a08ac20b0fd2 0x2bec39a424183a6 0x6c1c9861a858b 0x1bf60ef80968037) (w 0x295a381c7e91209 0x2fd43b2899b125e 0x1d4616c85550d8e 0x25e04b86fd1451)) (q (w 0x241237ec7e911fd 0x207e113881990d2 0x282c1058c8b0fa2 0x8a241ac2f7001a) (w 0x282c1058c8b1032 0x12bc354481985ee 0x116c58588ae908b 0x1834432c44511b6)))) (q (q (q (w 0x21141bf80130b42 0x8f414180930132 0x18444828a030596 0x8840d0817b106a) (w 0x82c64584e11032 0x25c17b80071416 0x322c40f8097119a 0x1fa417b8a0b0416)) (q (w 0x1bf2049c2f70416 0x8a40d386811932 0x8861058c8b05ee 0x23f440cc7ed04cd) (w 0x82c64582270442 0x88604982f7001a 0x8844348ba711f9 0x2e9a049ca0b0126))) (q (q (w 0x2dec380422190d2 0x4c2d086a50d5a 0x5dc50584a7095e 0x1a0411482cb02f6) (w 0x3464582270fa2 0x1a0435482f70416 0x323448046ad85ee 0x322c10582290126)) (q (w 0x1832049c6ad05ee 0x82c381460d8fd2 0x282c049886905ee 0x88440c82268127) (w 0x3450582f70126 0x220a049cc8b0416 0x11ec4d942218d8e 0x28ac18b82c48d5b))))) (q (q (q (q (w 0x3410587d10f82 0x194458742c585ee 0xb1616288948e07 0xa923e0c1df1451) (w 0x1f6452b42a58492 0x20663ad89191246 0x88c0c0823b0505 0x23a43a888628303)) (q (w 0x1d443f484248ea3 0x12d41888183034e 0x24c36383330b46 0x82c50584e10f82) (w 0x1d4240fc2f71916 0x1d463638333084a 0x954474819510c5 0x1fa414d875104ab))) (q (q (w 0xc4427087c1103e 0xbdc645820b096a 0x24c3638a0b0b46 0x31b407c81c5022a) (w 0x4c17b8c8b0416 0x4c2e486fd1416 0x45617b8a0b0416 0xbdc25a831510f9)) (q (w 0x45450580130b92 0xbdc18a84b48dfb 0x884212481f9416 0x1f0443d87e9084b) (w 0x82c64584e1103e 0x282c25a83110126 0x1bf637e811505ee 0x1f4443c819510b9)))) (q (q (q (w 0x207e17b81830446 0xbdc08a87e91105 0x69c11187d10416 0x82c17b800d0dfa) (w 0x1f9442546fd9916 0x71408a86fd106e 0x282c0098c6d01f2 0x45617b8c8b0416)) (q (w 0x99c11e87c10c19 0x3e408a82270b42 0x12d427d8c6d0d12 0x282c1058c8b0026) (w 0x23a208ac2f7001a 0x8f664d87510b5e 0x1f4411181770495 0x82c17b8c8b001a))) (q (q (w 0x21ec212887c8497 0x12d611088fe884b 0x23fa125c3150495 0x109642584250ea2) (w 0x8844258255103d 0x8f443042218962 0x220c25a88ff0b5e 0x2c4c110884b084a)) (q (w 0x282c27086070496 0x4541d88093001a 0x82c3f681c50fd2 0x89a110c2f71916) (w 0x238211ec2670bb6 0x956463881b08b2 0xc4439a8639192d 0x4543f6823d0442))))))) (q (q (q (q (q (q (w 0xbdc006820b1916 0x16864d1872e884b 0x16bc3fa847f1185 0x1a5c44e80850466) (w 0x1f640f781e70d2a 0x49c3ad89190e2e 0x48c05289e5052e 0xb64188800d0b42)) (q (w 0x93425a888310d6 0x220c47f886b055a 0x224a10ec21d1096 0x18fc0c1818100f6) (w 0x92c11083110e6a 0x45411e83b10c0e 0x322c3f487ed038a 0x606006820b05ee))) (q (q (w 0x8741ee8b5b0451 0x7141de80970302 0x18e41648a0b09c2 0x88418887350cea) (w 0xec4303824b084a 0x322c08a87ed047a 0xbdc10587e9001a 0x3617b8b130126)) (q (w 0x7445bd41158f82 0x1ba425386a68303 0x6543c68b2a838b 0xfbc58088bc843b) (w 0x63410a422187da 0x26fc4ef424b84a6 0x37414e43bd8a86 0x2d9206ec3010536)))) (q (q (q (w 0x94c5ed43ed81ae 0x109616b8b4c87df 0x612270c18d052d 0x2a922d0cbc9014e) (w 0x33414c45db8192 0x183620883568c0f 0x145437ec1ab037e 0x14560688671053e)) (q (w 0xd0a3a8cc7b052d 0xb7c10f478d82be 0x16d4246869a8fcb 0x1fb612e83368fd3) (w 0x31a23fac5b50d35 0xb54483481f8b6a 0x211617c86a8906b 0xaa242ec6e90cdd))) (q (q (w 0x18a45f448618c8e 0x12ac24c88b890c7 0x2da244bc8cb1062 0x229e313862d05b2) (w 0x22f63168b330679 0x2b416b8b97043d 0x7ba463c2b30c5a 0xe72483c62d18ae)) (q (w 0x4da494c56f0806 0x254a09bc91908f6 0x24402f4943815a 0xe941b583d713e2) (w 0x100c51e8929116e 0x17e1c3856f051a 0xb1c1ea809b0f71 0xb401182230456))))) (q (q (q (q (w 0x47c05087910006 0x4540b384a50246 0x1ec41da88b700e6 0x2ca21ebc221062a) (w 0x27524d1c5b30aaa 0x155428449b386e2 0x268e31489a2937f 0xa4a4f2c64713d1)) (q (w 0x6542aa85af124e 0x28124ffc6290c5a 0x29428486ad8d5a 0x6542aa89ff0b5e) (w 0x18a4313887510f2 0x2941ad89a69417 0x18b45028429134f 0x10aa514c40d0c52))) (q (q (w 0x18a43168429134e 0xb941eb882e934f 0x276458a43d785a6 0x10ac4e58b7493b3) (w 0x281c4174a938852 0xa8a503c0a5015a 0xbc21543418682 0xbec1214aa58852)) (q (w 0x14341ad843095a3 0x223c0048b4895f7 0x2d22447c221075a 0x2bd400880090776) (w 0x2afc4824b0b8442 0x20c416c8824957f 0xddc2904b0f97f2 0xdd42184377837a)))) (q (q (q (w 0xb8c4264b2981aa 0x48a599c9e11102 0x1cc111891f005a 0x6542d78508923f) (w 0x216c1718904969b 0x2d7e2e78bb496b7 0x2dd647b82d910f5 0x286a493c927051d)) (q (w 0x24425cbc4f10baa 0x88404049118442 0xc6611083188103 0x27723dcc2210f71) (w 0x88419249dd8442 0x24f6110893c864b 0x28b23dfc2210f7d 0x8845624a2d8442))) (q (q (w 0x268611089a0958b 0x2bc2133c22104cd 0x8844f54af18442 0xcb6110832c93d7) (w 0x1f42009c2210025 0x88454747d18442 0x3ae11080ea951f 0x22008c2210021)) (q (w 0x88459e40098442 0x63e110818e967b 0xc8a135c22104d5 0x88459743238442) (w 0x2261108088965f 0x1352515c2211455 0x8845d244d58442 0xc0e1108302974b)))))) (q (q (q (q (q (w 0x30ba101c2210405 0x88461f4ba78442 0x36e11080da97d3 0x25a397c2210e5d) (w 0x88404940978442 0x2fe61108c488127 0x21a21edc22107b5 0x88413e48698442)) (q (w 0xb1611082c484fb 0x3211ec2210479 0x88408a400d8442 0x8862068908822b) (w 0x6545144bfb8942 0x2e8c322851111e2 0x14fc32384a1081a 0x12d446388fe8a23))) (q (q (w 0x2bf44844c2f9106 0x24bc5e44c3f86da 0x29545ed85a70eca 0x2214454818504ba) (w 0x1f9e313889f0fce 0x221612e81951179 0x276244fc8fd11de 0x23f647e88cb04ba)) (q (w 0x1d5c49785a10521 0x2f6c45e85a70eca 0x22c43f5888714aa 0x23f412a845904ba) (w 0x38c313862d0296 0x3f41bb80088b43 0x28345c082cd1692 0x1a1c08a87b105ee)))) (q (q (q (w 0xc442d185b710a6 0x1d9c3ec8bf50d2a 0x2c5421e89191056 0x168446088e511c2) (w 0xdde313862d0c8e 0x20fc2d3c4591075 0x1164439437786ee 0x16862d085a68fd7)) (q (w 0x238441f88a711b9 0xdde1bb85a111ca 0x169e468864d11d1 0x221e46f864d119d) (w 0x210e421864d1079 0x22c6479864d11a9 0xa4405384630fcd 0x2f6c45e87650eae))) (q (q (w 0x1b1c308862d0296 0x28440f647e784ba 0x24bc5e048e9841a 0x23ce313862d0eae) (w 0x30dc3ee80a512a5 0x21043e78c8111fb 0xa3c09b8a288f9f 0x23ac25888b1026f)) (q (w 0x12c614486270c5a 0x189c3168195026d 0x21061828974826f 0x210442948eb8b46) (w 0x193443d484191ca 0x16bc10e495390ea 0x25d6316887910f6 0x27660a586d10679))))) (q (q (q (q (w 0x28460c68253120d 0x2da25e0c25913b1 0x3126313862d0d8e 0x236c41984ad1451) (w 0x2c640ca864d118e 0x241447888f90566 0x225a62bc6bd1096 0x2784514832b0f62)) (q (w 0x65444f883111b2 0x23bc0a588c70c9a 0x220442488f71816 0x15cc62b86d30dbe) (w 0x19c460e853f0afe 0xa243238b6d18ca 0x191c33848318d7a 0x29435688da9093))) (q (q (w 0x16bc4ff864d0ee2 0x23fc47888f90566 0x1ab6313884b119a 0x30344398a0b106d) (w 0x1af45ba82d90c9a 0x2da445847718d1a 0x189c31688430b4e 0x276412e87ce8b4f)) (q (w 0x12c420688f30eca 0x133c314862d0b42 0x20da258c5a70d1a 0x1dc42588c0d12ea) (w 0x161435686df17fa 0x212429f857f0ae6 0x12c635e80e31062 0x224a2d0c64713f1)))) (q (q (q (w 0x1a1c195884d142a 0x12c622c84b08b4f 0x1f3e36986dd11c9 0x4da418cc1d18ae) (w 0x20fc44388dd0ee2 0x1ab436f86dd17fa 0x14fc2bf85731062 0x191c4c08c650ce2)) (q (w 0x4de35e866301c6 0x1ab63e78a7b1209 0x19c447f85c118b5 0x1bdc3798883157e) (w 0x226c45d884b11ce 0x1dc6356868d0fe2 0x17041bb857f11b9 0x20fc459888d05b2))) (q (q (w 0x1b745fe8c7f04aa 0x1a343b886df0db6 0x1fc409b841b0d5a 0x1af407186470962) (w 0x95623188ae826f 0x12c63568377826e 0x12c436984631159 0x236a258c1370d5a)) (q (w 0x116446645c18c9a 0xb6417185a68ee3 0x118c45445a785a6 0x118c41c47cf8fce) (w 0x25cc4a947cf8f9e 0x2da443c8bc7070a 0x1f3c6068873106e 0x189c31686470b4e)))))))) (q (q (q (q (q (q (q (w 0x1b6c25881370d7a 0x38c1bb86df17fa 0x23a45da437788b2 0x2a941b9874108f2) (w 0x28f431f87bb11e6 0x236c288840d1746 0x2f1c1c288f90c9a 0x60c32384a10ce2)) (q (w 0x2332288c84b120e 0x2844641851108ba 0x2da412e856111e2 0x2afc61788ff1066) (w 0x1bdc37980491106 0x212c47388af0566 0x1af433186270c5a 0xddc258868d026e))) (q (q (w 0x7b45ea8c808a23 0xaa459181c70b46 0x169e3238653110e 0x159c1c28973110d) (w 0x2da446e86470b4e 0x60c35e86270c5a 0x23842b082d9120e 0x26022d3c8a50092)) (q (w 0x229464a85a708ba 0x1b745fe8c7f107e 0xddc28886df0db6 0x198c07181370962) (w 0x1bdc36f88e6826f 0x193456488f886ef 0x200461c84b191b6 0x25ca288c6471712)))) (q (q (q (w 0x193446c8b89070a 0x1b4c3238ac911ee 0x2182288c1370a22 0x116435645a783b2) (w 0x1eee13887b88def 0x144628886f716d9 0x236c640840d11f9 0x19342a588f11532)) (q (w 0x2b2447c8bcd0ce2 0xabc35e86290c5a 0x2e24457851105b2 0x23fa2a5c647026e) (w 0x191c2a586f78b0e 0x2a64338454b826e 0x2c5448c87d90d2a 0xabc16c854b119a))) (q (q (w 0x1af4313862d0c8e 0x23e209bc511026e 0x27a444145118b82 0x27f209bc647026e) (w 0x307c09b454b8622 0x17061bb8c7e826f 0x20ca3e7c681131d 0x2da23f3c8e7094e)) (q (w 0x162c42547f18d8a 0xc0c5974831915e 0x20e622e88ca8607 0x4de32381370cdd) (w 0x1fc6313862d0fe1 0x2a2a399c73303d9 0x22b2421c6270d8e 0x180404048399072))))) (q (q (q (q (w 0xcb435a86b30992 0x10ee01f843a865b 0x2ed2300c64715b9 0xa3427884b916ba) (w 0x4dc55c89029093 0x6542ac89a690c3 0x103424f890911e2 0x2ed2443c64b11b6)) (q (w 0xe1c146892906ce 0x20cc5fd88f0911b 0x223447f8c2f16d2 0x221c4828abf0d86) (w 0x28f444186270c5a 0x192c46d8a65070e 0x221e32381371206 0x221c449c45f1199))) (q (q (w 0x218443681371206 0x38c09b89031096 0x125c3fb88b6910f 0x191c20689090952) (w 0x225e20686448fef 0x191244fc30f168d 0x168c49b48a989e2 0x13c45238a1b0306)) (q (w 0x22b6313862d0ad2 0x10b423d80a50eb1 0x193403489090eb3 0x18b41b688ad11ea) (w 0x1912458c41b0c4e 0x13c420688b38d0e 0x10c2463c8df119e 0x168444348e986de)))) (q (q (q (w 0x23be53682a2910f 0x301425f82c107c9 0x127c48d86a717e6 0xb0636b867b0c8e) (w 0x10d21f2c32b141d 0x193446b80690982 0x12fe32388f5070a 0x24ea47ec4c11275)) (q (w 0xa3a494c4c1081a 0x1b5c1f249379032 0x22da4a9c67b1277 0x25d63538c85092e) (w 0x1e444c0c4ab1651 0xed43d88b81116e 0xb8c4178857012e 0x235a4f0c2d305ca))) (q (q (w 0x27e609b88e3089a 0x268c28488eb10ad 0x22da475c6290aaa 0x12a424b8a0b8bf2) (w 0x23d42a389a71356 0x248c47588fb0112 0x23b43c582930eb6 0x1b6433d87f7140e)) (q (w 0x4dc48182890c5a 0x226323840d0876 0x35406180970f21 0xb8c216882f10ae) (w 0x1fde458836d05ca 0x1a1c5c0836f06a5 0x25c349847b0862 0x1e6c42b87d90636)))))) (q (q (q (q (q (w 0x142416982e3105e 0x15543f880a5015a 0x23b43c5897713fe 0x189c30886c50fee) (w 0x240448182890c52 0x101c1f4431b826e 0x12e445b47f18502 0x1fc4196863f0d06)) (q (w 0x15ec484832108de 0x1b8c323840d0876 0x17f42b78a2e88df 0x218a31fc6e3070e) (w 0x264c00e80670e46 0x12ac41780ad0286 0x248c037850b07c2 0x1d6c1b388570e62))) (q (q (w 0x168c2dc85bb0eba 0x87414784c7116e 0x1ad42fc8083080e 0x18b44d5832d13c2) (w 0x1b8c480838f0c52 0x23b42a382890f16 0x22418d88fb08de 0x232420686470876)) (q (w 0x1a1c09b89030642 0xc6c47d863f11ea 0x221c323843b0112 0x4dc464840d1206) (w 0x19e20688a8803b 0x1be1b985e10a41 0x27e400e84631155 0x238c22c813711c6)))) (q (q (q (w 0x2a9423c401d826e 0x2263148b4c8107 0x27ba10ecab90039 0x180c4d5431b8db2) (w 0x11be2ee89c4865b 0x119446f8067119d 0x7432586490c8e 0x17e62fe89aa80cf)) (q (w 0x268c28485a31081 0xa4c470875b1246 0xc84056819517ca 0x237c41588dd1372) (w 0x18a4316831b08ca 0x18fe00e8649110e 0x23922fcc6e30bf1 0x74033863f08ca))) (q (q (w 0x119400e4067843a 0x4400983528c7f 0xdcc371c3bb0db3 0x1194463437386f2) (w 0x7432586490c8e 0x17e446a4723843a 0x23a444547f18c96 0x2e0416288a508f6)) (q (w 0x1f6442984670d26 0x1e6c16982e3014a 0x2242d78b6913fe 0xc842fc88e10d7e) (w 0x18fc46f88dd1372 0x221c07186270c5a 0x19c10e801d0c92 0xb945b442c58e46))))) (q (q (q (q (w 0x1afc232882b11ba 0x238231fc6270c5a 0x87444384650bf2 0x19c39182c50c7e) (w 0x119446f4067803a 0x19e00e864900ce 0x7403384651181 0x70600481c080cf)) (q (w 0xb1628e818303d5 0x19e10e868700cd 0x4400480130029 0x168c18286aa802b) (w 0x7422f8066843b 0x19e5b088d6803b 0x19ec16088c9088e 0x4dc48189010dca))) (q (q (w 0x14762e589b28583 0xe1c45a8b1f0fde 0x191c424856914b2 0x2994278864b11b6) (w 0x225c449463f8d02 0x236c48284f10d02 0xb04325864714ca 0x4400987788e47)) (q (w 0x2d8446c482b8012 0x11be251846e9083 0x26ac60286031055 0x192432388d30642) (w 0x2d84429c6e50c96 0x192c42086e508de 0xb0439186870dca 0x1c8e24f8a288583)))) (q (q (q (w 0x6542ac88db1126 0x240c48288f10c96 0x221c00e82c1026e 0xb4c4a1879e9083) (w 0xc6c4ba88eb105e 0x23ec4d586030c5a 0x193447a867b0bf2 0xc145864863826e)) (q (w 0x1d6c49189a310ae 0x218c46480b10526 0x180c47d88b70946 0xc844d585f9180a) (w 0x18b4323864d11ea 0x19c33d86e5026e 0x2404476878b0cf6 0x1b9416081370512))) (q (q (w 0x1424492829080cf 0x20a42d182d3015a 0x18b418d891b0d4e 0xc6e33d86e50c52) (w 0x268c284821d10a1 0x2c4149875b1246 0x1564251831b117e 0x234442987f1032a)) (q (w 0x1b94314862d11a6 0x2d8433d864b0c92 0x20e210ec6e50cf6 0x22e449e8a87087e) (w 0x1adc32086830c0a 0xc842608a0f180a 0x87447b88d90ffa 0x1b9403386490c96))))))) (q (q (q (q (q (q (w 0x221c32382c11082 0x7840404067803a 0x2d6a10eca59080a 0x2ed2160c68d0f62) (w 0x1d7c46d431b876a 0xed609b89030c96 0x10fe2b483871475 0x27c21dac3b5110d)) (q (w 0x100457847f1893a 0x59c3fec49d09ce 0x71c29782c49073 0x1242b082ab09e2) (w 0x23d432387f11156 0x24f2162c8c90c9a 0x1c5c162852f941a 0x2b417282910eb6))) (q (q (w 0x22dc1b98839105e 0x1ad430188fb098a 0x18b44d585f9176e 0x301432688f51192) (w 0x1b9432381370642 0x1a447e42c58d0e 0x1a609b82c511ae 0x1b94507844711ad)) (q (w 0x1a6190813700d2 0x10d426f83fb0709 0x19c3438068858b 0x1a6443801d076a) (w 0x1314302852f0ff9 0x1acc4698853117e 0x1b943238a0f0d6a 0x117c190864b0c92)))) (q (q (q (w 0x221c00e83b500d2 0xfee1b98ba280d3 0x1a61da868700d1 0x20cc1ad82c110cd) (w 0x18b405280ad0862 0xa3443642c18c52 0x38c16089ff11fe 0x236c2ac819514ca)) (q (w 0xb0609b89030c96 0x10c42338367115d 0x1be447f89ff014a 0x21b21dac1371206) (w 0x14be4ff88ff111a 0x192c46d8a6501c6 0x139a359c1371206 0x10c441983d102ce))) (q (q (w 0xed435980a5015a 0x10341608a39176a 0x240c32588db0c8e 0x224c48142c1826e) (w 0xc5416043b5826e 0x20cc056852e8583 0xed416084a10922 0x2994478864b11b6)) (q (w 0x221c09b80e31206 0xb060348067003a 0x31cc310853f143d 0x131445b8a2d07fe) (w 0x17e449186b70d06 0xa4c47d875b0bfa 0x3014314862d13fe 0x23d43fd86e50c8e))))) (q (q (q (q (w 0x1a0c19643b58c9a 0x215c12683d6865b 0x1c444a0828f03de 0x215a1e8c62d12a2) (w 0x2245b388fb0692 0x1242ad83d10f3e 0x2260b381370c52 0x2c445587f11191)) (q (w 0x59c19688b70112 0x23d41da80ad105e 0x191c60281370c9a 0x181449e40898dca) (w 0x13043728a87058a 0x17c16243498c82 0x11744ff88ab11f6 0x22dc1a488c90162))) (q (q (w 0x283c35b86410d06 0x1fec04488d70982 0x38c14488ed0f16 0x30140348067026e) (w 0xb0444386e50c8e 0x1354392405f803a 0x248c50683250a12 0x23543ad85fd07fe)) (q (w 0x18a431689ff0526 0xcb44158559032a 0x191c602864911a6 0x228a162c64b0dca) (w 0x20a40b387f108ce 0xcb441582c5015a 0x191c60288d311a2 0xc9632586490dca)))) (q (q (q (w 0x25540b3834901b5 0x1adc3418b030876 0xc942608a0f081a 0x191c60280e30512) (w 0x2c4162432d8dca 0xb1632588d1117e 0xb141a4c687141d 0x1a4033805f065a)) (q (w 0x221c00e82c10dca 0x17e44382c10642 0x1b94044834911ad 0x23b43c58321026e) (w 0x22fa044c1370512 0x1b941a4864b064a 0xc84199808900fa 0x19c03482c100be))) (q (q (w 0x20fa00ec887003a 0x7409b884708ca 0x17c372834880bf 0x212c325883d0642) (w 0x4dc443801d108e 0x17e24b8bb4803b 0x29fc46940678952 0x12a400a40698c8e)) (q (w 0x192c3248068802b 0x1f60ec8c4480d3 0x22600e81d916a9 0xb0646b864d11e9) (w 0xb04324864b11a5 0x22dc2f188988583 0x9c43c880fd035e 0x24c3dc8b81059a)))))) (q (q (q (q (q (w 0x20bc42b832b075a 0x1fec16982d705aa 0x168443040939202 0x2c001876e858b) (w 0x296c2008bb4864b 0x3ec23c81af0fc2 0x9c4035811f01fa 0x280c12087b902ca)) (q (w 0xb5441987e710b6 0x133c400888305ae 0x21fa0d7c68d05a6 0xf9403440938126) (w 0x6bc34386d70126 0xb1400e81370d1a 0x21fc16c8092835f 0x26c20088b88127))) (q (q (w 0x1c4026827101fa 0xb4c3d587b9059a 0x45a026cb33161e 0x244402682d90f76) (w 0x130435d86030c0a 0xcac5068b0f1666 0x2afc343809300d2 0x7409b8647035e)) (q (w 0x2994481404d858a 0x192449d8b7480d3 0xb1400e86870126 0x4dc02680690582) (w 0x24e2d3801c809b 0x14da08bcbf907f5 0x13ba0d7c5710bfa 0x1b5c358424188be)))) (q (q (q (w 0x124c5a842718cf6 0x310a196c609116e 0x117421188ab06b6 0x172c27989c508f6) (w 0x2c543ae8935065a 0x283c464832f0162 0x1b5c494846f04e2 0x18ac31686470cf6)) (q (w 0xb04260804d003a 0x4dc04982c500d2 0xb042608b0084e3 0x4dc04982c500d2) (w 0x124450588fa865b 0x1fdc48486c7093a 0xb0420d840d097e 0x1a1c61687b8865f))) (q (q (w 0x168c2db88570362 0x1b1c21e8c81105e 0x1f643fd801d0c4e 0xcbc4648b151232) (w 0x21fc1388901065a 0x4dc162809300d2 0x18921a4c62d009a 0x168c2908b7903f2)) (q (w 0x11ec211869906b6 0x18ac313840309be 0x117445541f98afa 0xd2447d86e103f2) (w 0x1d7448c89350fb2 0xcbc46480b1162a 0x18b41388901065a 0x130402684cf003a))))) (q (q (q (q (w 0x21fc16280690582 0xb020fcc1370126 0x24c162806912a6 0x191c4ae4271826e) (w 0xb1403482c10982 0x215a196c1370126 0x168c2dd862504e6 0x100c26f847b0d32)) (q (w 0x22ac47d86e10b12 0x24643ec845d1086 0x240419688c9162a 0x21fc0fc88ed04e2) (w 0x133c00e86270c5a 0x1a416084c1009a 0x13616281370126 0xb04494845f1189))) (q (q (w 0x1924162813700d2 0x240a026c093009a 0x22602681370112 0x182449e827b1609) (w 0x1a0c0fccc3117d2 0x130419086b50d6e 0x1fec37280890582 0x7409b86471206)) (q (w 0x2992044c04d058a 0x13400e864700fa 0xc940fc407d8112 0x1ad435b878f0d06) (w 0x24c16084c10642 0x224324807d0dca 0x191c00e82c5009a 0x1804481401d826e)))) (q (q (q (w 0x7415b82af10fe 0x136410801d826e 0x14444af83851749 0x1ee203ecbc70c8e) (w 0x216c06584ad1596 0x1a0416b82d51066 0x22616988011106 0x2dcc049c53116f5)) (q (w 0x1c4406f8292826f 0xd7c285879f12a2 0x191c33885731146 0x97415686290c5a) (w 0x23542aa819510ea 0x1a0461987b902ba 0xb5c16a882910a2 0x22fc41e887511a2))) (q (w 0x11045b640df8c8e 0x134044868d11ce 0x19c40498ba483f3 0x2240fc80df0127) (w 0x1f43738647009a 0x113 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(2,340318592603072412826925465618543656706181),(4,128657491853445),(6,126455448363165),(8,128657491853459),(9,128657491853475),(10,76473192175779618567659616),(13,207998410152006948694886785030),(14,7986389017),(21,5111761502069097577110358390579333),(33,732891937394506636878170759173),(37,9740205143287027277828),(38,139648178249781),(45,8560194570494699421841),(47,9372085528807870210252),(48,900812294115631236),(50,742796666782169733297973993489),(51,1144053409278304469),(52,139654621610103),(55,8560320691627646886052),(58,544755279439118144216222564484),(59,14610172612439680614406),(62,1144051209919529079),(64,95668115996806),(65,9371936898474556276882),(67,111225898279994892218408969),(68,349852481315657105206481617822928098271285),(70,27038940060053916451888348754959870716608491257862),(73,9372067521007101673687),(75,117109599527069),(92,1703885825068828578298268649308164),(109,70730204146705234585125013),(110,76472380379406792505098386),(112,64079709956572898766422148),(117,959359640101134483),(133,703182888937228214509074882586),(138,11611168925),(139,70730610069671343050891427),(140,1144046255405506681),(151,1004400035360940166),(153,139653010940059),(155,1121524415823798485),(164,96718788228420167501291537),(184,9371954901324905283721),(192,16711491747),(194,119988322805682997972582406),(195,13134568226422339739683),(199,9445818439364976574598),(207,93546062451159088094922321490890741448934485527674884),(215,9408924972108949561510),(219,74357461333478982599090322),(224,579421832369809290518511001762),(225,1026915284316102803),(226,9335178538108174434461),(230,1324083581899038754),(231,1324114368627269666),(241,1035923583082487970),(256,1044928033423917201),(257,8892371085555798450310),(264,128654404575399),(270,571997517455021846525285482630),(271,792320314938127971691268382745),(272,1031445275377049801),(278,108203214755541699262816303),(279,140754468700348),(286,596749063320563530166000779398),(288,116561655308313),(289,1153060607123488925),(293,742796666966704734627153920041),(296,4237311747681449916591401668566320081977720838),(298,139651399295001),(303,1135039063399366828),(304,752701397534941437366261555216),(307,1085464828586475654),(308,8670987623278172209315),(309,1085464828318040198),(314,8707732492637753811089),(318,869292046204256390),(325,2271899778577775274351287710793772),(326,1085496718316462281),(338,135255970668710),(353,71333670806227931066753164),(385,9445602263833077063814),(393,2877975827565995229190),(396,106115691053190),(397,1144042961904345245),(401,127006546198662),(408,7708078259142072923932405799493677),(413,792320314347832162432544219161),(416,141300197630118),(424,179226167279687),(425,887298196832829572),(426,109412279795844),(427,950348591616016516),(428,1022406185653944452),(430,2150185509078721673959301611405318),(432,108203214751036999385817126),(434,11953868503918762827780),(436,628946386297925659275610218568),(441,1053968221517553861),(443,141303955857504),(445,954875284611965060),(446,1026932878649892996),(447,1026937276964839556),(450,15436677319),(452,14362935495),(453,15436792007),(454,16712130759),(468,2433691227026936026516662386831758848212555539416600330244),(469,596747853952022052270171693201),(470,129205368488109),(473,127008492937417),(475,8671001134076987064454),(477,128657491853447),(478,316949224417018739693548142628),(487,9445872513899740758189),(493,1067479020399337635),(497,3481969),(499,1648379043718709294),(500,633898146455031147735736197296),(501,16712007879),(502,117110941851805),(503,6490680587497205353362951908958233),(508,12396644407632368042000),(524,981902380739747986),(530,792320314347832162433081188381),(539,14899929286),(543,74357461333509772213395657),(566,1108007019066613958),(569,1144037465621422271),(570,1044962121573015718),(572,139648849559684),(583,2150173130585465956269840052797468),(600,1144049559645003895),(602,1144046259633397885),(604,1085493419445952713),(613,1144037465621479582),(614,1144036915530088606),(624,93089501971846010809688084),(630,13134563722822712401961),(638,1053968771944571042),(648,139653413519479),(650,75264709100536356029014150),(654,76473229105302061301964933),(666,9076883580983483097254),(669,959366238043398301),(674,13134568225872584286281),(677,2039871),(707,136905708413097),(717,130307900031164),(720,2089079),(722,119687825596956837415600194),(725,9445818456958840709280),(726,14020102025498220527661),(736,141303955062848),(749,869294244891959449),(754,316946805938140662435689111593),(755,1892521),(757,8707908163812835532948),(761,1085493415888887944),(762,1648378493627318318),(771,846776246755074181),(773,1144046262788374702),(774,959382729979379844),(775,1144045712898310318),(780,13872528070709252390953),(781,207996898847158477818741964804),(792,765085634516693074348163432468),(795,15237560108916392214578),(797,11611218083),(798,1947304454500553425822304321011718),(799,9372085526057748209783),(809,16712007895),(821,1139547610493493463),(854,141303955292256),(855,1157565308477300934),(860,3547437),(876,8634058123378244501636),(881,1053962173263945860),(888,141304224292960),(891,1144051211059929200),(894,8449568168490229342342),(897,9187550532427432140966),(898,14351864145614343290884),(899,12953493668),(900,14499438098204019703812),(901,14647012050793696116740),(902,21269757464107774800830190233114116104),(903,76770700660638330011238416),(904,3547433),(905,32702415028987189600061777988242621852080230498310),(906,765084727195193116863389728804),(907,3481897),(908,3449173),(909,3547421),(911,3252489),(912,212522434585259103273066868442397856799337966311882756),(913,42041399441237382689829803056297320484),(914,9445818464105330507885),(915,14462598659850004201478),(916,3187055),(917,14794640053176776130566),(918,77380624486814178846965832),(919,797232802361991302),(920,3514653),(921,93393356740225405496377352),(922,1126004373065146531),(924,8032775076166156777010240961347613),(926,1787985130246430754),(927,3350823),(929,3449129),(930,8671001142324062691491),(931,14499618272979467206722),(932,3350827),(933,3416365),(934,2535558722512516134796365530431500),(935,3481901),(936,65969186436410596046580471919796264966),(939,3416373),(940,300845007313288703039228338088050914926642),(943,1761473),(944,4237560836867048476925348198935200242266775558),(945,1026909785281298532),(950,11843386222602208739384),(952,139652204601369),(953,3252549),(956,963859390498111574),(958,954852191243370580),(959,14610298737421724516418),(960,8449626716386507464867),(961,864780198695960640),(962,1581222),(966,7121298999746992775321),(969,3514721),(970,2596457946921626782605488106635296),(972,3088741),(973,3449189),(974,3121509),(976,3383655),(977,729666712316706840),(980,89464606297072073175277604),(984,129205368365213),(988,1125995025135698054),(991,1013405584475758726),(992,1892515),(995,3449209),(996,117108659921043),(999,1153060608197230765),(1000,7121240444705097097350),(1002,113643639274794003491889193),(1003,139652339015765),(1007,986392784616530067),(1010,792320315381066004991190474777),(1011,1144053408404865052),(1012,114852675792884722238455837),(1013,954868680628895769),(1014,792320314938127972792055300137),(1015,9371698170855431282807),(1017,14647012061241271173124),(1018,114852675792884723245228092),(1020,117661167190137),(1029,139651399491609),(1031,139653010104405),(1034,123155503849557),(1036,765085634516765142389776416804),(1039,114852675792884723580772412),(1048,1144051210186719272),(1050,792320314938127972791786840109),(1058,1139548160517701805),(1060,628949106897582672756432625865),(1063,954862637341638700),(1068,1157562004975616044),(1070,139104933036257),(1071,13171245515396144726036),(1074,76775312878147490167070805),(1075,2109620692288900978905250561146916),(1076,1139541012483776675),(1078,139651399745657),(1080,139648178266197),(1090,21270061819106465169029550551018577952),(1092,139653010866297),(1095,5071211533306230309448721613734022),(1096,815240603533221972),(1097,139652204797977),(1098,12953428128),(1099,1126035161941205205),(1102,14020102025498623565884),(1103,9335178527112722489501),(1104,139648849559557),(1107,2596457950246947711929149502693417),(1108,1126035162276864210),(1110,38386103577511892043561643257230721077),(1113,140204243173586),(1114,127008023060627),(1118,2596443078644022165027962803748896),(1143,89467520882635719351541796),(1145,8458292230652810598049390520631349),(1155,2413864252498673707819766292709384),(1156,1031445275242807497),(1157,117657945710689),(1158,52594619603403980974112900),(1159,1085494515601842312),(1161,3088693),(1162,12953444521),(1163,2596457951153937301130137123127352),(1164,3449141),(1166,2150158270771006118228631549427716),(1167,507612242114560930430376452229),(1168,3547457),(1169,3481957),(1171,2190757759251544542238083415162916),(1173,1144051205892079680),(1174,1139547611433074881),(1175,3416445),(1176,140754200355045),(1177,2924865),(1178,3514709),(1179,21270183501185594708728575764503871524),(1180,9445818463007429754929),(1183,93091014622876103306788909),(1186,93089501971846011145265193),(1187,628949711471195467459417866432),(1188,959370086870974621),(1189,120960574455955),(1190,120960574496915),(1191,1108007568553976006),(1192,3547445),(1194,138003474981012),(1195,7822230224806444441746),(1196,1126035161941237973),(1197,9335178530960543547549),(1200,9076870067985375895718),(1201,1126035161941188755),(1202,139101174407316),(1203,1139527816666587289),(1204,16980025492),(1205,16980025508),(1206,117110606307475),(1207,115154907193743536816980016),(1208,2040040),(1209,135254360367302),(1212,2150158270771006118235229424582662),(1213,17181909207),(1214,117110606307481),(1215,2097401),(1216,117111746961541),(1217,141304223498304),(1218,117108525662355),(1219,69219378954121467426553988),(1220,113643749955258445749608504),(1221,117108257218696),(1222,2629941),(1223,9445872513899338105005),(1224,103366240968851),(1226,4706083592785586594266337162502280),(1227,120960977641620),(1228,103366241099939),(1229,3416421),(1230,8707908163812835491988),(1231,1044956623343788230),(1232,16510099600),(1233,13134617770966043172905),(1234,36558090557297016608508379380327030820),(1236,71334482607099957166186636),(1238,13134626772667739963428),(1239,16510165155),(1240,8560320698775009566884),(1242,135802438254746),(1243,12752224410),(1245,2596448046424069770457630879645728),(1246,127008023134409),(1247,107598567396306946577735716),(1248,139104932995303),(1249,14020102025497146785821),(1251,139100369035427),(1252,1044962118485704840),(1253,1153060609606656197),(1254,2089119),(1255,11843079942089057009684),(1256,2596309379608474481973849087016980),(1257,846776247359135892),(1258,1062977070912282820),(1259,2596448046424069747937433518227476),(1260,792315780876008606474164371481),(1261,8560320667435773747336),(1262,9224218802105743442054),(1263,13134626775416653520932),(1265,8892375574860164022408),(1266,1581175),(1267,140204713124072),(1268,2015425),(1269,1148524020670529670),(1270,2596448046424069941616957513465892),(1273,124809335447700),(1274,1153058410315260105),(1275,70126147164364328548991108),(1277,1153060609606779037),(1278,2039998),(1280,12617769117),(1281,2056316),(1282,120960709206164),(1284,1139528917520195737),(1289,9408979025753261441212),(1290,137451571372205),(1291,103366241132713),(1292,1761470),(1293,8707908163813708046537),(1294,137451571241117),(1296,14020102025497213894707),(1297,304564685462062108636824903716),(1298,2089153),(1299,11400664367032471224380),(1301,869290396399935622),(1302,1085473624947933318),(1304,127008023158985),(1305,959382182505422981),(1306,8707921674611717644457),(1307,1085496718383685828),(1310,1108009218089869510),(1311,9076883580983483097286),(1312,77380587593335932066791632),(1313,8560320698775009304709),(1314,77682560721752317528055955),(1315,1040457422299799716),(1316,9445872513898734166197),(1317,1139531116543770772),(1318,93091900048575593386975268),(1319,137451907023002),(1320,93090424327065744601022489),(1321,316949223789788885148257132585),(1322,2535603290470620526492734053548057),(1323,7708197101385844351988185782779940),(1324,1040457422434017446),(1325,1139539909952176268),(1326,7708197100478522779962659396091940),(1327,71334187369106840803901597),(1328,9371914378826547667063),(1329,77380144848943669944123561),(1330,139653412757623),(1331,1153058410315161801),(1332,21269940005794207665886523756512542740),(1333,107598567378293647781240873),(1335,107598567364772951415431204),(1336,93089686457301145810575380),(1337,107900466539568310081847304),(1338,107599010140684363212816420),(1339,1144046255405473857),(1340,792320313167227029817275949081),(1342,1085497268072390820),(1344,76472122102469014796402845),(1345,71334187369105191335133341),(1346,140754200355017),(1348,1144019870548434969),(1349,114852675792889672457035836),(1350,106115020202148),(1351,869292046472691846),(1352,8117346601489333903500),(1353,633901773896604304574043013320),(1354,9187509997279993208996),(1355,911162558709718157057434591277),(1356,9372067513856114532461),(1357,2015271),(1358,136905372737737),(1359,14056905430107817787428),(1360,309517654655852345188011106340),(1361,8892375604548789969060),(1362,120960574963845),(1363,139650661785628),(1364,139654956818476),(1365,1139548157430177946),(1366,1031441426750709908),(1367,17181909224),(1368,139648178266199),(1369,732894659137843769623208861704),(1370,76776087826073664387358912),(1371,99517413490836),(1373,139652339015705),(1374,1144051209448726601),(1375,1144052856702607413),(1376,9371959387881564774453),(1377,1144030857141657621),(1378,9372053998112517701790),(1379,1148550411634647238),(1380,16510673065),(1382,761194658957262993),(1383,1017908634682949795),(1384,140754468642973),(1385,69218936034081122114142232),(1386,113643749955258445749223465),(1387,113643639274794003491913769),(1388,139654487400488),(1389,911162558709718157058575507504),(1391,110512261300377),(1392,139651399491669),(1393,59156893339344681392272730743393132580),(1394,56825896815999337094086801),(1395,1130524467044843668),(1396,139650930286620),(1397,1044961020786016365),(1398,2109509264084285687177835008262164),(1399,9335178533708785746077),(1401,255),(1402,121510733267132),(1403,13134568226422339821604),(1404,1031417784297619619),(1405,881479806750249127858311807012),(1406,1062977070777917636),(1407,8052879203663402837717342092427270),(1411,911162558709718157057434427433),(1412,1139543212379906244),(1413,619044377214668071320463835298),(1416,103366241001619),(1417,103366241132707),(1419,97018510885593555963060265),(1420,141304224751680),(1421,108203214751036998446268454),(1422,16711999689),(1423,628947897750370604595241828550),(1424,954852741670437013),(1425,1121526065091354788),(1426,1035932928931324066),(1427,89469586917971974821322760),(1429,13134568225872584024105),(1430,21268966437752622956329776669249503252),(1431,9445602263833077088390),(1432,9445872513898734067869),(1434,1139539913710731452),(1435,1062976521022054601),(1436,136905708314825),(1437,1040453574143393993),(1438,9445872482559498387590),(1439,139100368904340),(1440,1153060609606778989),(1441,846776247359012997),(1442,846776247359086725),(1443,9335178527112722612397),(1444,9224480011433349791876),(1445,141304223629408),(1447,2150158270771006118239079124484100),(1448,1153060609002873052),(1449,140204242903206),(1451,59243748473242993550229637),(1452,732891939054749633958316810245),(1453,1144052855360430133),(1455,9372085530456936251565),(1457,16711983305),(1458,106115020071060),(1459,107599010100150317097525289),(1461,316950433490434824910536146980),(1462,1157562007659970644),(1463,8117553784115227164812),(1464,8560320691627378376852),(1465,14430150854),(1467,68916889244808478203642053),(1469,2039974),(1470,2040001),(1471,12148121769),(1472,1126004373065015443),(1473,93091014604860055328292869),(1474,1121518367436087494),(1475,3023169),(1476,136905708085417),(1477,127008962560169),(1478,89464679944441726964629529),(1479,140204713124086),(1480,1121522762328105122),(1481,765081099126245985893602328601),(1482,911162558709727164258098479149),(1483,72846340961489031307796653),(1484,140754200354985),(1485,1139531116543885460),(1486,108312164204677),(1487,1126035162545316050),(1488,959354692097482888),(1489,120960709206212),(1490,1144049560316469446),(1491,8560320691625230835845),(1492,15503704227),(1493,792320315380849830560816037933),(1494,117110136406169),(1495,13171551798107648524348),(1496,3671482607202819219428324741496924),(1497,125906229502100),(1498,139653681987788),(1500,14020102025498287956060),(1501,140754200338601),(1502,7221300422609028972433430093930532),(1503,65969186582489334403039671526820618246),(1504,792315780876008606474164346905),(1505,7424094809293786924120153528803364),(1506,792320314347832161333569462289),(1507,16711999717),(1508,65804493423953156833902845852431958076),(1509,14020102025498220863548),(1510,136905708314793),(1511,17114800353),(1512,140204444623080),(1513,136903627710633),(1515,990909029164490905),(1516,120960574963781),(1517,792319407653467450361688490009),(1518,1761446),(1519,982954919004746136508650536964),(1520,7221300421399992323735570958688292),(1521,93089501971846011145134099),(1523,15503704233),(1524,118210453176454),(1525,959366238043406493),(1526,7708078259142072883400009153159204),(1527,125906699329699),(1528,16845996156),(1530,792320314938127972792055275561),(1531,792320315381066004992599957545),(1535,1035923583082487941),(1536,10738671749),(1537,7379454322192417947780),(1539,16711753897),(1540,815246651317002388),(1542,141303955193920),(1543,13134590746619634556964),(1544,13134644792563942072356),(1545,140750441906352),(1546,66498779337635443300679812),(1547,16711999657),(1548,139653009809433),(1549,77682671253574326609125425),(1552,8412530538214551486492),(1553,12147990681),(1554,2015295),(1555,1144013822497169554),(1556,9371905359531323236517),(1557,17114775718),(1561,2015367),(1562,8412674679794329354372),(1563,35394955060259093833725585774992965692),(1565,13134590743870720876589),(1566,16510214313),(1567,8707908163813305393353),(1568,9445872513899741094076),(1570,16510361766),(1571,76473007546184552854880396),(1572,2535595864341689662681960803639337),(1573,110512261243028),(1574,941344691298836612),(1575,9371792765691073110148),(1576,1126029112076771482),(1577,900812295256481924),(1578,9371959383478954795029),(1580,1144036915731415198),(1582,1035923583283822759),(1583,76774906892133191512203412),(1584,14430126278),(1586,136905708413129),(1587,113643639274794002888007736),(1589,120409275465885),(1591,8117553784115428565132),(1592,1031441424804323485),(1594,869298093920960666),(1595,8539203964721350087497997317644324),(1596,9335083946572678275229),(1598,1032480683002335199981673553940),(1600,14020102025499026227260),(1602,1153060609606656188),(1603,2596309379608474481973849086992409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2039369,get4 s2039369 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2039369 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c0208ba11065 0x65445e89070272 0x23fc47882ad04ba 0x14fc441884b11ce) (w 0x236a06fc6470ce2 0x239c5b681f98882 0x224026868d01be 0x24c35e86e700fa)) (q (w 0x5743dc40898c8e 0xb5c16a883310b6 0x7441088830d02 0x23c415688848127) (w 0x24c441884b11fe 0xe6401f80f30272 0x14443388ba50b1a 0x1b9c03e80891042))) (q (q (w 0x1f635e801d0c8e 0x1bfc323856d0ce1 0x31941c2408980fa 0x1bfc0448511174a) (w 0x191c337864700fa 0x226323866e80fb 0x24e03e864710b9 0x1cca06fc1370ca5)) (q (w 0x3cc14881c70082 0x233426d8c5516f6 0x14fc1c28b73086e 0x2f1c338857f0a22) (w 0xab412e8c4911e2 0x2afc42586ad11fe 0x134267862d0c8e 0x220c03e86f30126)))) (q (q (q (w 0x19fc1b9407d8112 0x127c44b8ba30cfa 0x1f603e89028113 0xe12049c6470961) (w 0x2e944b885750b16 0x9c63238093026f 0x136c5bd81f701e5 0x25c43378385086e)) (q (w 0x1340498c1717a6 0x1f4481864704e2 0xb5c0a388bc809b 0x24e4b7869480fb) (w 0x3d2026c5a10099 0x164040427182ba 0xb066128bf484f7 0xb16314862d10cd))) (q (q (w 0x1034484836d0eb1 0x276a192c6270c5a 0x77c29c432d83a2 0x1cdc4e1814e865f) (w 0x49c2da872b12f2 0x2fdc34a889d0466 0x1c5c3b387d903ce 0x22f43ad8919008e)) (q (w 0x189c316828f120e 0xb6412e82ad003a 0x9e40ae83aa808f 0x9e62568bd6829f) (w 0x1a921a4c26b121d 0x31c5ab43ab85f2 0xf4604c8080876b 0x202026c9e50099))))) (q (q (q (q (w 0x1a520b4c16902ae 0x2b8446643d7953e 0x2c7a044c0890c7e 0x22d42b483570a3a) (w 0x20043238a61070e 0xf96278864b11b6 0xf941fdc461115d 0x23321f2c04d0c22)) (q (w 0x134456840188ae 0xf9455f890507f6 0x13444186cd0562 0x10ee22d88cc87cb) (w 0x192c46d86470111 0x2192044c04d11ce 0x130c1b88053043a 0x22d41d98357119a))) (q (q (w 0x20043238a61087e 0x74410864b11b6 0x17345da421d809a 0x28ca21ec06f0a36) (w 0x14c4155443f86f2 0x2dcc21c84bd087a 0x216c21d84f1081a 0x22bc0238183031a)) (q (w 0x239c0448905043a 0x1ffc32384f107ca 0x220c36688bb1136 0x157c32588db1752) (w 0x28244664047809a 0x208403e84571066 0xac432588db003a 0x294576407d809a)))) (q (q (q (w 0xaac02981c701da 0x22bc53088b506ae 0x239c39188cd08b6 0x229c0ca890500fa) (w 0x9742af804711e2 0xac4400862d0c8e 0x236c5d488830d9a 0x13400e88210c96)) (q (w 0xfea023cbe71096 0x236c1f281df14b2 0x87602688e70c96 0x107c466840d11e5) (w 0x1d5c49782910d2e 0x2afc4828bf50eca 0x236c313862d0112 0x220c36682b10c96))) (q (q (w 0x8742678ad9009a 0x11c188864709e2 0x65403e89048113 0x1b34158825d114e) (w 0x191c4738ad9009a 0xe7c017837e80fb 0x16420283b101da 0xbe12480810c16)) (q (w 0xbc29e8c010fdd 0x22d41d98643026a 0x116c4578a61070e 0x6544828723119a) (w 0x236c4008647114e 0xac400e88210c96 0x1f42a886cd0c22 0x22456c804d11e2)))))) (q (q (q (q (q (w 0xbe02388830c8e 0x192c46d832507f5 0x100402686cf0562 0x1344418abf120a) (w 0x1a0442483fa808f 0x192c46d8647008e 0x2a941aa4047809a 0x1f620684d7148a)) (q (w 0x187c0f083d10c39 0x2ed42fb85350b8a 0x130c25e807d0b56 0x20042068b730872) (w 0x116c026407d8aca 0x12f429a81168113 0x103403e843903be 0x239c1b48089119a))) (q (q (w 0x236c3238565008e 0x23fc00e88210c96 0xfea023c04d005e 0x236c03ec40d137a) (w 0x1ee2044c04d0c96 0x2242004117829e 0x1fba044c8e7009a 0x11d425184930012)) (q (w 0x1cb42b788b5051a 0x133c32588db115e 0x1c8c466845b0dda 0x220c158864b11b6) (w 0x156401788ff0112 0x13402388f1032a 0x1dfc127873c805f 0x5cc240890703d6)))) (q (q (q (w 0x22bc23c8833072a 0x26f405f80cf0196 0x1074466840d0862 0x16e42d4869708f6) (w 0x246440c87170fb2 0xa3c361835b0eb6 0xbc55f8905058a 0x189c3168559032a)) (q (w 0x226c00e88210c92 0xac432588db1176 0x13402388f11106 0xbe3238ac91096) (w 0x191c05f87ef0551 0xbe4f2802e808f 0x11a0a7c0cf008d 0x10e426c842b154a))) (q (q (w 0x192c46d8647081a 0x236c52c88af0876 0x20043df81e10c96 0x74410802f0112) (w 0x53c2184047809a 0x191c206843909b2 0x14f20a7c64b11b6 0x29841c38643054a)) (q (w 0x53c466835f115e 0x15640ca82c506b6 0x2b040f0804711e2 0x200432380890f7e) (w 0x74410864b11b6 0x2b6402682b5005e 0x147a00ec5a10c8e 0xeec447402f8b9a))))) (q (q (q (q (w 0x12bc0368122808f 0x226182898e80db 0x29920a7c0fb0145 0x76026801d0b42) (w 0x13606280d91691 0x2e7a0b9c4f9065d 0x15b437f421d8cfa 0x30d2124c9710cde)) (q (w 0x11e2152c29f0366 0xa5a162c1a70372 0x94c596432585ae 0xda634086a4865f) (w 0x17441bd803114f9 0x1d44147437b9612 0xf4617c8b4686ff 0x1da1bfc18506fd))) (q (q (w 0x90a09dc13b028a 0x3345a443e5861e 0xbd4340829d017a 0x94c19e44019866) (w 0x78a20fc2bb083b 0x10f615582cb047e 0x11be16a8253066d 0x5f6155817d0595)) (q (w 0x11d62e8857b0a35 0x2c07d8ae50101 0x9ee01d827a8963 0x10f2125c2d50495) (w 0x72c189417d82fa 0x107c0f3813f029a 0xb54129846f031a 0x2ed2189c54f0d9e)))) (q (q (q (w 0x21431e443d895e 0x12fe0a8811a810b 0xa9a1d5c6810755 0x8aa262c2a9164a) (w 0x216a133c5d504ce 0x11e226ac8ff1876 0x2ffc03044db935e 0x54423980ed0556)) (q (w 0x2b1421b807f00f2 0x186330838518c2 0x2772076c2d50839 0x9ec138415197e2) (w 0x9c619483270102 0x1a2c03f84cb0871 0x2b1220ec1e30c82 0x19841948271007e))) (q (q (w 0xaac20e817c807f 0x343308061007e 0x1a04322400d85ee 0x51c16d841e807f) (w 0x5f61e3861a80c3 0x2682138c57b0bd5 0x198407880ef0122 0x9ec4b580e08123)) (q (w 0x76c0bb83290102 0xa9c1c2800f000e 0x2e9461984c50552 0xb5427040e18cc2) (w 0xdb42bd839c883b 0x13ac2a38b6688e7 0xdfc1438be289df 0x12fe07c84be86ff))))))) (q (q (q (q (q (q (w 0x197c5d287c106a9 0x6344e7846e8a23 0x106228ec2ad05aa 0x106632282cf08ee) (w 0x1c27c81790a22 0xbd4340829b001e 0x2e92003c65f0802 0x3c4ab44778caa)) (q (w 0x2684122815d03c6 0xe640798b7b054e 0x11dc1c280910caa 0x10621ccc6550ce2) (w 0x3c14d817b02f2 0x100417a868101c2 0x25a2003c655000e 0x18bc49340e181a2))) (q (q (w 0x160c1d141798c66 0xd520bdc05d06da 0x2682200c98b019e 0x106606580ef159a) (w 0x3c209bc655026d 0x183461a451181a2 0x34414f81a3036a 0x144402e80510076)) (q (w 0xdc40de83b48077 0xdc640789028347 0x216a1dac19b052d 0x236a288c115083a) (w 0xdc447384410732 0x1af43374399919a 0xe140038ab48a3f 0xe640fc865508ee)))) (q (q (q (w 0x1e47388cd06e2 0x236c457838708ed 0x1c473844108aa 0x239a003c8cd06e2) (w 0xdc409b88db0882 0x22ba003c8cd000e 0x32c006413788aa 0x1c44490831310b6)) (q (w 0x1b3c47c86190f9a 0x239c3ff88bb055a 0x82462e400d9096 0x132c34582d10556) (w 0x93c1888077024a 0xcf419c837f04b6 0x34419814705ae 0x198420684390266))) (q (q (w 0x2484189885b1136 0x18643e689510e22 0x22ec15686cf11f2 0x222442588e70ffe) (w 0x364818883000e 0x1c444807d11cd 0x3c2006c00d1206 0x22ba03ec0070196)) (q (w 0x236c47381258892 0x4ce00380cb0122 0x4cc55a839b04f1 0x1954003867100fa) (w 0x3ba03ec86b001a 0x236a099c0f102e2 0x22bc1c284770892 0x16c430d417191ce))))) (q (q (q (q (w 0xa3c607850b050a 0x6405487571336 0xcf438689d10eca 0x23c412e84eb032a) (w 0xe3c632857f11fe 0x20cc0a382d702e2 0x106c3ff88f900fa 0x220c28f884b055a)) (q (w 0x1c338853f11ce 0x1f6435800d0caa 0x15cc092c12511b5 0x1954338807d01be) (w 0x1c473886b001a 0x1f6178885a801b 0x37e06880911111 0x16ec5d88487154d))) (q (q (w 0xbc447c885b09d6 0x14fc47889050492 0x19c428a80e10a3e 0xa7406f89030caa) (w 0x239c400800d01a2 0x26bc200400d800e 0x1743308b730122 0x240c1fd888901bf)) (q (w 0x5c6003800d11ce 0x10b20fcc6550831 0x4ca124cc350062 0x1c006817103f2) (w 0x2fc06784da8267 0x340b886550266 0x10540a74007800e 0x2e0432080a2801b)))) (q (q (q (w 0xd8c285413381f6 0x5c61e5850e829f 0x11ba0fcc2531755 0xa6a155c2d5162e) (w 0x69c3c142d18376 0x5624b80148627 0x68a006c0bb0019 0x65c0a7405380a6)) (q (w 0x6f452d8008829f 0x2d1c24d84af00e2 0x420cbc68105f6 0x2cfa0d1c0fb18a2) (w 0x3345a143718192 0x4c609881008733 0x286a189c0cd0625 0x13e401f439b8afe))) (q (q (w 0xb2c09882ce8803 0x260410780088263 0x103c20883570596 0x25e04b82f70c82) (w 0x2512167c249053d 0xfd454b441585aa 0x1e0a20cc5530b66 0x2ddc5d1446f822a)) (q (w 0xa7c0da82a488ef 0x132e169829c854b 0xa7a26dc40f1735 0x74c0ff4521817a) (w 0x33423c41a18342 0x1bf421641ff817a 0x11e2216c36d148e 0x26644c88c270c0e)))))) (q (q (q (q (q (w 0x14c60c1850e8a5f 0x20ca29bc18315d5 0x132e16f84cb0192 0xb122b8c0c91811) (w 0xb1618485711322 0x168623288151021 0xa3a0b8c3c502e1 0x178c35445a78fe6)) (q (w 0x146a2d8c4af0b57 0x18cc14a451b89e6 0x2aac07e8046852b 0x16c408a86550f62) (w 0x126c63740478d02 0x173c10782248bd7 0x18063b983648bf3 0x31f4148847f169d))) (q (q (w 0x63414546038eae 0x1a044fd4605832a 0x18262ee86a88c0f 0x1822305c2330a4d) (w 0x6f413344af895e 0x190420b81a284cf 0x3ec54880a300e6 0x105e17888048147)) (q (w 0x15c2304c47f0d2d 0x2a6c58d4571835a 0x9645ca460d8f42 0x1741c689948c3f) (w 0x180a1c6c58b1712 0x422c5c92f113a 0x12940d1c1a30d12 0x1a2c0d14495892a)))) (q (q (q (w 0x474039806b13ba 0x125607d84951522 0x1252301c2090505 0x2adc0dc87630016) (w 0x20b442a81151842 0x12563a18b268017 0x18a65fa898d14a1 0x2ada315c4950ecd)) (q (w 0x178c355462d8372 0xe0c306463f8946 0xd601a80848707 0xcf2042c2630101) (w 0xa1c148460d828a 0x23d2055c0ab0d33 0x157c40146b18cbe 0x197c0b946b3903a))) (q (q (w 0x1ade32d8c2a82e7 0x5235dc64f171d 0x133c2d04015893e 0x1b8600e87d48b43) (w 0x31e2372c4f50f01 0x15945cb46fd8936 0x1cae32d88b28e47 0x68a399c57f187d)) (q (w 0x19341b041a385ee 0xb4617882d086c3 0x17e239bc0c31309 0xbec2f545f985f2) (w 0x16c618785b08bd7 0x3b21dec6490779 0xc13340ed855a 0x99e15684148007))))) (q (q (q (q (w 0x1aba023c2fb008d 0x45462f44158cc2 0x1cf616b8c868d5f 0x12c23a8c65f1151) (w 0xb5419744b185ee 0xaae15682aa865f 0x123acc2af177d 0x741d4400580f2)) (q (w 0x1d8e15a8a528753 0xcba39ec2af0e79 0xb8c198432f855a 0x1dbe2d78c768663) (w 0x208a002c3af0009 0x4c23c0c2fb05f2 0x4c5a447838416 0x5fc27e478b8012))) (q (q (w 0x1cfc3d9417f8b3e 0xe401b852889fb 0x3340df829e806f 0x142c3ce86968073) (w 0x1ac22cfc54709d6 0x12640d146b18caa 0x10a2051c0a30956 0x1904344868b06e6)) (q (w 0xd5c37280128e7f 0x103c1b98431019e 0x1e3e01883528dcb 0x3ca3c8c0cf0861) (w 0x96c306479d80ae 0x1e461bc879084b7 0x21121e8c68107a1 0x30c1a947ab8d02)))) (q (q (q (w 0x30523d9c429154a 0x35409147bb954a 0x1ece3d9842a8f7f 0x1d640c280a715fd) (w 0xdca3eac2d9055e 0x174c28c47e18d16 0x1fc617989488a33 0x208a3fbc0ad065d)) (q (w 0x1c22179c2f305e2 0x263407647fb850a 0x1a7c35087328ffb 0x190c27c87ba8d3f) (w 0x20560ca8a70901f 0x2a9421483670dc5 0x207627a804c8dc7 0xc9201fc661007d))) (q (q (w 0x6245264325816a 0xa5a0c4c70b0fe6 0x624411c0b70332 0x1cc03581509053) (w 0x18220a8c121023a 0x12243fa46098cf2 0xbcc00588dc8feb 0x15542d78a568017)) (q (w 0xa6c0c181bb0016 0x16fc34d400b85e6 0x2bcc41942f38912 0x4545a28c4e8b7f) (w 0x117622e88ae9057 0x2bcc45d482d953a 0xfbe15c83ee905f 0x2472220c4410ef1)))))))) (q (q (q (q (q (q (q (w 0x1fd42c547798c12 0x64e3b28193125e 0x162e17b8c6b1769 0x2bcc22f854b1205) (w 0x15540c881e68a97 0xeec008878a9073 0x1edc30f483d8b62 0x272c2ee89d4907f)) (q (w 0x1fd430482509083 0x210e19c8337027a 0x2f423f6c6c70fd9 0x153453548458b0a) (w 0x21262038a62908f 0x210a428c5af0f29 0x1e7c3cd89210fb2 0x2bcc41648438a96))) (q (q (w 0x20b657989031832 0x18fc2e784931769 0x151447c463f8d4e 0x2f3454c883111e2) (w 0x214e32a81e5182e 0x2a24ac0490929 0x211c34d885b0916 0x2c7447888f90b5e)) (q (w 0x24bc24a88af16c6 0x9743f687650ece 0x14fc42188531096 0x25ec4b886bd0d5a) (w 0x226c45d87ff0a96 0x133c41688ff0caa 0x214a005caf31206 0x25ec35e86ad1086)))) (q (q (q (w 0x226c45d87ff12e2 0x240c267882d11fe 0x64c314449595e6 0x152c19984b50fda) (w 0x23fc44d88bb0ffe 0x11720c9c0b115e6 0x4f4389484395e6 0x2cac19a80450c26)) (q (w 0x1c5c49187671566 0x1d6c48c86290f42 0x20540ca84eb0eaa 0x299c54288f111f2) (w 0x19ac29f8843071e 0x9740c989050d5a 0x7405884951096 0x152c219800b10d6))) (q (q (w 0x240c32a88bb0ffe 0x133c579882d11fe 0x2c22388da8017 0xb45a4400b95e6) (w 0xa6c14e8b7b02ee 0x3062022c30d1622 0x2e22f8af30016 0xae44258c0708b9)) (q (w 0x2bcc00582bd1206 0x2c631789be8017 0x2d220c9c40b0c89 0x23c08e43358cb6) (w 0x20ac42d408f8242 0x2c169890505ba 0x1a04022443395e6 0x200448186550866))))) (q (q (q (q (w 0xeaa022c45f15e6 0x117c48144338c7e 0xb4c21986e9088f 0x241416d885b1406) (w 0x2c022883305be 0x1165798c1915e6 0x1bf40cb81a308f1 0x71460c41a3822a)) (q (w 0xccc55f868105a6 0x11443582d71066 0x2f7a005caf30016 0x2c2234045833a) (w 0x29c0c4400b95e6 0x12143bf81898522 0x16b434a869b0c66 0xf061e0848e838b))) (q (q (w 0x24bc14880af0389 0x1d9431986790eae 0x16dc12c8bc114aa 0x6220e2c6c905ba) (w 0x19e45e441898fe6 0x7640d744338efe 0x11761b98518835f 0x216100808503f9)) (q (w 0x16240d8836d1545 0x8062e6851a83fb 0xcc015820f0445 0x2dba015c2f700e2) (w 0xbdc05142238932 0x121640e8bb28147 0x31402689590f05 0x6ec5d984850fe2)))) (q (q (q (w 0x12ac585404d85e2 0x45417b87b10f66 0x12563248988890b 0x6260c481990eb1) (w 0x1a0ccc08f13b9 0x200a28cc16b02d2 0x202228dc2bd0576 0x146e28d8837057e)) (q (w 0x291c0d581bf06a9 0x184e6198b488a97 0x7e2314c1ab06ad 0x6fc31441f98d86) (w 0x18fe2dd8a568c53 0x2d9a051c0c30145 0x95c41c455b8ab6 0x1f1c4d186688cd7))) (q (q (w 0x17a2389c5550f36 0x245a2f4c3af0772 0x742a882b702f2 0x154415b86688eb3) (w 0x1aec4414783803a 0x2dac40c82948d77 0x154435f8668852b 0x16bc35f87588f63)) (q (w 0x233400588208eb3 0x19545c882a89033 0x20ae2a189ec903b 0x20b60a382db0679) (w 0xbdc515820918e9 0x166e18c859a9073 0x225a1b4c2ef06d1 0x18d457d48438cba)))))) (q (q (q (q (q (w 0x214e14b828f014a 0x1a6a3b9c7730f11 0xc4a3c4c5b705ce 0xbc414e829b1322) (w 0x209661188248627 0x209242ac84d05ce 0x2152412c69b090e 0x21dc28f88250626)) (q (w 0x147e4418655179e 0x2132412cbcf1105 0x115443b43138626 0xc4a42ac82510de) (w 0x147c3ec879b16ce 0x220c422887d0b5e 0x151c27586bb1102 0xe3458e883710f6))) (q (q (w 0x2d8c20d887910aa 0xc4c22a886e8627 0x21ba189c82510ee 0x304443d8b1d0892) (w 0x24414f88750306 0x16bc28f87d90f36 0x19bc28a8c0d10f2 0x1f8c43b88830c9e)) (q (w 0x2204189887301a2 0x1f82189c8250d76 0x284166451f8d12 0x3541bc84308d77) (w 0x1f8e0c681e68fc3 0x24dc0bc863507ad 0x85c1e4850e82f3 0x25fc48143c98b7a)))) (q (q (q (w 0xd4c1ab842887af 0xeec00980090022 0x190c27d86e28777 0x81c3a487748b7b) (w 0x1d2616a83b4840f 0xd9e1b783670db1 0x1fa44bc82510c19 0xa92128c89d1386)) (q (w 0x19ec50942a5818a 0x54607e81508c1b 0x1e2233dcc011805 0x1a36cc4870d8a) (w 0x104c21a8a3d098e 0xbcc304877e8827 0x18cc48b42f38b5a 0x1de22d6c5b7149a))) (q (q (w 0x29c34c47758156 0xb8c0c685ac814f 0x157c35f82b5003a 0x66607d81988b5b) (w 0x1a664cd892f14b9 0x24bc4cd81910c7d 0x49c11980348c7f 0x248419b81e703de)) (q (w 0x2bcc47c40358e22 0x19e426883c08ef3 0x227448b869b0c2e 0xf8c3e2892f0b6e) (w 0x221e0c6690f96 0x134659a83791496 0x1bac374860d000d 0x20961b682788c1b))))) (q (q (q (q (w 0x20de17b8839023d 0x1efa422c5af02f1 0xb5c19e47bf80e2 0x3c2624855828e) (w 0x2176068809090af 0xd341a3831f04f9 0x6cc050890c90c3 0xba4383829d142e)) (q (w 0x6ce13683448143 0x2c1a136c46b096d 0x190416544b78b6e 0x21962bd8a1a90c7) (w 0x88c07e802900e9 0x71c57c4029875e 0x824088822690cf 0x1e32113ca2b1072))) (q (q (w 0x21223c6c2ed062a 0x1ec2c486230c1e 0xc640d94407880e 0xbb40c781631456) (w 0x6ce12e89d882c7 0x8ba087c10f1071 0x1143bf460f85de 0x2d1c1b98ae6808b)) (q (w 0x1d237ecb350dfa 0x215203ac4d101fa 0xc145a3484984ba 0x21e648a816890ef) (w 0xc3c41e85cf12b5 0x21ee187895a907b 0xb2a1e7c305079d 0x16cc57b487d862a)))) (q (q (q (w 0x5a243fc93f0336 0xc143408895142a 0x79c0e387849103 0x1f12442c257031a) (w 0x2474633848118fa 0x29c4142819d0a06 0x1b0c00e80a70522 0x120605685a90b72)) (q (w 0x16ec38a8aa11289 0x13f627e85f4910f 0x16b637089130b59 0x20022fac01d13ad) (w 0x2e0a01ec03d0d6e 0x13cc01740af815e 0x171430e402f8376 0x187649887788b8b))) (q (q (w 0x1de22b6c56d0ef1 0x243c3bc45658aca 0xe1629183849003 0x1de21c5c5230715) (w 0x13dc3bc44f189e2 0x14b6296877889ef 0x1de2295c52b0ef1 0x14cc3bc45fd8bfa)) (q (w 0x14e629c87788a67 0x78a29ec53d0ef1 0x15bc3bc41e38a46 0x15a62b487788adf) (w 0x1de22b9c5730ef1 0x15dc3bc465f8cbe 0x15d62ba87788aef 0x1de22b5c56b0ef1))))))) (q (q (q (q (q (q (w 0x19743bc46518ca2 0x195e32b87788cbb 0x16322b3c5670ef1 0x7643bc458d8a46) (w 0x13e627c877883b3 0x1de22fbc5f70ef1 0xe1c3bc45ff8bfe 0x77e0ef8778870f)) (q (w 0x1de20e9c1d30ef1 0x7843bc41d783ae 0x7760ee877883c3 0x1de2444c9bd0ef1) (w 0x291c3bc488b94b2 0x223e4e08778911b 0x1de244bcb230ef1 0x22d43bc4899966e))) (q (q (w 0xc8e19187789147 0x1de2452cac70ef1 0x27243bc48a7978e 0x22ae5cc87789153) (w 0x1de2456ca850ef1 0x14d43bc48b194fa 0xa3614687788a6b 0x1de2459cb1d0ef1)) (q (w 0x2c7c3bc48b593aa 0x179e2f38778916f 0x1de2101c2030ef1 0x305c3bc41b7836e) (w 0x22f659d87789173 0x1de2391c7230ef1 0xecc3bc47038e06 0x5ce0b987788767)))) (q (q (q (w 0x1de23a8c7510ef1 0x148c03448c197ce 0xd261a4877880d3 0x1de2462c9610ef1) (w 0x8743bc47c18f82 0x231e5188778843b 0x13121bdc37b0ef1 0x10043bc44c58a46)) (q (w 0x6860d087788803 0x1de2216c42d0ef1 0x28fc3bc48c99716 0x203e4078778919f) (w 0x1de2420c8410ef1 0x152c3bc41af835e 0x2076291881c8a97 0x5fa3bcc8430ef1))) (q (q (w 0x148c42b417f8a46 0x101e29184069087 0xd5c1ac872b08f1 0x62c0cf4523807a) (w 0x1a6c14780af0cf2 0x29c1988a210d2e 0xf419a40af9796 0xcd61ba89a8833f)) (q (w 0x82416380050101 0x2a3c48f822b0586 0xf7403880f90226 0x1601e82f707a6) (w 0x19ba089c2e109c1 0x2a3c01542c3882a 0xde4018802704be 0x202013c03d01aa))))) (q (q (q (q (w 0xf44c34031807a 0x97e01e83188103 0x2772163c03d0f71 0xf40974319807a) (w 0xdd601e8a2c825f 0x1f421e9c03d13d5 0xf41ab4415807a 0xd6601e835886af)) (q (w 0x2a3a1a9c03d06a5 0xf459e44e1807a 0x63e01e818e8e57 0xc8a135c03d04d5) (w 0xf41db4323807a 0x1ee601e8b2e876f 0x80a3e8c03d1455 0xf45f44203807a))) (q (q (w 0x1cbe01e872e90af 0x8f213ec03d04f9 0xf41a4423d807a 0x5a601e81688693) (w 0x10b208bc03d022d 0xf404b442d807a 0x1eee01e87ba812f 0x203a372c03d0dc9)) (q (w 0xf43d9480f807a 0x1e2e01e878a8f67 0x132242c03d0909 0xf4042404d807a) (w 0x1e3e01e878e810b 0x20e21b3c03d06cd 0xf40a84839807a 0x166e01e859a82a3)))) (q (q (q (w 0x662314c03d0c51 0xf428c4199807a 0x20de01e88368a33 0x1452050c03d0141) (w 0xf41134515807a 0x58e01e8162844f 0x43a181c03d0605 0xf443c410f807a)) (q (w 0x220601e888090f3 0x23fa01ec03d10c1 0x25c242486195e6 0x234657988e6890b) (w 0x234e2e584f30735 0xd246ac2d510fd 0xb54490833d031a 0xb3407c827c806b))) (q (q (w 0x95c3f148d98686 0xed617083b48fc7 0x5a246ec25f0695 0x237e0c78345063a) (w 0xf460982390e5d 0xbbc18a82cb149e 0x97c16642398d02 0xb363668ad48597)) (q (w 0x1912470c2fb12b5 0x28d2471c4f90cbe 0x197c62248e58b96 0x5437148e783b2) (w 0x1b8e5ec850e802b 0x1d2474c6610c89 0xdd203ac497075e 0x29ba0abc8df02ae)))))) (q (q (q (q (q (w 0x31421648df8322 0x2d64300454b8a96 0x24bc3a185070e72 0x1d943b3848d1336) (w 0x16bc15c821f0f2a 0x1512475c2df04ba 0x19bc45c86bd175e 0xb94245869a8a8b)) (q (w 0x86c07c883691db 0xf9a270c41509c2 0x150c0bc48f3846e 0x23d617185bb0336) (w 0x180247bc63f0f89 0x1fa439c80210916 0x24bc28385090d36 0x245c3e2862f1336))) (q (q (w 0x18062a886bf0cd2 0xefc1b2877307f1 0x195c0ef8b52877f 0x1afe27888648caf) (w 0x1dce10785cd0451 0x29c05783c50c35 0x25444cd892f0a0e 0x1f140ce818b0c5e)) (q (w 0x1e0c3ac89170f9a 0x16bc005801d05b2 0xc6408e40af8aa2 0x4ac4db408f811e) (w 0xc661c585e6823b 0x1052181c2eb0605 0x2dc2d342198432 0x225a05bcaff030a)))) (q (q (q (w 0x6540bc41858b46 0x21f220ac5af0aaa 0x10ba2d3c20f0d12 0x89c013820910c6) (w 0x13843df81530fa2 0x54e06c862c804f 0x202058c99b0161 0x1194410408186da)) (q (w 0x116022828a8c5b 0x234423280071041 0x241455f841490c7 0x1cf44198ad1112f) (w 0x20c4478819504ba 0x23fc5578a670da2 0xa24544838f13ea 0x208412a89030caa))) (q (q (w 0x220c46880071032 0x118c410483190c6 0x23ee468800711f3 0x321435385cf00bd) (w 0x90c419405f8756 0x90e16982d7157e 0x256c254849701b5 0xdb42bf8733133a)) (q (w 0x103c1dd457f91a6 0x15fc34e85dd1212 0x186a2bfc69f11a6 0x303c1f980210316) (w 0x150427586170a0e 0x1a76603884a87e7 0x21ec41980ad102a 0x29c42c83f30b46))))) (q (q (q (q (w 0x1d5c4cd83e31876 0x1ffc19e87650ed2 0x1a3435e814b0836 0x1a721f9c8af0d02) (w 0x15fc47883f304ba 0x2a2430886ff0d02 0x20c446888210512 0x1c40c88fb115e)) (q (w 0xfce43188831206 0x1a760ca854702f1 0x25e08a80970f65 0x19541f98c6511fd) (w 0x218c48188fb115e 0x11e406a815087e7 0x45405185cf176a 0x1a0447084ad0b62))) (q (q (w 0x2afc051c8591066 0xb4c16c82d505ae 0x2064481883107e6 0x54643180071106) (w 0xb5c55f80a30485 0x240c16982d905aa 0x218c00388831032 0x240c32a84008147)) (q (w 0x66c54a88f08487 0xcbc4e8884b0306 0x109c41e885b1836 0x11e427c8243081e) (w 0x29434080d50186 0x19540a582891512 0x240c37388ff0d7a 0xe240b943f3920a)))) (q (q (q (w 0x214a200c57f0ace 0x1d5c4cd819b0b66 0x21ea213cbc10eca 0x23c4213885910d2) (w 0x23fc41082890802 0x265c48284ad0dce 0x24142568a050d02 0x1a7c4a585228d3f)) (q (w 0x20644818905095a 0x21ec2d88b5e8d3f 0x22dc2cb88b4902b 0x13c41bc83890a66) (w 0x14ce373857f0ace 0xc3c03882231029 0x14cc478842710b2 0xfcc50286810d3e))) (q (q (w 0xa2454488d1095a 0x195400388191042 0x1b9c47f80a302a2 0x218c44189051206) (w 0x212c0ca8a6887e7 0x109e41980ad0bce 0x100429989630a45 0x240c32a88190512)) (q (w 0x109c478868109e2 0x23fc35e88210296 0x2ed2200c9030dce 0x8762548497043a) (w 0x228c12a4427954a 0x103412184270a46 0xa2454483f30802 0x1c40c88d11042))))))))) (q (q (q (q (q (q (q (q (w 0x28c0a889030caa 0x90e4318883120a 0x97402481950e19 0x14fc42588f10da2) (w 0x2abc455861d11fe 0x22b4457814b111e 0xa2454489050486 0x240c00388d11042)) (q (w 0x28c0a888631106 0xfce22688da8487 0x100646880071042 0x952213c68b0c89) (w 0xdf212ac46d070e 0x9545d18aa51112 0x240c32a88210802 0x103c1d788d102a2))) (q (q (w 0x218c00388831032 0x954278842684ab 0x240c32a840f02a2 0x218c00388831032) (w 0x17840e2885a84ab 0xdcc22e88b511fe 0x1ffc45d856709e2 0x22da0e2cbb51136)) (q (w 0x212c4bd85750712 0x23fc37f8897115a 0x23c4364868d0caa 0x5441218255038a) (w 0x20841448a891206 0x220c46880071032 0x194c20041c590c6 0x240c0a881c50ada)))) (q (q (q (w 0x14ac1f541c590c6 0x20640e2815116e6 0x218c4418903000e 0x2344003882107e6) (w 0x23fc20a88f0838b 0x15d42b685671096 0x1a3432a894684ab 0x90c46886c904aa)) (q (w 0x2a2448181510146 0x220c00388210512 0xfac467437d90c6 0x1b240e2825506fa) (w 0x19540a880a30486 0x220c4108a891206 0xa24468800710c6 0x15ec0408a1a800f))) (q (q (w 0x28e1718a268103 0x41e08381050521 0x24b433686e90485 0x7645ee415193ce) (w 0x19741c38538838b 0x19f433f80148487 0x1d8c28442558c82 0x1a9c35182d30b46)) (q (w 0x1b5437680068513 0x266c0ca8288800f 0xad42ac86690f8a 0x17dc5204289803a) (w 0xebe36e88d086fb 0x23421f5c6e911a1 0x1b5c468416782ce 0x100637688d087e7))))) (q (q (q (q (w 0x2342213c49f11a1 0x1be4468444d8de6 0x11b625388d088bb 0x23420b2c16511a1) (w 0x1284468416182c2 0x127e25188d0892f 0x2342250c4a511a1 0xffc468449d893a)) (q (w 0x128e26b88d087ff 0x2342252c4c111a1 0x136446844a78986 0x100e20188d08953) (w 0x2342202c40511a1 0x5b446844098812 0x124624888d082db 0x2342260c4dd11a1))) (q (q (w 0x12f446844938926 0x56e0ad88d0897b 0x23420acc15911a1 0x5bc468415582aa) (w 0x5ae0b588d082df 0x2342261c4e711a1 0x138c46844d789be 0x137627288d089b3)) (q (w 0x12ca26fc4cf0e01 0x133c37d44b3899e 0x133e26786fe89c7 0x1462003c6ef000d) (w 0x4b408e407b80f6 0x4b63468150823b 0xfba0a8c6d10831 0x12b437e43ef85ba)))) (q (q (q (w 0x6ce15c81b28833 0xa2272c2ad1091 0x106403a40298932 0x10660c6888680eb) (w 0xe0a273c5af0c01 0x1b1c12843838c9a 0xdd42ff862284a3 0x109c35345198062)) (q (w 0xd12299c2550a57 0x56c0b7837504be 0x100c3124539831e 0x15d624f86aa8acf) (w 0x1a8a2bfc385086d 0x165e00a82550b8e 0x31322ffc3870869 0xe740da81bf01a2))) (q (q (w 0xdb4446842d0746 0x344077454b8a96 0x152a30ec16d0c03 0x127426b454b8ad2) (w 0x103423b462587fe 0x19360b680ee88ef 0xe1c14683670739 0xe92329c403097a)) (q (w 0x129c018827b080a 0x14860da85208cdb 0x319a33fc3870739 0x5bc26e469f8576) (w 0x2c42646ab880a 0x4543d146c7900a 0x1b1c06080d30016 0x1ac14146c98192)))))) (q (q (q (q (q (w 0x9a4106823b0452 0x1b1c364846e841b 0x30606080d30192 0x702069c157031d) (w 0x2e4c08941578026 0x7061598257031a 0x15d2114c3010535 0x764462423b8de2)) (q (w 0x7645ee83888507 0x5dc0f1446f9192 0x15d6417873883c7 0x1dfa03bc82f00ed) (w 0x20bc39346c7905e 0x1b5641787468d93 0xa2a247c82f091d 0x20bc390428b905e))) (q (q (w 0x1b7641787608daf 0x18f21aec82f06b9 0x20bc09d463d905e 0x181641786048277) (w 0x942374c82f1239 0x20bc2d24251905e 0xbce41782f28b4b 0xf02376c82f0ee9)) (q (w 0x20bc24043c1905e 0xd641780348903 0x139a377c82f11d5 0x20bc05744e7905e) (w 0x1164178044815f 0xcf2219c82f0865 0x942379c25d0d9a 0x320430a83c1046e)))) (q (q (q (w 0x1f143e5892f07c6 0xb7419e81270b6e 0x203c3bc42518d9a 0x2cd425780108783) (w 0x17dc2e246f98d02 0x17de22a844c8b8b 0x1f64425879b11bd 0x1ab424587890a8a)) (q (w 0x17dc47f85b308aa 0x17de35e865505b6 0x17dc37dcc231065 0xdc61b884ce8dfb) (w 0x10421884c101e9 0x71c0bb81e90f1e 0x1ed430f85ed0a7a 0x103431f83890e82))) (q (q (w 0x212c2c681c30c86 0xa7c01d81830492 0x19c437e88cd01a2 0x1af432a86ad0996) (w 0x23fc2a982590426 0xa7a124c8af11e2 0x1a84218835b0a62 0x17dc466897d01a2)) (q (w 0xdc43da88331336 0x16cc12484cf02a2 0x22bc19988ff0aa6 0x1e6c277424991e2) (w 0xec3ec856d1096 0x121c466869b0ce2 0x16ec61188330bee 0x113437389050996))))) (q (q (q (q (w 0x22bc32a88f10492 0xb4442d42498d7a 0x216a1b8c48b0f12 0x108c1c882d1096e) (w 0x110c46d8c610816 0x1f643ed871907c6 0x324419848b06e2 0x14fc35e829f014a)) (q (w 0x113447f884b0ce2 0x1454466866f0d5a 0x210c01c84790356 0xe1432a8bcd114e) (w 0x233422a88af114e 0xb4645786550a2a 0x520e0c0ad0381 0x135c20685c7097a))) (q (q (w 0x100c21388db0d46 0x38c232886d08a6 0x233447f80070d02 0xa45da401588be) (w 0x2bbc4ad85d90b8e 0xc3406b82a10d02 0x21ac22f88cd11fe 0x194a014c903002a)) (q (w 0x2a3444143718ade 0x1c4c3f2818310b6 0x1f743ec89210ede 0x11ec24b86931066) (w 0x14f2260c5af057e 0x2e8c0ef83670b3a 0x13043dd83c1101e 0x10d425e837111fe)))) (q (q (q (w 0x236c478840d070e 0x1994435886d119a 0x38c3238627003a 0x1306229845f08ca) (w 0x19741c383710869 0x236c47f8371881a 0x1194071843590da 0xafc2608ad708a6)) (q (w 0x21ac174859a8983 0x172442d82e70832 0xdd401885fb0c42 0x12440ad8833176a) (w 0x189426e847b092e 0x132e20186ab09ae 0x12a435e82e9031d 0x166447444a98232))) (q (q (w 0xd9c01885fb0c42 0x1cb45d185bd02de 0x103420184a90f76 0x132c2538375097a) (w 0x46446d854f0d7a 0x18c1f080da8953 0x188408684310bf6 0x142c2d1869106b6)) (q (w 0x1d6c39889230a12 0x2b417282970eba 0x5bc0b380311066 0x1af4071872d0272) (w 0x3182031c86b06ea 0x18842f685250702 0x1d5438a87a10b46 0x20cc05682e5052e))))))) (q (q (q (q (q (q (w 0x654031847b092e 0x129c1ba84a910d6 0x103427584cb097a 0x236c47888830806) (w 0x319c35e811910da 0x13042a780690c32 0xafc0718663119a 0x114c233845f08ca)) (q (w 0x12742488bb480c7 0xdb41108a37021b 0x236c24ec57b07c3 0x38c30c811910da) (w 0x18c2298465057e 0x152c370886a8953 0x2422260c86d086a 0x1302248c40f0922))) (q (q (w 0x114c23280e30952 0x18e22f88cd00c6 0x11740b7815b0a31 0x11ac25c8bb48953) (w 0x117420184dd0986 0x2f43f744c19106 0x132e5ee80911802 0xad4285c85d10d5)) (q (w 0x236c20688890c32 0x115c22588af119a 0x18c41086c108c2 0x13c42e284c08a2b) (w 0xb3a260c4030ade 0x171408642cf81a2 0x14d228cc5650986 0x11e41b9803103ba)))) (q (q (q (w 0x25345d184bd094e 0x10fc2b2865d09b2 0x77628c8409081a 0x3bc60080bf08f1) (w 0x142a05fc16d0f82 0x220c15d8c67003a 0x23345b98385017e 0x22bc227845b11b6)) (q (w 0x10fe28a80631042 0x192c34f80bf1105 0x18c41088c711b6 0x25f205fc43f0a2a) (w 0x136615a886b05d2 0xc7418f827b01e5 0x106442d82770696 0x130c23d861d10d6))) (q (q (w 0x464069840305a6 0x5b426c86690d7a 0x2fc034869f1106 0x145403188210cc6) (w 0x1a64788559087e 0x5b4079805910ad 0x2fe0b589a080b3 0x1a7c00e886b0996)) (q (w 0x236c33080591106 0x10fc03488cd088a 0x156428a80631042 0x132c46d406991e2) (w 0x9de00e864b10d6 0x1374239899f04d9 0x164201838b0986 0x5b434684c10af6))))) (q (q (q (q (w 0x1e433d426d9106 0xccc22e826c8833 0x1b84300886a84db 0x1114466826d11fe) (w 0x20840b6805911b6 0x10fc034851500c6 0x191c05f827684db 0xdb424b8bd6817f)) (q (w 0x9b446d8445119a 0x10fc34f888300b2 0x208428a80bf00d2 0x28dc0ab426d80c6) (w 0x22342a587230972 0x55e278836d0922 0xe1c21b81e10cd9 0x233422288db1116))) (q (q (w 0x158c47f88af02ae 0x9b429f854f0abe 0x794410851500d2 0x3f4047406980c6) (w 0x1644145408f8d16 0x197c14141578796 0xd140b7825e84db 0x1ad213bc2eb0f72)) (q (w 0x159a141c659094a 0x102426e428b8b12 0x10de25e84d68797 0x18bc3d88799137d) (w 0x1dbc3ec86930c4e 0xb7c53c443f8b5e 0x97c0b7803c8973 0x132e0e38bdc8983)))) (q (q (q (w 0x137213fc27f080d 0xdd2203c15b094e 0xba40c78c13023a 0x2d945f78890823b) (w 0x594018418f85fe 0x24841288baa85ff 0x129e3668c670f9a 0xdec5da840306f9)) (q (w 0x159442084270926 0x7ba1bdc68116a2 0x2ed402083d91272 0x104c146867f074a) (w 0x100c2b7865d070e 0x116c22288af11b6 0xdf621386a2851b 0x153c2ac837b11e1))) (q (q (w 0x2a94471861287b3 0x175c2e38bb5081e 0x233421386a3129a 0x20843408741051a) (w 0x197c1ec8611002a 0xa361bd88f1032a 0x103c2eb85c70f15 0x109c57186a3129a)) (q (w 0x1f9c0b0872c8827 0x233422d83251066 0x5441086810826 0x266c0ca865f0c22) (w 0xccc158828d0eae 0x24141ec837b11e2 0xa3635e86cf0d86 0x116c2798475115d)))))) (q (q (q (q (q (w 0x109c24988cd176a 0x6544788b51093e 0x64c211437b8306 0x15ec49a8a3706b6) (w 0x13cc457875d0cc2 0x2ed422d832511b6 0x124c4668445016a 0x11ec24f84270fce)) (q (w 0xdec34082b116a2 0x1af436786c3120a 0xea43948bc28327 0x226c3ff87a70f4a) (w 0x3dc0a281088753 0x1c7c38586d50096 0x14941f387af0f5a 0x724020839f0702))) (q (q (w 0x94c0f381ef0396 0xd6c1e383a90b86 0x248c4ef89ad029e 0x163c3d087310e2e) (w 0x2ed43aa875d0eb6 0x124c16b80b5064a 0x1ffc23d849f0fce 0x54367801d1136)) (q (w 0x22bc27586c3120a 0x277a07bc2b108b6 0xc943ad89231682 0x3dc39681611066) (w 0x116c22288af0806 0x5441086810562 0x24141bd83d90c22 0x23c435e86cf0d86)))) (q (q (q (w 0x269200ac28d0326 0x171c1698bb5081e 0x109c35186a70bae 0x23c42758015119a) (w 0xf64146837b0326 0x241434086cf0562 0x217a00ac6bd0d86 0x103c26d86e3014a)) (q (w 0x175c2e382d3176a 0x109c35186a70b46 0x132c29440f78d02 0x26b427587970f42) (w 0xe941ad8381070e 0x100c2c4805d074e 0x111441088af11b6 0x3dc466800b08b6))) (q (q (w 0x1b3c35e82b1003a 0x5442586c3120a 0x56407940f78cce 0x100c02e83e904d6) (w 0x2c22d8821115e 0x15f42138493119a 0x241436786bd16a2 0x42600a884b0d86)) (q (w 0x236c213840d1525 0x22bc22d844f119a 0x216c13985d90516 0x42447880f70336) (w 0x1b0c48286810d9e 0x5600a884b0d7a 0x2ee06380bb08f1 0x11e2063c6af10b5))))) (q (q (q (q (w 0x174558400d801a 0x426055882881ef 0x7e010801f052d 0xcb2010c6551799) (w 0x160c570414580ba 0x27da0a7c5811206 0xe423c84f5028a 0x53c20d8521036a)) (q (w 0xe45d688cc8073 0x9243374039836a 0xec01c838d0caa 0x53e0d6885b028b) (w 0x14bc0a782e91105 0x122c2dd8544829f 0xbf4419890510b6 0x233447885db0602))) (q (q (w 0xe41c688af0caa 0x53c29782d30076 0x53c0a28882829f 0x1bdc2d78544828b) (w 0xc2c41989050916 0xb4c0a2885b0ae2 0x19541c688af0a5e 0xec466803911e2)) (q (w 0x240c01d843a8073 0x2f7446d41458072 0x64e0eb89e2829f 0x726079807b1341) (w 0x75e2c48403074d 0x514457805d0391 0xec46687d70cc2 0x25aa01cc0391206)))) (q (q (q (w 0x20ca01dc2f51852 0x7540504145892e 0xba4527887d0546 0x18e44f440a1862a) (w 0x28644180a104d7 0x7440a7c453029d 0xa7c06c80c50a46 0xe4410800b119a)) (q (w 0x604481428d8142 0x3640628523051a 0x208400588cd053e 0x53a0c0c0a10072) (w 0xaf436183bd03b2 0x60c01c88210142 0x23c40d6885b0b76 0xa920a7c181036a))) (q (q (w 0x309c20886551712 0x208400588cd0302 0x2840a789030072 0x3e00787ba829f) (w 0x23340a7803b1209 0xe441080a10016 0xee2c189b08073 0x21da00ac01514ed)) (q (w 0x5a431640a180ce 0x1544422416f82de 0xd6c07b83a68303 0xdc4286840311b6) (w 0x1a6c466862f090e 0x248c3ec88ed0d2a 0x60447f875b1232 0x1564425853f077a)))))))) (q (q (q (q (q (q (q (w 0xb940bc8557115e 0x2b4625882081ef 0x22bc07b8297014a 0x5e42ac85571096) (w 0x17445740f785ca 0x150c2ab8349035b 0x1f1c41086690f92 0x1b7414b87d9015a)) (q (w 0x23fc00e889b0ffe 0x20020dac2e50302 0x10d2146c27300ba 0xa34410862d08a6) (w 0x19a42a18557115e 0x740da87570f8a 0x216c172818111fe 0x19a20c0c0f70b76))) (q (q (w 0xa5c3e286310a02 0x7405a848b18fa 0x2aec41041b585ca 0x68427c805d0486) (w 0xe1c46d41a183a6 0xdbc0eb83a30896 0x9cc0d0405580aa 0x60c36e88f08343)) (q (w 0x1ffc02e82050be6 0x216c13985891136 0x24bc3e68951002a 0x741588c670f8a) (w 0x23c4240891683a7 0x233414881fd0c66 0x74c410800b015a 0x1ffc63387cd12a2)))) (q (q (q (w 0xb5c42d801d1136 0x2aea0e9c0150562 0x2c466846506e2 0x23340fe88f10a86) (w 0x16ec07b41d78016 0x17445441fd8336 0x16240eb85431042 0x60c482821303a6)) (q (w 0xd720e9c1951096 0x266c2fa85070152 0x18cc31786770cf2 0x155c63389170f8a) (w 0x75e15882e5003a 0x22bc27381d311fd 0x1ffc07b818b03ae 0x2414172801d1136))) (q (q (w 0x17d20e9c0150562 0x270c02282870152 0x319c022c7c5125e 0xac4172801d0a06) (w 0x75e2dc85a90b5e 0x1f144a8892f0db9 0x68423c42058f9a 0x150c0c088af00aa)) (q (w 0x19a4425853f0aae 0x6d4466820500d2 0x16bc47f81d700ab 0x540fe885b03a6) (w 0x241444d87ff0562 0x1ffc02a4181803a 0x7f442d801d1136 0x19a202ac5af11fe))))) (q (q (q (q (w 0x16e402a8503008a 0x226c3ff85af0b52 0x1160fe82e5003a 0x2a41e2835d0c35) (w 0x17d4283869b11da 0x19dc33c899b125e 0x245c3e286330c5e 0x156172801d0cd2)) (q (w 0x150c457820311fd 0x212c02a85570aa2 0x3dc0ca818b033a 0x220a022c7ff008a) (w 0x11634680450302 0x137a07bc2ef1105 0x154443f4181800e 0x6d624d843c8343))) (q (q (w 0x2cc443580070c0e 0x1a920dac1b50d02 0x6d42e3868105f6 0xa46118820836b) (w 0x6d4373800710d6 0x66c0bc40298c22 0x1ecc2088478836b 0x74e184853b0f7e)) (q (w 0x51c41082c51065 0x2c4c23c41fd8296 0xbc4101c9910732 0x20cc24b81d2840b) (w 0x81441088190282 0x1a9a0e9c13903fa 0x2c6434083cf00ce 0x1a0402f41fd9106)))) (q (q (q (w 0x11e43ef8bb480bf 0x8ac1128071041e 0x2ed2107c11514be 0x11e2112c4ab0932) (w 0x1608a80fb000a 0xbac10c82270685 0x3f40028bb48433 0x86618a8218800b)) (q (w 0x20842c584590941 0xb2410d811b0176 0x86413a825f041e 0x894466811505d6) (w 0xc6a002c0051072 0x1dc2002c00507ba 0x2ed411e85e3004e 0x3f4104831708f2))) (q (q (w 0x1f44088882101f6 0x20e40b3812b044e 0x45417586af02be 0xc2013c00509c2) (w 0x8ac10483d50136 0x11e4016891f0046 0x1cc08f80fb01f2 0x1ac1654023822a)) (q (w 0x2ed434580fd106e 0x1384013810f0046 0xbac2d382eb000a 0xb9415a8bec800b) (w 0xc40b788948047 0x26d450a890301fe 0xc544f486390caa 0x14419402785d6)))))) (q (q (q (q (q (w 0xb634682e516b6 0x2f8204dc6c515b5 0x1d941ca87571336 0x51c16b84e50e1a) (w 0x208430684ad1066 0x9742a986bd08c6 0xab40ca86e711fe 0x115446640f99632)) (q (w 0x1e0207cc0f901f7 0x25444cd84e511aa 0xab43de87b51242 0x3f40a88aa881fb) (w 0x154c58c86bd01f2 0x208207cc6e711fe 0xc2c42d84630492 0x21ac58c838f09fe))) (q (q (w 0x2e3441040fd81f2 0x23343de897d0e22 0x3fe2f281510322 0x43e435897d11f1) (w 0x216c08782031031 0x3e407e886b01fe 0x1b9c47f8b190d7a 0x11244b988da81f3)) (q (w 0x212c07d85e7070a 0x3e61c7865501f2 0x1ab207dc5bb0369 0xd1207cc90501f2) (w 0xf4260815b04fa 0x5b41a540fd8de2 0x109c4a640ff88ba 0x44620184c2821f)))) (q (q (q (w 0x180a02ac1d700a9 0xcd45418a5f012a 0x88c3b980090bc2 0xbdc1bc80710066) (w 0x5ac20284dc8067 0x24bc08482f2812b 0x4263e687c512a2 0x15208dc41106ad)) (q (w 0x254436e819d0316 0xac400e86690f9a 0x37c18c817a80ab 0x5ac0ac803081bf) (w 0x5660d2803a823f 0x7ec43c805711b9 0x23fc365890282b7 0x240c08c890482bf))) (q (q (w 0x15c12f82a282df 0x6961a081fb02f7 0x3ca0dac16901dd 0x5a42278a25035a) (w 0x215a0d6c1a503aa 0x289446d41d78f3a 0x7540b481d7035a 0x1b7c46d41ad834a)) (q (w 0x2e2445741fb91ae 0x1a6c3e987a106c2 0x23c401684870b5e 0x2f34482886b1066) (w 0x2c640ff80bb0caa 0xccc481892b0b82 0x6b40fd86bd11ce 0x7540da816903ae))))) (q (q (q (q (w 0x28940d281c703a2 0x56c19f82a2834b 0xf60d28879007a 0x69402b81f311b9) (w 0x3ca01ec03d10f2 0xf601e815b90f2 0xf601e81f102f5 0x97a0bdc6eb0cdd)) (q (w 0x5b407f845d0796 0x6b626a886a834b 0x11ac12f84090985 0xf40ad41b5899a) (w 0x56e2e383ba807b 0x7220e8caf311b5 0x28640e841d795e6 0x5ae0b580f283e3))) (q (q (w 0x4d42bf41f380ae 0x26840188adf03f7 0x2f740ea81d903e6 0x7ce0f881d10cc2) (w 0x7540ec81fb0061 0x3cc02e805717ba 0x75a02bc1f103a2 0x2bcc48141d58cc2)) (q (w 0x24407481d483af 0x21aa02bc05703a2 0x1db419c40e995e6 0xca450c87d683a3) (w 0x78c32f41d5939a 0xa7c19482a3054e 0x1fc0ea88cd01a2 0x2ce4168407f939a)))) (q (q (q (w 0x64453941d58caa 0x216a0f1c547108e 0x9740f181f1840a 0x3cc2c2804111fe) (w 0x71c42588b30ce2 0x1e44d084190083 0x75447886550552 0x1e64e6807f1206)) (q (w 0x914020807b0061 0x75447889fd0552 0x7c2020c65500f2 0x1044bf81d50492) (w 0x1ee22d89028083 0x7fc0bb8bdd0fad 0x1fc04887d680ff 0x5aa03fc0411206))) (q (q (w 0xa7a0b5c03104f6 0xc9c15181db03fe 0x240c22d88af02d6 0x115c03c804100fe) (w 0x23fa03cc0411206 0x1b341be89cb02b6 0x10c41ad882b0d7a 0x1fe213868109b6)) (q (w 0x241436188f700d1 0x23c442d855901c2 0x34414f81ab034e 0x22ba070c97d05a6) (w 0x158c2a788f1085a 0x23ba0adc0d10ab2 0xaec12981f90622 0x1a43e687111242))))))) (q (q (q (q (q (w 0x10c203ec18300fa 0x112c08784270f1e 0x3840ad807d120a 0x25f4048829f11b6) (w 0x240c03c88cd01a2 0x16a03cc84b0082 0x16e18f825f04fa 0x2dc203ec305188d)) (q (w 0x1bc100849101b6 0x1a4482406f8b06 0x91409a827a8123 0x10e450c8bdd0392) (w 0x2dcc330840d070a 0x386579885a81b7 0x24a09ac6d109c9 0xea049c6770bde))) (q (q (w 0x7c0be403b89ea 0x2f845de8285050e 0x172c470415b851e 0x8d40e6416b8d12) (w 0xd440bbc5250a52 0x29c38487770e76 0x6740c587a112a2 0x319c41587c30f9a)) (q (w 0xac400e86c305b2 0x13ac2a1846708a6 0xdfc44e86c682fb 0x6ae3f482e51386) (w 0x11740b384970221 0x7642bb805a8393 0x1f4411f878480b7 0x316426141d590fa)))) (q (q (q (w 0xc7c12f8099012a 0x1641a3834d0642 0x19e4363409582da 0x1c5a840998cee) (w 0x78e2368b3083b7 0x7c61b685691169 0xf4a0fdc6f10a65 0x80625282830d56)) (q (w 0xd5a102c19b0a1d 0x292c21786f90026 0x82625684d1166a 0x2522107c3ed10d5) (w 0x12bc06b82090a2e 0x3102104c68112b6 0xc5446c42198cfa 0x314c07841d583aa))) (q (q (w 0x55417f40f181de 0x1a04236889e82ab 0x73611981cc8437 0x7360e688f30a4d) (w 0x1b22111c2370c15 0x14aa09fc13f029a 0x44080414d85ea 0x17e457a83430256)) (q (w 0xf7c18a8a4f03aa 0x21dc13781b100fa 0x242c206803e80fb 0x6b4478403f8b42) (w 0x3f40bf803e8203 0x1bac0eb887d11ce 0xfe01e86810472 0x2cd42598a3507f5))))) (q (q (q (q (w 0x8441d883b90b96 0x75c151803f00fa 0x1a04375887d03aa 0x3f45128239062a) (w 0x1f618280e0807f 0x168c2d983ab01c1 0x5fe17580e08257 0x3820d6c5af0135)) (q (w 0xe5c26b42118e56 0x196425283f3129e 0x165a113c4271746 0x2022115c403086e) (w 0x6c4070423d8626 0x8fe27c83588363 0x29320d4c1a901c1 0x11e2051c5b70146))) (q (q (w 0x103416741bf837e 0x91621386a88487 0x240a124c2e70c7d 0x9be410825f88ca) (w 0x382139cb7f01c1 0xbe407042758baa 0xe240db803a84f7 0xee20684110236)) (q (w 0x3820dbcb4701c1 0x271c070402f805e 0xffc23b87f884fb 0x200a141c4c30222) (w 0x22940d788170ab2 0x200a0d7c8210c92 0x155c2b1881704da 0x17f40d78387101a)))) (q (w 0x192c40988210c92 0x15745698816835f 0x6bc40d85510d66 0x192c40986490cc6) (w 0x9b635b8820835f 0xa363668713107d 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725355524),(1,72846230087339015056490629),(2,139650930155677),(3,141304224686133),(4,128657491853445),(5,5704785945),(6,9371914352435316072580),(7,990909030104211603),(8,128657491853459),(9,128657491853475),(10,1143985231972802613),(13,207998410152006948694886785030),(14,974901),(15,11363505130768479723525),(16,16711983273),(17,63144577098891862130868144795837300765),(19,139650930155667),(20,139654957244573),(21,41875550172945382252318836693843116165),(22,1144020416613294133),(23,1058471819668267052),(24,11678236816),(25,39881485072767203977884939447761535109),(26,4828285577335654648110765186082675933558571032),(27,13208400238713586335751),(28,17047134377),(29,4990039803419388945244282319568998),(30,12953395353),(31,139101174464681),(32,9372067485268745330753),(33,732891937394506636878170759173),(34,628912230195431857293741170717),(35,1139547607674495133),(37,9740205143287027277828),(38,9224480048271486001325),(41,8449514104402369257605),(42,4237315833064323780608488069412824096876765190),(43,11342651478),(44,968384433756512352),(45,905329640792727654),(47,9445877019147159175341),(48,792320315233419994807744667677),(49,13873095526462532165657),(50,742796666782169733297973993489),(51,1144053409278304469),(52,1693493106257633321),(54,76472122102460217629507729),(55,38053472030295098505611954698312679520),(58,76473007685816483275055252),(59,1783450743219552262),(60,1144013822429962305),(61,139654620422217),(62,139101174472748),(63,2832539041362410612711943338240523647538626596),(64,72846488526425624830746756),(65,9371936898474556276882),(66,8560068465856641007774),(67,111225898279994892218408969),(68,9445872513899338145965),(70,27038940060053916451888348754959870716608491257862),(71,990912327162503316),(72,1693493114780459049),(73,2596457948433374542109510040256560),(74,9445638295379881697376),(75,990909028761968797),(76,1783494180170465346),(77,911161652015353446086694477872),(80,628950013739489810020012925101),(81,2596457951153641873971540679565348),(83,11363464596172608577555),(85,11363577188362517651475),(87,1427417853996285948907733908844060196714258438),(88,126035055102833362311913508),(91,65969186483454131075741808798130651142),(92,1703885825068828578298268649308164),(93,1144003376331301013),(95,1143998426112778336),(96,7084364962158684577836),(99,9371936869333941256236),(105,1153054008711544985),(109,1144032517147533415),(110,76472380379406792505098386),(111,1031441426146467993),(112,1409068),(116,1474612),(117,959359640101134483),(118,96718788228416319479160864),(120,900812294719701124),(123,139654956818496),(124,9482770505089581621321),(125,316950432826297971418943889453),(126,1139516821214666848),(127,8892199942721503436896),(128,107603769972680707976560743),(131,93090719456954875975573533),(132,62642465759304129854658517055805169670),(133,703182888937228214509074882586),(134,1144042963045359712),(135,1139527813981954144),(136,9445818454209255964768),(137,93089354384378223936118804),(138,11611168925),(139,9224457514877501808793),(140,1144046255405506681),(141,117112149655684),(142,140753663172789),(143,95668317397088),(146,139652339662945),(149,1153060600411955301),(150,1139547611433074741),(151,122607426191521),(152,9224353924939045372050),(153,855787293830709395),(154,96718234970215893875105821),(155,139651399295061),(157,14610114065644726231046),(159,14462684238689358585862),(162,1144035815681949724),(164,96718788228420167501291537),(166,9445872513898264305760),(167,139650124816509),(168,111225344823623436009480237),(169,117110136479877),(170,95668317429856),(171,277332120513260106701752254508),(172,8449626716386238996643),(173,484613267882874779290760421761296852353030),(175,1144050660901134433),(176,88521223381088),(177,140753663172765),(178,88521223315552),(179,106113677893728),(180,106114550341785),(181,1139539913710674077),(182,106113677860960),(183,1144052860462170241),(184,13134550210374026240036),(185,127556637712486),(187,7261830582517546880698291272876066),(188,2596457946922069666592843721252900),(189,139104933036225),(190,170161290123243752202496870709308504088582),(191,12953559084),(192,77682855995776426979369013),(194,1121522212303380582),(195,13134568226422339739683),(196,540419576483752627429848576620450254364678),(199,1031430429687914580),(201,8892375574860163776614),(203,1139536611417235589),(204,75565981140072006790840467),(207,1148555354805780612),(208,7221300426538369927574301683654701),(209,9372085526057949962397),(210,8892330548759964622944),(212,125905155678252),(213,4237560836867048506632282142964554068142563334),(214,911161652015335430038917554224),(215,684613671800610840),(216,125905424130092),(217,96718234970215894344867865),(218,42540448193911139903282079898535182432),(219,9335178527112722612268),(223,9371977413275996668050),(224,34154847867463557793947673),(225,1026915284316102803),(226,14429790310),(228,8892290020762505683040),(230,4081523704532057265540214394189088912665018402),(231,1324114368627269666),(232,2596448046424069770458730659774496),(233,1144013822764785697),(234,1126006022332555421),(235,2031736),(236,11342766182),(237,1139543212245614645),(238,348491351604534915182358708332477452959840),(239,11208515686),(240,11745419366),(241,9445872513896116625504),(248,1062975420436652134),(249,92919000989782),(252,792319408538911166999258570793),(253,9335011878531535175776),(254,76776124719543667448455232),(255,1144013822027309205),(256,77380661420831976885592160),(257,1144017671593238681),(258,107598382910851808959569965),(259,1463728156099043362),(260,9335083942722307268765),(262,2676410689428704819071925792446893775610208413),(263,1144031416293761076),(264,1153060605781082156),(268,1153060608600219836),(269,1139536611417235552),(270,76776124706037268290879590),(271,792320314938127971691268382745),(272,1031445275377049801),(273,108203214755541699262930991),(274,1144042963045359773),(275,9408979006509391880288),(276,139101174407332),(277,5192923329040604198514467232358496),(278,108203214755541699262816303),(279,140754468700348),(284,140754468479145),(285,9335115463521987952736),(286,1121501872478748696),(287,124804368728166),(288,116561655308313),(289,8412683688642851807385),(290,9335178530960543547488),(292,1032480683002389265716452073501),(293,90673421260580225223573545),(296,282134123470868113292920834463773557415359365106737158),(298,1139548708729856096),(301,792320313167218020417991319569),(303,139654620520473),(304,752701397534941437366261555216),(307,11363487112521276825641),(308,8670987623278172209315),(309,2056385),(310,11141316632),(311,139654620971105),(312,8892393618948440531092),(313,12148088876),(314,132507057823788),(315,1153027619291504736),(316,1139527816867717273),(317,16980090924),(318,139100368953388),(319,77380624486803734090883175),(321,5192893614550652426603984629735520),(324,5192923331760686900783630443257897),(325,77380144848939819975647328),(326,2454451369740028034308678749626409),(330,174245343343134344300758115191893791113236),(341,38688024583650033143226409),(352,792355978803425100995376881705),(353,1148554810687676614),(355,137450564591760),(358,113643491687327862933094441),(385,140750441783453),(393,1121501872479477824),(401,12953190502),(402,93090424349583742737874973),(407,38688024543113237846294548),(408,940927521867928823721949044781),(413,792320314347832162432544219161),(424,179226167279687),(425,108312768168068),(426,109412279795844),(434,11953868503918762827780),(435,1053962173867958469),(436,140754468831425),(440,8892299034559366611040),(441,1053968221517553861),(442,132504104607902),(443,141303955857504),(446,9445872513899808071776),(447,8052879203663402837717342092500998),(449,15238118547024050315337),(450,13423403111),(451,118210990497894),(453,14362927207),(461,9187541524128665870537),(470,129205368488109),(471,141304358969440),(473,122060220735590),(474,93091014604860054992822292),(475,1058471818124632210),(478,38690090826179362685386788),(479,29017319088586640263872516),(480,9224362946984592973926),(484,7221280614359363798183568682098724),(488,139103590645933),(491,17181950072),(492,633902076238798165035675549737),(493,1067479020399337635),(496,628946386297925653784226766944),(497,3481969),(498,1153060607123366045),(501,141304224751712),(502,117110941851805),(503,96718677692073662367473689),(508,12396644407632368042000),(509,139651399491681),(512,141304224686176),(513,132505178546272),(515,9445701354021337686112),(522,316950433158339364745715818537),(523,851279845576245272),(524,900812295189553305),(526,93089686439286747905204244),(527,792320315233275876870889742368),(530,792320314347832162433081188381),(531,139103053717600),(537,8032775076166156768013487738208316),(543,2596457950851410621751307496923172),(544,7895936126960530104405),(547,139654620422169),(550,141303956250720),(558,141303418986592),(567,125907504537702),(569,8892362084954620371142),(570,9335137994716479037604),(572,139648849559684),(578,9224480039473849409693),(583,262472305979671137239836409884),(584,1031444725486919776),(585,139103053766752),(586,13872528070709923864632),(587,121510330343520),(590,76775681907615007061385312),(591,139103053652064),(593,141302211256416),(594,140202699579488),(595,1393961291182158788191938478273566635142258694),(596,72846340857886445178503264),(600,52594656447348684939755667),(601,8154442781860312612961),(602,1144046259633397885),(603,911162559152462532824600518697),(604,792320315380849830560815882265),(606,122610245099616),(607,6936691930377474965644),(610,135251205832807),(615,9482770506746634436705),(619,1153043565163184224),(621,139102919499924),(623,9482770504547611181153),(625,9482770506747171700833),(626,792320314938272089628928712733),(630,13134563722822712401961),(631,13134644787066249257001),(632,15369789542),(635,15772442726),(638,1328622920084013102),(648,6247611080734191183455451481448468),(653,864783497633407033),(654,38688024583650032807649300),(655,138004078960837),(657,10872832132),(661,9445872513898264363104),(662,128108339716198),(667,1044961020785565733),(668,1153054008711544928),(669,959366238043398301),(670,9076870065234516426854),(685,107599010086637867270250537),(692,128108474212454),(693,128108473950310),(694,136905372803174),(695,132506789159014),(697,136904835670118),(698,980563363789814059692827574301),(707,136905708413097),(719,21270183535847613577408441590000984100),(720,116558434082913),(722,14610330273066020192322),(725,9335178522163913654445),(726,4612231016108263841833),(728,1139548158436941981),(735,1277980),(736,141303955062848),(755,1384550),(756,1080994217999425708),(757,1139531112986681484),(762,316949223900293707005822386196),(767,9076798001593970139238),(770,2271899778577406276412820123099173),(771,140754468700317),(772,14020102025497146990652),(774,9482766001496397414553),(775,140754468700353),(780,13872528070709252390953),(788,1031440325292630162),(789,97025373290563407163236360),(795,15237560108916392214578),(797,11611218083),(798,237698391407338813264566026246),(799,1032480683002389265717458739241),(806,106113140949088),(808,16712130662),(811,140200685887590),(815,2023526),(821,89464680070537568997154854),(844,1032479775680835256241600561188),(846,2596457946922032773104696302149673),(854,141303955292256),(856,16576872550),(860,3547437),(861,1126004373064949907),(863,8892393618948440531046),(867,1783483732595408962),(874,1769972933713297474),(875,25942680000358967638270495531198781982528835207172),(876,14020088508101597437981),(881,881479806750528351035410128932),(882,579425157506257681335962509458),(884,262470491963644302907209203716),(886,284377893893036943150299829429608638730039427493576708),(887,95792390545793379291555804303629225250621020212273177),(888,141304224292960),(889,792318199317943646091219378208),(893,139650124685340),(897,9187550529676975063142),(898,14351864145614343290884),(899,12953493668),(900,14499438098204019703812),(902,21269757464107774800830190233114116104),(903,76770700660638330011238416),(904,3547433),(905,1042384203169138887723353219113),(907,3481897),(909,3547421),(911,3252489),(914,9445818464105330507885),(919,97318457319579),(920,3514653),(921,9187541524128263217353),(922,1126004373065146531),(923,14295474323),(926,38688024543114886778167321),(927,138004079018197),(929,3449129),(930,8671001142324062691491),(932,93091014645394101443600404),(933,3416365),(934,2535558722512516134796365530431500),(935,3481901),(936,137454323122278),(939,3416373),(940,309521583996807468466944901145),(943,1761473),(945,38690090794651963519049769),(952,139652204601369),(956,1126024166086713446),(958,954852191243370580),(961,113643749955255696164823065),(966,106114684526745),(967,108312969625746),(968,1031445275242340485),(969,3514721),(970,2596457946921626782605488106635296),(973,3449189),(976,3383655),(977,729666712316706840),(980,89464606297072073175277604),(981,139104060407981),(985,990909030104055965),(989,990909030104211618),(999,1153060608197230765),(1002,8052879221495280078494403580338182),(1008,1031445275242373253),(1009,732894659248524234065264844838),(1010,792320315381066004991190474777),(1011,1144053408404865052),(1013,954868680628895769),(1014,792319408243763261820174270505),(1016,117110136406173),(1017,14647012061241271173124),(1018,114852675792884722775466044),(1019,316932297057183644436845010969),(1021,118779396986073865080848388),(1022,93394242224476089248718880),(1024,1085464278562046054),(1029,139651399491609),(1034,76776124724050017532616861),(1036,139652205051969),(1038,136900473274471),(1039,114852675792884723580772412),(1041,93090424327065744601096197),(1042,9335083942723179487385),(1045,316949224416996220593685069860),(1046,792320314347832159134009368605),(1050,792320314938127972791786840109),(1063,954862637341638700),(1064,21270183513564088075198794412203573280),(1066,792320314347832159134344937501),(1072,1966192),(1074,8892393618949313044681),(1075,1031417784163393575),(1078,139651399745657),(1080,139648178266197),(1087,7221300424120186246951716562313261),(1088,139101174341785),(1090,732918838097174094407449026601),(1094,1031441426146426982),(1097,139652204797977),(1098,12953428128),(1099,5152356019140486336288508004966441),(1100,1062975419899781222),(1102,14020102025498623565884),(1104,139648849559557),(1105,118210990071910),(1107,16711983206),(1112,1085497267937640550),(1113,16711753830),(1116,16711491686),(1118,999917328870744166),(1120,12752068710),(1124,125907370319974),(1129,9335174026812234309833),(1130,7221300424120186246954465341382701),(1136,1139548160517644445),(1137,137453047668838),(1138,9335110973117842399401),(1146,316950433453496299664311754797),(1156,1031445275242807497),(1164,3449141),(1168,3547457),(1169,3481957),(1174,1139547611433074881),(1175,3416445),(1177,2924865),(1186,93089501971846011145265193),(1190,120960574496915),(1192,3547445),(1194,138003474981012),(1202,139101174407316),(1203,1139527816666587289),(1205,16980025508),(1206,117110606307475),(1208,2040040),(1209,135254360367302),(1214,117110606307481),(1215,2097401),(1217,141304223498304),(1227,120960977641620),(1229,3416421),(1234,36558090557297016608508379380327030820),(1239,16510165155),(1245,2596448046424069770457630879645728),(1249,14020102025497146785821),(1256,2596309379608474481973849087016980),(1257,846776247359135892),(1263,13134626775416653520932),(1273,124809335447700),(1280,12617769117),(1281,2056316),(1282,120960709206164),(1290,137451571372205),(1294,137451571241117),(1296,14020102025497213894707),(1297,304564685462062108636824903716),(1307,1085496718383685828),(1313,8560320698775009304709),(1316,9445872513898734166197),(1318,93091900048575593386975268),(1319,137451907023002),(1320,93090424327065744601022489),(1322,2535603290470620526492734053548057),(1325,1139539909952176268),(1331,1153058410315161801),(1338,107599010140684363212816420),(1344,76472122102469014796402845),(1348,1144019870548434969),(1349,114852675792889672457035836),(1350,106115020202148),(1356,9372067513856114532461),(1366,1031441426750709908),(1369,732894659137843769623208861704),(1373,139652339015705),(1374,1144051209448726601),(1375,1144052856702607413),(1377,1144030857141657621),(1383,1017908634682949795),(1396,139650930286620),(1401,255),(1402,121510733267132),(1406,1062977070777917636),(1411,911162558709718157057434427433),(1417,103366241132707),(1420,141304224751680),(1424,954852741670437013),(1436,136905708314825),(1439,139100368904340),(1445,141304223629408),(1452,732891939054749633958316810245),(1458,106115020071060),(1459,107599010100150317097525289),(1470,2040001),(1474,1121518367436087494),(1475,3023169),(1476,136905708085417),(1478,89464679944441726964629529),(1482,911162558709727164258098479149),(1486,108312164204677),(1489,120960709206212),(1491,8560320691625230835845),(1498,139653681987788),(1500,14020102025498287956060),(1501,140754200338601),(1502,7221300422609028972433430093930532),(1506,792320314347832161333569462289),(1509,14020102025498220863548),(1510,136905708314793),(1515,990909029164490905),(1517,792319407653467450361688490009),(1520,7221300421399992323735570958688292),(1525,959366238043406493),(1527,125906699329699),(1530,792320314938127972792055275561),(1539,16711753897),(1542,141303955193920),(1553,12147990681),(1563,35394955060259093833725585774992965692),(1566,16510214313),(1570,16510361766),(1586,136905708413129),(1587,113643639274794002888007736),(1589,120409275465885),(1592,1031441424804323485),(1598,1032480683002335199981673553940),(1602,1153060609606656188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2039369 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3407081a7159d 0x17b40b98569102e 0xe1c0ef823f0a7a 0x1e8c32b88090a36) (w 0x204c0e288031146 0x7440388210c96 0x5ce0d786470c92 0x204a0d7c3fd0741)) (q (w 0x191c324864b0bfe 0x13c1fe839e838b 0xdac0e284c90062 0x190434186850012) (w 0x20843258813070e 0x19240b9826d03c2 0x12943bc85a0838b 0x1924410864b1026))) (q (q (w 0x192c40983b3038a 0xdac0d741c58c92 0x131c0188009009e 0x13dc29688bd0992) (w 0x9b40f081c50c86 0x2084324838702e6 0x382027c64b1026 0x15bc25441738376)) (q (w 0xfac4bf41af8806 0x16e02d88c08377 0x2c1a01fc2ef007d 0x95c5ca41c58b66) (w 0x78618580e083bf 0x8fe5248c850965 0x902136c92f0355 0x14ac45f88cd0402)))) (q (q (q (w 0x806340845f060a 0x220c437822710e5 0x117c233820110ea 0x109c206822a8403) (w 0x141c2fd8724844f 0xa62115c35b06ce 0x17441be424183fe 0x3c65ce80f0851b)) (q (w 0xb6346802d157d 0x382044c6810111 0xb8c08442998f9e 0xbb413581d48213) (w 0x9a627d826883ab 0x23a0f1c6f103c5 0xbc4070408f8936 0xa8e17e80e084d7))) (q (q (w 0x382152c30901c1 0x6f407042bd85ee 0x6e60dc80e0837b 0x3820d3c1a701c1) (w 0x176407042c58bbe 0x1ce03980e08593 0x382165c30f01c1 0x1c4070420b8416)) (q (w 0xb3e2e680e080e3 0x382168c5cf01c1 0x994070426384c6 0x1ae03580e084cb) (w 0x382163c2c701c1 0x296c07042e3942a 0xbc61d680e085d7 0x382179c89501c1))))) (q (q (q (q (w 0xedc07042f58c76 0xbe65f580e085ef 0x38217eca8d01c1 0x1d1407042ff8e6a) (w 0xc2629d80e0860b 0x382185c3db01c1 0x45c0704115822a 0xc3e1f280e0822f)) (q (w 0x38218bc4b101c1 0x14c0704197832e 0xe00180e080a7 0x38218cc5b101c1) (w 0xf440704047808e 0xc7e37280e08637 0x382190cc7101c1 0x13407041a38346))) (q (q (w 0x21604280e0809b 0x382015c02b01c1 0x9a4070432793a6 0x70e10981c284d3) (w 0x382194c7ab01c1 0x2204070432d9502 0xcfe58980e0866b 0x3821a0c48501c1)) (q (w 0x54c0704347902a 0xc0e18180e082a7 0x382106c20d01c1 0x25c07040338066) (w 0x17e02f80e0812f 0x382050c0a101c1 0x80c0704027804e 0x9de13b80e08407)))) (q (q (q (w 0x3821a4c5ab01c1 0x7f407041d383a6 0x1600280e083fb 0x382080c2130201) (w 0x86c070406f80de 0x84e10985e88437 0x382100c20101c1 0xbc08640898112)) (q (w 0x2a2c478851f0852 0x212c3f28765125e 0x170441088cd05be 0x190435e8833029e) (w 0x35c215402f8cea 0x1e3c15040e1892e 0x35c18484110862 0xd3615280e1092e))) (q (q (w 0x4c21abc1a70f1d 0x46a098c26b0416 0x103c208813102a6 0xe4430b4131869a) (w 0x16bc2aa86ef0a0e 0x23c44cd83e309d2 0x1343b287690c8a 0xbc16f821f0262)) (q (w 0xd344be88331042 0x74c13586bd119a 0x19541f589051136 0x23fc139884b04ba) (w 0x80c40c402f889a 0x220c135802f0836 0x19ba017c97f06ee 0xbe01783af0c9e)))))) (q (q (q (q (q (w 0x2142026c1b90235 0x9ac19f413184ba 0x44004852283a7 0xc9c02682a08013) (w 0x13615280d70023 0xcfc4b681b90a45 0x10ba150c26b0536 0x9ac14e40118022)) (q (w 0x29540588764864f 0x2c615c825d0366 0x7fa14dc26b0535 0xc9c15186df067e) (w 0xd541618440867f 0xa8401781d30efa 0x195419380bd019a 0x38c19f823d0082))) (q (q (w 0x1fac11e40bd84e6 0x612066c2a1005e 0x24bc0b9869b103a 0x1f9409887651186) (w 0x2c84413848705be 0x232c41d884f0572 0xa84017800b0296 0x1aec0cf402f864e)) (q (w 0xa6c343832b0372 0x20440608b21082e 0x218413980cd005e 0xa8436f86d30db6) (w 0xbe05e86bd064e 0x2064060cb7d1105 0x25fc15080bd005e 0x2f63628860805f)))) (q (q (q (w 0x56a004c0130011 0x1bb402a80b908ce 0xd3c00f8285013e 0x20ac14b828f0b72) (w 0x1f344a888f5077a 0x1f0c3d080371336 0x24bc16c8bcb09d6 0x742a186690f8a)) (q (w 0x8b404582608027 0x1cec0e6833703a2 0x1fcc38487530f5e 0xdc3e68921050e) (w 0x7433487c30f42 0x62c0ce84eb0a86 0x121c5744037832a 0x1f1449782d30d2e))) (q (q (w 0x2694466405580d2 0x1a5c205847b0906 0x1f643aa801d0c6e 0x492045c28f1232) (w 0x1954632809f81b6 0x1b5c21240cd95e6 0x20cc0e58147016a 0x22bc025811703d6)) (q (w 0x334466835f06c6 0x1c7c04586750d1e 0x1d9c3ec8bc50866 0x1d6c48c87310e2e) (w 0x1ffc071828f0eba 0x3ec0ca84eb1136 0x1a742dc85a90a8e 0x1af43088c0d055a))))) (q (q (q (q (w 0x1b9c48286f5157e 0x1084466411795e6 0x1f744a88297019a 0x303415681950d2e) (w 0x1bd455f86bd0c22 0x18cc57986e7120a 0x23345eb8832819b 0x33423d8483090e)) (q (w 0x1b9c482835b022e 0x45445040cd95e6 0x233441986e9129a 0x121c23e8285050e) (w 0x167c045847b0906 0x16a42dc80cd1446 0x2414156869d01f6 0x1bd43738c0d157e))) (q (q (w 0x226c3ff86110d7a 0x6542a384eb15e6 0x22e57988f112fe 0x3a40208c0d0cdd) (w 0x2bcc30886550116 0x161c425408b83ca 0x22e0458af30caa 0x22c2b686510ce1)) (q (w 0x336226897e8117 0x6d40d2408b8116 0x5b420c837501fe 0x22c2bc897081d3) (w 0x3fe16e81888117 0x319445784630199 0x22c57986551042 0x33601489048117)))) (q (q (q (w 0x18cc49785050d29 0x319c2fa87c502fa 0xf8447885430026 0x226c3ff884b0b12) (w 0x236c1b882b7003a 0x21b422f88cd08a6 0x1c48286bd01c6 0x240c232845d1106)) (q (w 0x242447840138116 0x31f414b847b032a 0x18c3e687c512a2 0x38c43682b70026) (w 0x233422988db081a 0x1af4045890308be 0xd4a009c007120a 0x31c15e81150332))) (q (q (w 0x23d4218895506de 0x2ab441988f1092e 0x241400980a5015a 0xdc415b86bd000e) (w 0x1034071886d08ca 0x117c466845311b6 0x8aa009c08b1206 0x12f43e2824d1336)) (q (w 0x1b0c63389bb02aa 0x44426b8431120a 0x72424b80291106 0x7405280ad1066) (w 0x150c0098403056e 0x114c46d837109d6 0x21b4232845f119a 0x45e071808b1206))))))) (q (q (q (q (q (q (w 0x220c14b8bcb006d 0x1f140e48951125e 0x19a42fa88330f9a 0x7444d8611008a) (w 0xde04589030a86 0x23c415b83b504ed 0x60c0cd8084824b 0x168c018824713be)) (q (w 0x1624145827f0c46 0x248c3e280691096 0x20cc092875b0eae 0x220c20381c906ea) (w 0x100c15b8037002a 0x236c1b888f10026 0x119422f88cd08a6 0x38c045890310da))) (q (q (w 0x241447881170063 0x117c4668013044e 0x38c436845311b6 0x1274045890308ca) (w 0x117c43688db119a 0x240c071846508a6 0x174c44c40138116 0xf8451b8bb50716)) (q (w 0x15ec1b684730922 0x266c0ad40378806 0x45e0028832810b 0x49614b818d0009) (w 0xb4c17082c90d49 0xa441980070d02 0x4e009802d120a 0x4c6466808b088d)))) (q (q (q (w 0x55636182dd083d 0x134008800f06ad 0x220c0aa82a505f2 0x18c3e6892107da) (w 0x125c01480d7120a 0x22c48180391096 0x3e009886b0262 0x1eec1b3868b05fd)) (q (w 0x9ac178810d1746 0x114c43688db081a 0x12e4188813101c6 0x1f34490800f1066) (w 0x240c36182bf00c6 0x21ac01c884b0116 0x11e2007c8830026 0xbf406c80c5034e))) (q (q (w 0x3c1518011853a 0x3e009886b0262 0x100434081e10a55 0x21ac098800f120a) (w 0x1a040a6400f8026 0x4c43581310802 0x220c22e811c809b 0x1f344908155018b)) (q (w 0x1344828063001e 0xe4425808b1206 0x240c232801310d6 0xa34141400f8116) (w 0x22c48180e3084e 0x5044c186810272 0x3c01488330286 0x4e04589031126))))) (q (q (q (q (w 0x2c0a081451199 0x240c01b880a809b 0x22c48188930116 0x436233890281b3) (w 0x30c435851108f1 0x4c605280d501ae 0x21ac01680e70061 0x4c482800f029e)) (q (w 0x281455d403181b2 0x13446688330262 0x254415f800b0282 0x314026c0630f9a) (w 0x4c48280311096 0x3160458903001e 0xa5c2dd80ad022d 0x21ac0168195177a))) (q (q (w 0x266c0268883018a 0x18c3e687c512a2 0xc442582bf0ab2 0x241400780d911e2) (w 0x3e04589030026 0x97a009c0051105 0xa3a007c00f0116 0x288434d86770c0a)) (q (w 0xb7431f40318d2e 0x16bc0c880b0809b 0x1d5c042406385ba 0x6cc38687650092) (w 0x52c368800b04ba 0xd12042c1950aaa 0x8440b4831d04ca 0x16c237407d80fa)))) (q (q (q (w 0x2540e180dc8163 0xbca04ac6f10452 0x16ec5dc40c582da 0x366497899b16ce) (w 0x1fd444e80b70d8d 0x94205bc0ab0c12 0x24840fc82530abe 0x6a06ec2bb0f9a)) (q (w 0x61c53a843f02e2 0x6e2af85af0c2e 0x2e2073c2751161 0x7bc00c828701ca) (w 0x63420e826701da 0x18f407f80768033 0x152412c84a681cb 0x117429c40ff8c92))) (q (q (w 0x61c27e81ce822f 0x266c33587a909da 0x6443e687c50e22 0x13c43641418b66) (w 0x19a422b845f017e 0xef43db86150282 0x16cc0c885590e26 0x3244b2404f84ae)) (q (w 0xad4441882110d6 0x87205fc2bb057e 0x21ac46d83c1081a 0x24400e864b0d02) (w 0x197c30a81410cd2 0x1c4c1de88cd0f6e 0x15642d98257009e 0x259c441404f8322)))))) (q (q (q (q (q (w 0x18444140c980f2 0x19c21385c706d2 0x1a043e682891242 0x21ac00e80070cd2) (w 0x79401485bf0192 0x18600788210ab2 0xcc42df820f1105 0x25444978249009a)) (q (w 0x241403487cd0f8a 0xfe2030c55900c2 0x93430b81e9010e 0xd0c3c388ff038e) (w 0x1b5408b8315188a 0x16fc169835f02ce 0x143c241848908fe 0x364124863f0cbe))) (q (q (w 0x64427785bb09da 0x266c3e687111136 0x21e3e583e30f8a 0x115c22f80c51041) (w 0x24140348559010e 0x3661718168810f 0x45e5f781ff0539 0x21c478887105d2)) (q (w 0x1af408e8118810f 0x23c2043c905010e 0x22cc457411d89de 0x95c2aa84ef035a) (w 0xe4425808b11fe 0x158404d4141805e 0x5044788b39115e 0x1f643ed879b07c6)))) (q (q (q (w 0x95c32a85b70db2 0xe4425808b11fe 0x144c1204141805e 0x1a9411f821317de) (w 0x2c64496897d0d02 0xccc0a089050602 0x40c01786550116 0x5061bb866e8207)) (q (w 0x5040818c230b7d 0x2d942df41038caa 0x50c06b87708287 0x13bc45941438b7e) (w 0x118c3ec88af0f36 0x23fc37589050db2 0xe4425802f0116 0x50c48186550cde))) (q (q (w 0x51659c88ae8287 0x50c0a5c8f108c6 0x81a0a1c9030caa 0xd9411a81750b2a) (w 0x143c33581df042a 0x16cc0a88b590792 0xb6c00581910aaa 0x1d0c3b2899b0e96)) (q (w 0x20b43b483e30ece 0x52c12b82b90da2 0x22c47f802f0caa 0x220c01c884b1206) (w 0xc34104414b8286 0xfbc5c3809a829b 0x15840a689050b6e 0x95c32a8b39115e))))) (q (q (q (q (w 0xe4425808b11fe 0x2cfc482409b805e 0x35c04d88f100c6 0x220c40c814b0b7e) (w 0xbc01c884b0286 0x38c481808b11fe 0xefc1e1874c80c7 0x2e3402184b7011a)) (q (w 0x5243f6833d0fca 0xb743b287410f6a 0x6ec48284b5009a 0x1ffc199800b0572) (w 0xbc0c8806304ae 0x23fc01c884b0aaa 0x19ba021c9030116 0x240c32a80430b82))) (q (q (w 0x18a414f404380c6 0x13606b80e10822 0x25fc35e862b043d 0x195445785610092) (w 0xae404588ff04ae 0xbc16d80391096 0x2ce4060804d0b7e 0x10c47880c11032)) (q (w 0x240c32a80e300c6 0x40c0208312805f 0xe4481802f1042 0x10601c8078805f) (w 0x2ed4207827d0f75 0x954354834905a2 0x78402f84df084e 0x208400783330cc6)))) (q (q (q (w 0x7ba021c02f0082 0x148c0c1809d0036 0x16fc18487f102a6 0x1c444cd83e30fca) (w 0x1f343e287cb1242 0x1ffc02189050122 0x97420d82bb0ab2 0x23fc36680391096)) (q (w 0xbc0208821001e 0x3c47f86cd009e 0xbc15d80411042 0xd2200dc0391096) (w 0x1e44104041893e 0x6c466800b0087 0x233200dc03911e2 0xe442580870022))) (q (q (w 0x80a008c2a3005e 0x9c23c404d8546 0x444b5827d0372 0x57c02740639106) (w 0x2fc0f1808d91fe 0x233404386810052 0x198c01c884b07da 0x6c0318883005e)) (q (w 0x115c04a409b91e2 0xe442580870602 0x6c0318883005e 0x233204ac41b0136) (w 0x23204ec09512fa 0x27441082bf001e 0xe4425830103f6 0x18c441802f0cc6)))))))) (q (q (q (q (q (q (q (w 0x25446688f10036 0x11ec0d78110811b 0x1af408c86c109de 0x1f1431f899b0d32) (w 0x24142dd806905ce 0x64404d85bf011a 0x156400d888300c6 0xbc01c884b11e2)) (q (w 0x117412180e88037 0x1b0402a829c80c7 0x1342ad862f00c6 0x23c4007882101a2) (w 0x1f144cd801b115e 0xbc01c884b00d2 0xe4027884a80ab 0x44017811911fe))) (q (q (w 0x212c4788821057e 0xbc48280550072 0x18fc169897c8023 0x15408c8011009a) (w 0x1a43e288f10ab2 0xbc01c884b120a 0x4404388cc8023 0x4601780391096)) (q (w 0x136017801b1015 0xe400888830086 0x13406488208023 0x460088039119a) (w 0x6c457845b005d 0x19c44940118022 0x1a041808a490432 0x2200dc02f0022)))) (q (q (q (w 0x17742e5886d0922 0x2c466846506fa 0x44340801b1106 0x236a00dc02f1042) (w 0x21b422980438442 0x137c00588cd084e 0x3c00886631106 0x13600d802f1042)) (q (w 0x6c02684650de1 0x45a00dc02f1042 0x13600d80110602 0xe402680791105) (w 0x21c0c7401b8036 0x4401780391096 0x374190404d8036 0x134441800b119a))) (q (q (w 0x1ffc410800f11fe 0x241403480111136 0xbc01c884b0036 0x6fa026c6fb0b7e) (w 0xba43838bef12da 0x212c0088087119a 0x46017801b0072 0x208400787e511fd)) (q (w 0x4444186c300f2 0x1a43e68921009a 0x212c017801b120a 0x123408540118072) (w 0x6a443385268037 0xc7c2b1820b11c6 0x1cfc4a688af08f2 0x21ac00e80370f22))))) (q (q (q (q (w 0xbe00788210022 0x164c017848b1199 0x11ec24381570b1e 0x4a400d80310d8e) (w 0x4ec03b80ed0672 0x1f0c3d0804511e2 0xdfc2ba89c30e36 0x24bc44d87ff12a2)) (q (w 0x248412d88ff0f8a 0xad417280690f9a 0xba00dc01110d6 0x1b1c08986350b1e) (w 0x12340828107119a 0x1f0c3d0847b0916 0x1a43e6895106fe 0xb9444d87ff056a))) (q (q (w 0x88a017c01110d6 0x63431780e70a9e 0xbc01186970306 0x215419b833d046e) (w 0x23c400e801b049e 0x1f0c3d082b5008a 0x270c3e689511242 0xb9403487c5125e)) (q (w 0x6e47f801110d6 0x19d4179817f01b1 0xb940118697031a 0x1f344a8801110d6) (w 0x208403487c5125e 0x6c44188ff001e 0x3a406d81dc8047 0x11740b688cd0222)))) (q (q (q (w 0x8c23d84870916 0x3c410801b1106 0x11447881e511fe 0x6ac008886b056a) (w 0x1f343e28951125e 0x226c3ff806905ca 0x6e008886b056a 0x9ec57a80411769)) (q (w 0x4ec11987e30636 0x4d45fa86f30622 0x1ffc1bf87111242 0x19a43e689511136) (w 0x21ac15a801d0abe 0x6c48286810022 0x208406d81f08047 0x112c23288af11b6))) (q (q (w 0x1bc422b88cd08c2 0x6c48282c50112 0x19a43e68711110a 0x21ac15a801d0abe) (w 0x9ec178402f8022 0xc4409d82330fc6 0x220c5fa86f30046 0x248400d8905005e)) (q (w 0x226c3ff837f0e22 0x157c33487cd12a2 0x4443582b5003a 0xcd40c0812a8047) (w 0x2b44668821048a 0x280c13d85a3016a 0x13c0ca8bbd052e 0x2414331802311e2)))))) (q (q (q (q (q (w 0x266c3e689510036 0x742af86690f8a 0x8e008886b056a 0x11a45da84650475) (w 0x1fcc28485a30b4a 0x1ffc0ca82930c6a 0x2b42af82b51136 0x224a017c01110d6)) (q (w 0x5c01788f10142 0x208417882ff08f2 0xcd418a80271406 0xb4c16b82e11106) (w 0x1f144a8899b0046 0x742af86690f9a 0x2414008886b056a 0x1afc46640178036))) (q (q (w 0x23c445784570ba2 0x18642ac856307b2 0x1c15a801d0cd2 0xfea011c01110d6) (w 0x233403384f310ca 0x21ac2e881db08ae 0x241400b88ff0022 0x60c23a40278036)) (q (w 0x116c2798297115e 0x124c4668bb5016a 0xb4c0138427093e 0xad40ed85d10d4a) (w 0x4443580070d02 0x23fc01187cd12a2 0x9e00d8905002e 0x9ec14b80611585)))) (q (q (q (w 0x21ac15a819505a6 0x8c3e689510022 0x17a017c01b120a 0x220c19288cd00c2) (w 0x23c40ca802f01a6 0x8c3e68951004e 0x23fc00780071042 0xad400d8905002e)) (q (w 0x1392003c01110d6 0x3e4356815b1266 0x1ffc0fe805f05ae 0x22c47f85550d1a) (w 0x106c008886b032a 0x2acc07c804a802f 0x1c4438e897f00ca 0xa143cf87050d72))) (q (q (w 0x21fc05480b3015a 0xb8408989450b66 0x226c3ff801704ae 0x22c47f85550d1a) (w 0x5e008886b032a 0xe4c2748703115d 0x2acc28481c70bda 0x40410281c503be)) (q (w 0x155412b85b30fc6 0x23c40ca808b11fe 0x1ab200dc01110d6 0x6c0fe805f026a) (w 0x1c5c49183e30ece 0x21ac00b875b1232 0x1a3404588ff0022 0x2c644bf401791e2))))) (q (q (q (q (w 0x21ac00b801b855a 0x6c43540178022 0x51c4e8401b8022 0x2c6435682d704ba) (w 0x233405a801b07ae 0x21ac4788195002e 0x240c04588ff0022 0x2ce409b40178d1a)) (q (w 0x240c32a86ad0037 0xcba011c8cd0d1a 0x293c4414027828e 0x2ed42498471004e) (w 0x321435382990432 0x21ac46680b50046 0xbe00b86810022 0x1a04353821900cd))) (q (q (w 0x134c25d8abc8063 0x19c46988af07ea 0x1dac3c9814708f6 0x21ac04588ff09ca) (w 0x1fdc41040398022 0x51c01c860d036e 0xbc0188b190d5a 0x21ac34680170d02)) (q (w 0x9b200bc9030022 0xb02017c2e50eae 0x304156802f0eca 0x1954017c89b0ffe) (w 0xb94481808b11fe 0x444358017120a 0xc62e0897e802f 0x1954008802f10d5)))) (q (q (q (w 0xb4c481808b11fe 0x1cca017c007002e 0x56a020c8af058a 0x27443ab899b016a) (w 0x1ab427281470eca 0x15540ca866f01f2 0x21ac15686550ffe 0x22c47f825d0022)) (q (w 0x1ab404f80228097 0x195433788a71672 0xb4c02588f1120a 0x102011c903002e) (w 0x6ec013803908c6 0x8c4108819015a 0x23c4008886b120a 0x240c00b82d30096))) (q (q (w 0x5c017890501ee 0x16b40024007800e 0x21ac481800f11fe 0x193200bc5bf0022) (w 0x1f344a88125014a 0x21ac01682b500d2 0x28041ba40238022 0x16fc47f82ed0f1a)) (q (w 0x16b42718302804f 0x208401180270c22 0x240c2df868d002e 0x4a00bc01110d6) (w 0x19a43e68711110a 0x241401488ff0abe 0x30448182b5002e 0x44435801d1106))))))) (q (q (q (q (q (q (w 0x4fa009c0070b7e 0x208c0f382330ff6 0x2fd419e82670156 0xab449089510e22) (w 0x5e12982d5031a 0xb3448186550035 0x226c3ff80170f9a 0xa447f82ad003a)) (q (w 0x240a00dc01110d6 0x1f3411782cd0d5a 0x7400d80350fce 0x1a3412980e3055a) (w 0x21ac2df802911fe 0x6e2df82fb0022 0x158435881451205 0x6c011c54d0abe))) (q (q (w 0x6e2df802911fe 0x15cc00b879f0201 0x3e409686ad115e 0x13c48186550cde) (w 0x1ffc00d88f10aaa 0x21ac00982ad1136 0xa447f868d0022 0x183200bc0070b7e)) (q (w 0x240c32a866f05f6 0x4443582ad009e 0x12b401488ff0026 0x1c2df8017119a) (w 0x32c07882788037 0x79400d88f1104a 0x1c2df8017119a 0x99c09387fc802f)))) (q (q (q (w 0x18cc33c870f0556 0x1a541fb83f10be2 0x1ef43ee86170c2a 0x22bc2678093006a) (w 0x2ce43378023114e 0x16dc48188f10caa 0xccc30885ad082a 0x94c16a80e3055a)) (q (w 0x6e008886b120a 0x168c2b18271115d 0xa1447886950032 0x99c09883310c66) (w 0x2544388892f119a 0x1f343e281091242 0x23fc045890300d2 0x94c00b89050036))) (q (q (w 0x16fc44d87ff05aa 0x21ac00982ad000e 0x3446d40178022 0x2044668445022a) (w 0x9d4045890300a6 0x22c03d400d91fe 0x12fc001401991fe 0x45439b847900e2)) (q (w 0x6446680cb057a 0x16fc47f800d115e 0x16e437680b88007 0x142400f8285050e) (w 0x2f845e58297051e 0x23c40ca87630ab2 0x25444cd892f0006 0x2afc03487cd0f8a))))) (q (q (q (q (w 0x22c0148903120a 0x16fc44d87ff11fe 0x4443582ad0666 0xc44023400381c6) (w 0x11e401280f4801b 0x1ac18b8bb505d6 0x2ec047815d00da 0x45416382e3143a)) (q (w 0x225c34682cb1406 0x21ac15683330b7e 0x1c00b80030022 0x4cc23c40198026) (w 0x2fd418882bd022a 0xb343e689210b7e 0x21ac00e82ad0006 0xc640d1401b8022))) (q (q (w 0x444358abf0d02 0x2dc466401f8666 0x1ffc0cb8033120a 0x794008886b1136) (w 0x86a011c1bd0c22 0x9616582990302 0x233406580230035 0x24bc0128905016e)) (q (w 0xb343e687c512a2 0x7444d87ff1206 0x4443582ad0666 0xe2df801f0006) (w 0x16fc0f281150989 0x23c40018655114e 0x4c00380170032 0x1a0425681b68007)))) (q (q (q (w 0xe6c12f40178596 0x118c27982cf115e 0x2c4668225092e 0x227440f84328033) (w 0x1d943ab892f0faa 0x6e12e82ad17b6 0x4e44a88131018d 0xab434d87950fba)) (q (w 0x7c00788ff04ba 0x2c4668017120a 0x8e00c801110d6 0x248419e8139018d) (w 0x4c404c86970fba 0xab444d87ff0faa 0x44435801f04ba 0x241401185b50032))) (q (q (w 0x23fc00588cd002e 0xc4404b4023801e 0x8c48c876717ea 0x7c00588cd0032) (w 0x44435800f11fe 0x240c32a83408047 0x1f145fa80910622 0x5c48c87570ece)) (q (w 0x23fc00f800b119a 0x96008886b001e 0xc2c17b820d0609 0x265c208811b06e6) (w 0x1f84215843113e6 0xab419981e50262 0x3c00588cd0032 0x9a2013c01110d6)))))) (q (q (q (q (q (w 0x7b42348373038e 0x123c3d984290306 0x16d45c680490ac2 0x22744848695115e) (w 0x1c5c3ec86410cea 0xab43ad8919004a 0x241400d801904ba 0x7c00588cd002e)) (q (w 0x44435800f11fe 0x16fc01187ff1136 0x5c15e8026802f 0x1a041a340178b7e) (w 0x21ac1568131011e 0xcea00cc2cb0022 0xb3448183eb001a 0x24643ab87670f8a))) (q (q (w 0x23c444b830f0032 0xccc2df801d002e 0x2334008886b055a 0x3c47f825d0016) (w 0x240c1f58606801b 0x225c0278085095a 0xab419985bf0ffe 0x3c47f800b119a)) (q (w 0xc410800d05aa 0x444358013000e 0x294188851c802f 0x1774004807518d6) (w 0x1a040b588e105f6 0x21ac410800b119a 0xf3424740198022 0x1d3c3ec82170d36)))) (q (q (q (w 0x1d6c48c86790cee 0x7e2db8a4d0146 0x92c09e823101c9 0x1ae441a80ed0292) (w 0x1a543ee892112a2 0x16dc00d801f0c66 0x5c4788019120a 0x974006818d05aa)) (q (w 0x2084007800b11fe 0x16fc00982ad0006 0x21ac44d87ff000e 0x541eb40038022) (w 0x1af4008886b000f 0x168c37188f0801b 0x109c1be8221081a 0x117c22988cd11b6))) (q (q (w 0x25fc481815f0abe 0x22bc0c686bd0d02 0x248c00788ff0382 0xacc05681130eb6) (w 0x15ca009c01110d6 0x195453386730202 0x22bc491801302de 0x23fc08981c10eb6)) (q (w 0x21ac159800f015a 0xc2009c6bd0022 0x1844482816f017a 0x6632a817a802f) (w 0x1114457805911b5 0x109c307401b88b6 0x240c00d88cd003f 0x2df40af40198032))))) (q (q (q (q (w 0x1af430880170032 0x3444180131042 0x1b041778904802f 0x3444186bd01a6) (w 0x22c48180131042 0xc8a00cc01711fe 0x266c1408037023a 0x1d7c3e2834b01d2)) (q (w 0x7c4828069062a 0x5b4045890303ca 0x7c00d88cc803f 0x23fc04589030032) (w 0x1af40098821002e 0x5ba009c00d1106 0x16fc35e81630062 0x5e00688830026))) (q (q (w 0x16fc18387e7045d 0x3444186bd002e 0x25fc0b740178026 0x2f40bd89048033) (w 0x220c00b808b0caa 0x1b04066400d801a 0x5c006890302be 0x2082006c0130b7e)) (q (w 0x3c441890500fa 0x240c0af80150d82 0x4e35e801110d6 0x1af4009866307ad) (w 0x1af44bf4013801a 0x3c100816e802f 0x220c062882108a6 0x4c00b8903002a)))) (q (q (q (w 0x21ac00186bd001a 0x3c00c40038022 0xc425803d1042 0x22c0eb400d8d7a) (w 0x3444184b5002a 0x36008886b120a 0x3411c80071105 0xc425801110d6)) (q (w 0x19540a040078d7a 0xd6c2518ba2801b 0x1e6c46d8507170a 0x1a543e987d90706) (w 0x19bc008886b005a 0x13ac32a86710a7e 0x11445d188da8027 0x141c34d835b08f6))) (q (q (w 0x1d6c48c89230fb2 0xb400986330522 0x19c429f801110d6 0xaa009c4eb0caa) (w 0xaa429181f503ee 0x30dc2df8411135e 0x3ec04580a5015a 0x5e40c188b909d6)) (q (w 0x21ac544802d1532 0x2f3447880070022 0xc42586710a7e 0x3444188190caa) (w 0x23c400980e3120a 0x2f3445783851532 0x20645c488b90ce2 0x38c00688831512))))))))) (q (q (q (q (q (q (w 0x19540088905000e 0x3d2006c0031096 0xa52009c051019e 0x11e200ac5410b5e) (w 0x110c46680eb0026 0xbd408f8b89115e 0x212c32a81f3187a 0x1c00a819b0006)) (q (w 0x2184008886b005a 0x8447885e70116 0x3ba009c0031096 0x29461e8015823e) (w 0x195400688210026 0x3648280031096 0x7cc009c44f115d 0x3448180031096))) (q (q (w 0x6622288cc802f 0x3448181f301be 0x6e001884b002e 0x1142df816101e5) (w 0x5c02e801b11e2 0x212c01e88830562 0x21ac48280070006 0x5e00689030022)) (q (w 0x220c2df819b0009 0x1ffc05780450eb2 0x21ac15b802d1136 0x75442540058022) (w 0x56408d401b8006 0x125c5d389090c86 0x6c441800b119a 0xe3c00288f10b06)))) (q (q (q (w 0x5c410800f10c2 0x1c482800d1206 0x1cf200dc0031096 0x7e0c181b104b2) (w 0x7c44680ff00dd 0x226c3ff800b119a 0x23c4008886b056e 0x16fc410838f000a)) (q (w 0x1a5429b8296803f 0x18cc4a8892f06da 0x17d43e687c5119a 0x16c2a4849508be) (w 0x16fc056801f1106 0x1447885830036 0xb4003884b071e 0x4443582b7120a))) (q (q (w 0x3c430800d1206 0x21b400180171042 0x160068903002e 0x136c1a3867d1769) (w 0x484131872e801b 0x34039832d0246 0x66c16584270306 0x36478801110d6)) (q (w 0x35406181150a45 0x44435819b001a 0x6ec002400d91e2 0xe1c2758176802f) (w 0x236c1a8866112e6 0x119c229886d119a 0x1c243bd873b08be 0x226c3ff80a70002))))) (q (q (q (q (w 0x6740c580e3003a 0x1e0c3e187a10aa2 0x3c43080171206 0x23c4008886b0006) (w 0x342df4001800e 0x220c00582d7119a 0x21ac00082d301fa 0xc002884b0022)) (q (w 0x59403585ea8003 0x16fc34082c7068e 0x2c16b88d5119a 0x212c16980fd1106) (w 0x1f144cd8551000a 0xc00788610f06 0x36003801110d6 0x23342d184270651))) (q (q (w 0x345288bbd0342 0x15443c187c51336 0x444358005000e 0x30f2006c00f10c2) (w 0x7403f80150cbe 0xfc441801110d6 0x64001884b000a 0xc42581f30336)) (q (w 0x1d24052801110d6 0x34410803f1106 0x212c008886b0336 0x5c48180050006) (w 0x208422281f2802b 0x220c00b89030016 0x14001884b007e 0xbd408780828033)))) (q (q (q (w 0x2ed420780031096 0x109c1a4832905a2 0x6e002868104f6 0x5c48180010019) (w 0x6c466400191e2 0x441080150032 0x64c097400191e2 0x100c400811109ae)) (q (w 0x21845a5805d084e 0x15442a188af119a 0x19a422784450a7e 0x740f981bb1206) (w 0x1400380031096 0x75a006c01110d6 0x3c4308783002e 0x1d5c3e2800d1042))) (q (q (w 0x1c008886b0002 0x260c4bf400191e2 0x208415b82af03ae 0x4002801110d6) (w 0x220c1588902800f 0x4003803d0376 0xc425801110d6 0x11144814001800a)) (q (w 0x212c0f980010042 0x37c00940078006 0x240c0f98007119a 0xc42580010042) (w 0x141f5810c800f 0x3645780071042 0x345dd886d1205 0xc00380011096)))))) (q (q (q (w 0x212c01f8004801b 0x109c021400f8006 0x220c00588cd08a6 0x212c5dd8903001e) (w 0x1c4108001000a 0x2bf2007c00d0006 0xe2c1ce800907aa 0x8841b684911212)) (q (w 0x2c466842711ca 0x342c1800f1306 0x400280031096 0xea004c0071042) (w 0x13c432f87511486 0x36464856b03b2 0x233400580b11105 0x1c4108009001a))) (q (q (w 0x212c00280010d02 0x301c13740018006 0x1e2318000800b 0x1c410844900ad) (w 0x1e00080031096 0x15c2258c0703ad 0x212c00388af000a 0x196c000c0010006)) (q (w 0xa9c19580008007 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  intro h44 h58 h63 h75 h89 h91 h92 h93 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2039369 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3938 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1020 u92 92),Z2052,Z2841⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4077,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1228,Z2339,(R u121 (R u93 Z3138 93) 121)⟩,⟨⟨(R Z647 u69 69),Z4165,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1539,Z2553,Z3315⟩,⟨(R Z859 u89 89),Z1765,Z2688,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3959 u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1115,(R u44 Z2132 44),Z2909⟩,⟨⟨(R u65 Z418 65),Z4105,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1339 u89 89) u122 122),Z2368,Z3200⟩,⟨Z703,(R u91 Z1586 91),(R Z2593 u122 122),Z3373⟩,⟨Z891,Z1867,Z2748,Z3784⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,(R u71 Z1169 71),(R u44 Z2224 44),(R u121 Z2940 121)⟩,⟨⟨Z472,Z4133,Z472,Z472⟩,(R u93 Z1476 93),Z2414,Z3276⟩,⟨Z770,Z1641,Z2648,Z3509⟩,⟨Z911,(R u37 Z1907 37),Z2776,Z3854⟩⟩,⟨⟨⟨Z190,Z4028,Z190,Z190⟩,Z1205,(R u44 Z2240 44),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z491,Z4149,Z491,Z491⟩,Z1517,(R Z2483 u108 108),Z3298⟩,⟨Z797,Z1728,Z2666,Z3610⟩,⟨(R u91 Z961 91),Z1957,Z2798,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1051 93),Z2057,Z2855⟩,⟨⟨(R u7 Z341 7),Z4086,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1288,Z2346,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z675,Z1543,(R Z2563 u58 58),Z3319⟩,⟨Z869,Z1813,Z2692,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3972,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1127,(R (R Z2164 u108 108) u122 122),(R u57 Z2920 57)⟩,⟨⟨Z446,Z4110,Z446,Z446⟩,(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92),Z2372,(R Z3209 u122 122)⟩,⟨(R u7 Z719 7),(R u93 (R u91 Z1591 91) 93),Z2618,Z3385⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),Z2758,Z3816⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,(R u71 Z1175 71),(R u44 Z2228 44),(R u57 Z3001 57)⟩,⟨⟨Z478,Z4137,Z478,Z478⟩,(R u93 (R Z1494 u89 89) 93),Z2427,Z3280⟩,⟨Z775,Z1656,Z2652,Z3525⟩,⟨Z921,(R u37 Z1912 37),Z2783,Z3861⟩⟩,⟨⟨⟨Z285,Z4032,Z285,Z285⟩,Z1213,Z2276,(R Z3074 u58 58)⟩,⟨⟨Z583,Z4153,Z583,Z583⟩,(R u93 Z1527 93),Z2488,Z3302⟩,⟨Z801,Z1750,Z2676,Z3617⟩,⟨Z993,(R u101 (R u71 Z1988 71) 101),Z2802,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),(R u121 Z2100 121),Z2859⟩,⟨⟨(R u71 Z365 71),Z4091,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1311 u58 58),Z2356,Z3172⟩,⟨Z680,Z1553,Z2570,Z3327⟩,⟨Z877,(R u44 Z1829 44),(R u37 Z2703 37),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3978,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1143 7),(R (R Z2169 u108 108) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z456,Z4114,Z456,Z456⟩,Z1407,Z2376,Z3258⟩,⟨(R u71 Z745 71),(R u91 Z1598 91),Z2630,Z3456⟩,⟨Z903,(R u101 Z1892 101),Z2765,Z3823⟩⟩,⟨⟨⟨Z181,Z4009,Z181,Z181⟩,Z1191,(R u44 Z2232 44),(R u121 Z3027 121)⟩,⟨⟨Z482,Z4141,Z482,Z482⟩,(R u93 (R Z1499 u89 89) 93),Z2450,Z3284⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),Z2658,Z3534⟩,⟨(R u91 Z945 91),(R u101 Z1932 101),Z2790,Z3868⟩⟩,⟨⟨⟨Z290,Z4069,Z290,Z290⟩,Z1220,(R u101 Z2311 101),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R (R (R Z596 u75 75) u92 92) u108 108),(R Z4157 u63 63),(R (R (R Z596 u75 75) u92 92) u108 108),(R (R (R Z596 u75 75) u92 92) u108 108)⟩,(R u93 Z1531 93),(R u121 Z2516 121),Z3306⟩,⟨Z808,Z1754,Z2680,Z3632⟩,⟨Z999,Z2023,Z2813,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1103,Z2112,Z2892⟩,⟨⟨(R u71 Z370 71),Z4100,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1335 u89 89) u92 92),Z2362,(R Z3183 u58 58)⟩,⟨Z691,(R u93 Z1582 93),(R Z2588 u122 122),Z3337⟩,⟨Z881,Z1854,(R u101 Z2734 101),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3987,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1158 71),(R (R Z2219 u75 75) u108 108),(R u121 Z2935 121)⟩,⟨⟨Z462,Z4129,Z462,Z462⟩,Z1411,Z2381,Z3262⟩,⟨Z758,Z1629,Z2644,Z3488⟩,⟨Z907,(R u101 Z1901 101),Z2770,Z3829⟩⟩,⟨⟨⟨Z185,Z4015,Z185,Z185⟩,Z1197,(R u44 Z2236 44),(R u121 Z3037 121)⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,Z1513,Z2465,Z3294⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),Z2662,Z3566⟩,⟨(R u91 Z952 91),(R u101 Z1937 101),Z2794,Z3876⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4073,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1224,Z2325,(R u57 Z3111 57)⟩,⟨⟨(R u93 Z628 93),(R Z4161 u63 63),(R u93 Z628 93),(R u93 Z628 93)⟩,(R u93 Z1535 93),(R u121 Z2529 121),Z3310⟩,⟨(R u65 Z843 65),Z1758,Z2684,Z3645⟩,⟨Z1008,Z2033,Z2834,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3940,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1021 u92 92),Z2054,Z2843⟩,⟨⟨Z334,(R Z4078 u63 63),Z334,Z334⟩,Z1233,Z2341,(R u121 Z3142 121)⟩,⟨⟨Z652,(R Z4166 u63 63),Z652,Z652⟩,Z1540,Z2554,Z3316⟩,⟨Z864,Z1773,Z2689,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3961,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1123,(R Z2142 u58 58),Z2910⟩,⟨⟨(R (R Z436 u75 75) u89 89),Z4106,(R (R Z436 u75 75) u89 89),(R (R Z436 u75 75) u89 89)⟩,(R (R u91 (R (R Z1388 u75 75) u89 89) 91) u92 92),Z2369,(R Z3205 u122 122)⟩,⟨Z704,Z1588,Z2594,Z3375⟩,⟨Z892,(R Z1868 u108 108),Z2753,Z3789⟩⟩,⟨⟨⟨Z155,Z3994,Z155,Z155⟩,(R u71 Z1171 71),(R u44 Z2225 44),(R u121 Z2942 121)⟩,⟨⟨Z473,Z4134,Z473,Z473⟩,(R u93 Z1487 93),Z2415,Z3277⟩,⟨Z771,(R Z1653 u92 92),Z2649,Z3510⟩,⟨Z913,(R u37 Z1909 37),Z2777,Z3858⟩⟩,⟨⟨⟨Z247,Z4029,Z247,Z247⟩,Z1209,(R u44 Z2241 44),Z3052⟩,⟨⟨Z546,Z4150,Z546,Z546⟩,Z1518,(R Z2484 u108 108),Z3299⟩,⟨Z798,Z1732,Z2667,Z3613⟩,⟨Z966,(R u37 (R u7 Z1962 7) 37),Z2799,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1054 93),Z2064,Z2856⟩,⟨⟨(R u7 Z342 7),Z4088,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1300,Z2348,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z676,Z1544,(R Z2565 u58 58),Z3321⟩,⟨Z873,Z1814,Z2693,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3973,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,(R (R Z2166 u108 108) u122 122),(R u57 Z2921 57)⟩,⟨⟨Z450,Z4111,Z450,Z450⟩,(R u91 (R (R Z1393 u75 75) u89 89) 91),Z2373,(R Z3210 u122 122)⟩,⟨(R u71 Z733 71),(R u93 (R u91 Z1592 91) 93),Z2623,Z3386⟩,⟨Z899,(R u101 Z1889 101),Z2760,Z3818⟩⟩,⟨⟨⟨Z163,(R Z3998 u63 63),Z163,Z163⟩,Z1177,(R u44 Z2229 44),(R u57 Z3002 57)⟩,⟨⟨Z479,Z4138,Z479,Z479⟩,(R u93 (R Z1495 u89 89) 93),Z2432,Z3281⟩,⟨Z777,(R Z1657 u92 92),Z2653,Z3528⟩,⟨Z924,(R u37 Z1913 37),Z2784,Z3862⟩⟩,⟨⟨⟨Z287,(R Z4033 u63 63),Z287,Z287⟩,Z1215,(R u101 Z2304 101),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4154,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,(R u93 Z1528 93),(R u57 Z2490 57),Z3303⟩,⟨Z802,Z1751,Z2677,Z3618⟩,⟨Z994,(R u101 (R u71 Z1997 71) 101),Z2805,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3952,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,(R u121 Z2102 121),Z2861⟩,⟨⟨(R u71 Z366 71),Z4092,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1312 u58 58),Z2358,(R Z3179 u58 58)⟩,⟨Z682,(R (R (R Z1579 u27 27) u29 29) u63 63),Z2580,Z3328⟩,⟨Z878,Z1831,(R u37 Z2706 37),Z3762⟩⟩,⟨⟨⟨Z87,(R Z3979 u63 63),Z87,Z87⟩,(R u7 Z1146 7),Z2170,(R u57 Z2925 57)⟩,⟨⟨Z457,Z4118,Z457,Z457⟩,Z1408,Z2377,Z3259⟩,⟨(R u71 Z746 71),Z1606,Z2641,Z3458⟩,⟨Z904,(R u101 Z1895 101),Z2766,Z3825⟩⟩,⟨⟨⟨Z182,Z4010,Z182,Z182⟩,Z1193,(R u44 Z2233 44),(R u121 Z3028 121)⟩,⟨⟨Z483,Z4142,Z483,Z483⟩,Z1500,Z2459,Z3291⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z2659,Z3547⟩,⟨Z947,(R u101 Z1933 101),Z2791,Z3873⟩⟩,⟨⟨⟨Z293,Z4070,Z293,Z293⟩,Z1221,(R u101 Z2313 101),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R (R (R Z597 u75 75) u92 92) u108 108),Z4158,(R (R (R Z597 u75 75) u92 92) u108 108),(R (R (R Z597 u75 75) u92 92) u108 108)⟩,(R u93 Z1532 93),(R u121 Z2519 121),Z3307⟩,⟨Z811,Z1755,Z2681,Z3635⟩,⟨Z1002,Z2025,(R Z2830 u63 63),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1105,Z2117,Z2903⟩,⟨⟨Z386,(R Z4101 u63 63),Z386,Z386⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2365,(R Z3184 u58 58)⟩,⟨Z699,(R u93 Z1583 93),(R Z2589 u122 122),Z3339⟩,⟨Z882,Z1860,(R u101 Z2736 101),Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),(R (R Z2220 u75 75) u108 108),(R u121 Z2936 121)⟩,⟨⟨Z467,(R Z4130 u63 63),Z467,Z467⟩,Z1412,Z2382,Z3263⟩,⟨Z761,Z1631,Z2645,Z3500⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),Z2771,Z3830⟩⟩,⟨⟨⟨Z186,(R Z4016 u63 63),Z186,Z186⟩,Z1199,(R u44 Z2237 44),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z487,(R Z4146 u63 63),Z487,Z487⟩,Z1514,Z2471,Z3295⟩,⟨Z794,Z1712,Z2663,Z3568⟩,⟨(R u91 Z954 91),(R u101 Z1938 101),Z2795,Z3877⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4074,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1225,Z2329,(R u121 Z3132 121)⟩,⟨⟨(R u93 Z631 93),Z4162,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u93 Z1536 93),(R u121 Z2532 121),Z3311⟩,⟨(R u65 Z847 65),Z1760,Z2685,Z3651⟩,⟨(R Z1017 u92 92),Z2048,Z2836,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1022 u92 92),Z2055,Z2850⟩,⟨⟨(R u7 Z339 7),Z4079,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1244 57),Z2343,(R u121 Z3143 121)⟩,⟨⟨Z665,(R Z4167 u63 63),Z665,Z665⟩,Z1541,Z2560,Z3317⟩,⟨Z866,Z1787,Z2690,Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3965,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1124,Z2148,Z2911⟩,⟨⟨Z440,Z4107,Z440,Z440⟩,(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2370,(R Z3206 u122 122)⟩,⟨Z705,Z1589,Z2615,Z3382⟩,⟨Z894,(R Z1869 u108 108),Z2754,Z3810⟩⟩,⟨⟨⟨Z158,Z3995,Z158,Z158⟩,(R u71 Z1172 71),(R u44 Z2226 44),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z476,Z4135,Z476,Z476⟩,(R u93 Z1489 93),Z2418,Z3278⟩,⟨Z772,(R Z1654 u92 92),Z2650,Z3512⟩,⟨Z914,(R u37 Z1910 37),Z2780,Z3859⟩⟩,⟨⟨⟨Z261,Z4030,Z261,Z261⟩,Z1210,(R u44 Z2242 44),(R u44 Z3058 44)⟩,⟨⟨Z557,Z4151,Z557,Z557⟩,Z1519,(R Z2486 u108 108),Z3300⟩,⟨Z799,Z1734,Z2674,Z3615⟩,⟨Z970,(R u37 (R u7 Z1971 7) 37),Z2800,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1056,(R u121 Z2093 121),Z2857⟩,⟨⟨(R u7 Z343 7),Z4089,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1305,Z2349,Z3158⟩,⟨Z678,Z1545,(R Z2566 u58 58),Z3322⟩,⟨Z875,Z1817,Z2696,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1135 7),(R (R Z2167 u108 108) u122 122),(R u57 Z2922 57)⟩,⟨⟨Z452,Z4112,Z452,Z452⟩,Z1405,Z2374,Z3246⟩,⟨(R u71 Z739 71),(R u93 Z1594 93),Z2624,Z3390⟩,⟨Z901,(R u101 Z1890 101),Z2762,Z3820⟩⟩,⟨⟨⟨Z179,Z4002,Z179,Z179⟩,Z1182,(R u44 Z2230 44),(R u57 Z3013 57)⟩,⟨⟨Z480,(R Z4139 u63 63),Z480,Z480⟩,(R u93 (R Z1496 u89 89) 93),Z2434,Z3282⟩,⟨Z778,(R Z1658 u92 92),Z2654,Z3530⟩,⟨(R Z938 u27 27),(R u37 Z1914 37),Z2786,Z3864⟩⟩,⟨⟨⟨Z288,Z4066,Z288,Z288⟩,Z1217,(R u101 Z2307 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z4155,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,(R u93 Z1529 93),(R u57 Z2493 57),Z3304⟩,⟨Z803,Z1752,Z2678,Z3619⟩,⟨Z995,(R u101 (R u71 Z1999 71) 101),Z2806,Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1098,(R u121 Z2106 121),Z2881⟩,⟨⟨(R u71 Z367 71),Z4094,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1313 u58 58),Z2359,(R Z3180 u58 58)⟩,⟨Z685,(R u93 (R u91 Z1580 91) 93),Z2583,Z3333⟩,⟨Z879,(R u44 Z1833 44),(R u37 Z2716 37),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3981,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),(R Z2217 u108 108),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,Z1409,Z2378,Z3260⟩,⟨(R u71 Z751 71),Z1627,Z2642,Z3469⟩,⟨Z905,(R u101 Z1898 101),Z2767,Z3827⟩⟩,⟨⟨⟨Z183,Z4011,Z183,Z183⟩,Z1194,(R u44 Z2234 44),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z484,Z4143,Z484,Z484⟩,Z1511,Z2463,Z3292⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),Z2660,Z3563⟩,⟨(R u91 Z948 91),(R u101 Z1934 101),Z2792,Z3874⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4071,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1222,(R u101 Z2317 101),Z3105⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4159,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R u93 Z1533 93),(R u121 Z2523 121),Z3308⟩,⟨(R u1 Z823 1),Z1756,Z2682,Z3641⟩,⟨Z1003,Z2028,(R Z2832 u63 63),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3957,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1107,(R u44 Z2128 44),Z2906⟩,⟨⟨Z387,(R Z4102 u63 63),Z387,Z387⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2366,Z3198⟩,⟨Z701,(R u91 Z1584 91),(R Z2591 u122 122),Z3351⟩,⟨Z884,(R Z1865 u108 108),(R u101 Z2740 101),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3991,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1163 71),(R (R Z2221 u75 75) u108 108),(R u121 Z2937 121)⟩,⟨⟨Z469,(R Z4131 u63 63),Z469,Z469⟩,Z1413,Z2409,Z3264⟩,⟨Z764,Z1632,Z2646,Z3501⟩,⟨Z909,Z1905,Z2772,Z3832⟩⟩,⟨⟨⟨Z187,Z4019,Z187,Z187⟩,Z1200,(R u44 Z2238 44),(R u121 Z3039 121)⟩,⟨⟨Z488,Z4147,Z488,Z488⟩,Z1515,Z2477,Z3296⟩,⟨Z795,Z1724,Z2664,Z3569⟩,⟨Z956,(R u101 Z1939 101),Z2796,Z3879⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4075,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1226,Z2332,(R u121 Z3136 121)⟩,⟨⟨(R u93 Z635 93),Z4163,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1537,Z2537,Z3312⟩,⟨(R u65 Z849 65),Z1761,Z2686,Z3663⟩,⟨(R Z1018 u92 92),Z2050,Z2837,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1049 u5 5) u29 29),Z2056,Z2853⟩,⟨⟨(R u7 Z340 7),Z4085,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1245 57),Z2345,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z668,Z1542,(R Z2562 u58 58),Z3318⟩,⟨Z868,Z1799,Z2691,Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1126,Z2152,(R u57 Z2919 57)⟩,⟨⟨Z443,Z4108,Z443,Z443⟩,(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92),Z2371,(R Z3207 u122 122)⟩,⟨(R u7 Z713 7),(R u93 (R u91 Z1590 91) 93),Z2616,Z3384⟩,⟨Z895,(R Z1870 u108 108),Z2755,Z3813⟩⟩,⟨⟨⟨Z160,Z3996,Z160,Z160⟩,(R u71 Z1174 71),(R u44 Z2227 44),Z2999⟩,⟨⟨Z477,Z4136,Z477,Z477⟩,(R u93 Z1493 93),Z2420,Z3279⟩,⟨Z774,(R Z1655 u92 92),Z2651,Z3515⟩,⟨Z917,(R u37 Z1911 37),Z2781,Z3860⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4031,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1212,(R u44 Z2243 44),(R u44 Z3069 44)⟩,⟨⟨(R u44 Z559 44),(R Z4152 u63 63),(R u44 Z559 44),(R u44 Z559 44)⟩,Z1520,(R Z2487 u108 108),Z3301⟩,⟨Z800,Z1749,Z2675,Z3616⟩,⟨Z992,(R u37 (R u7 Z1974 7) 37),Z2801,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1058 93),(R u121 Z2096 121),Z2858⟩,⟨⟨(R u71 Z362 71),Z4090,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1310 u58 58),Z2351,Z3166⟩,⟨Z679,Z1546,(R Z2567 u58 58),Z3324⟩,⟨Z876,Z1818,Z2700,Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3977,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1139 7),(R Z2168 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z454,(R Z4113 u63 63),Z454,Z454⟩,Z1406,Z2375,Z3247⟩,⟨(R u71 Z740 71),(R u91 Z1597 91),Z2627,Z3412⟩,⟨Z902,(R u101 Z1891 101),Z2764,Z3821⟩⟩,⟨⟨⟨Z180,Z4008,Z180,Z180⟩,Z1187,(R u44 Z2231 44),(R u121 Z3026 121)⟩,⟨⟨Z481,Z4140,Z481,Z481⟩,(R u93 (R Z1498 u89 89) 93),Z2435,Z3283⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),Z2656,Z3531⟩,⟨(R Z943 u27 27),(R u37 Z1915 37),Z2788,Z3866⟩⟩,⟨⟨⟨Z289,Z4067,Z289,Z289⟩,Z1219,(R u101 Z2310 101),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨(R (R (R Z595 u75 75) u92 92) u108 108),Z4156,(R (R (R Z595 u75 75) u92 92) u108 108),(R (R (R Z595 u75 75) u92 92) u108 108)⟩,(R u93 Z1530 93),(R u57 Z2497 57),Z3305⟩,⟨Z804,Z1753,Z2679,Z3620⟩,⟨Z996,(R u101 (R u71 Z2000 71) 101),Z2807,Z3924⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,Z1102,(R u121 Z2109 121),Z2885⟩,⟨⟨(R u71 Z368 71),Z4098,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1314 u58 58),Z2361,(R Z3181 u58 58)⟩,⟨Z687,(R u93 Z1581 93),Z2586,Z3335⟩,⟨Z880,Z1845,(R u101 Z2729 101),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1149 7),(R (R Z2218 u75 75) u108 108),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z460,Z4127,Z460,Z460⟩,Z1410,Z2380,Z3261⟩,⟨(R Z754 u75 75),Z1628,Z2643,Z3472⟩,⟨Z906,(R u101 Z1899 101),Z2768,Z3828⟩⟩,⟨⟨⟨Z184,Z4014,Z184,Z184⟩,Z1195,(R u44 Z2235 44),(R u121 Z3036 121)⟩,⟨⟨Z485,Z4144,Z485,Z485⟩,Z1512,Z2464,Z3293⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),Z2661,Z3564⟩,⟨Z950,(R u101 Z1936 101),Z2793,Z3875⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4072,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1223,(R u101 Z2320 101),(R u57 Z3110 57)⟩,⟨⟨Z606,Z4160,Z606,Z606⟩,(R u93 Z1534 93),(R u121 Z2525 121),Z3309⟩,⟨(R u65 Z840 65),Z1757,Z2683,Z3644⟩,⟨Z1006,Z2030,Z2833,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3958,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1109,(R u44 Z2130 44),Z2907⟩,⟨⟨(R u1 Z395 1),Z4103,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2367,Z3199⟩,⟨Z702,(R u91 Z1585 91),(R Z2592 u122 122),Z3353⟩,⟨Z887,(R Z1866 u108 108),(R u101 Z2745 101),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1167 71),(R Z2222 u75 75),(R u121 Z2939 121)⟩,⟨⟨Z470,Z4132,Z470,Z470⟩,Z1414,Z2411,Z3275⟩,⟨Z768,Z1634,Z2647,Z3506⟩,⟨Z910,(R u37 Z1906 37),Z2773,Z3833⟩⟩,⟨⟨⟨Z188,Z4022,Z188,Z188⟩,Z1202,(R u44 Z2239 44),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z490,Z4148,Z490,Z490⟩,Z1516,(R Z2482 u108 108),Z3297⟩,⟨Z796,Z1726,Z2665,Z3570⟩,⟨(R u91 Z958 91),(R u101 Z1940 101),Z2797,Z3881⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4076,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1227,Z2335,(R u121 Z3137 121)⟩,⟨⟨(R u93 Z637 93),(R Z4164 u63 63),(R u93 Z637 93),(R u93 Z637 93)⟩,Z1538,Z2541,Z3314⟩,⟨(R u65 Z856 65),Z1763,Z2687,Z3665⟩,⟨Z1019,Z2051,Z2839,(R Z3937 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
