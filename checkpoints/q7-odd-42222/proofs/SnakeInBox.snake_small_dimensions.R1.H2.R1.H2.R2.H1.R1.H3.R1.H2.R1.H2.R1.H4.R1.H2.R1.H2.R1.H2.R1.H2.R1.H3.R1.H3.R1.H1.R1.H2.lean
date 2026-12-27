import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2465525 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277149) (lf 286725) (lf 286725)) (lf 1400875) (lf 15906611405) (lf 59930162339885)) (node (node (lf 10805715085) (lf 3244417) (lf 10805715085) (lf 10805715085)) (lf 132503030833297) (lf 1777753) (lf 974931)) (node (lf 10404368998033204142098) (lf 35738356244511) (lf 123709890863261) (lf 141304359002305)) (node (lf 106113677910169) (lf 112713432342661) (lf 107598678058756990325784612) (lf 3506473))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (lf 90673421238059478307651620) (lf 12396716473473078755344) (lf 139104127393965)) (node (node (lf 15944596496403) (lf 1572928) (lf 15944596496403) (lf 15944596496403)) (lf 104465954029718) (lf 119311441666201) (lf 2089195)) (node (lf 85837127663781805736280076) (lf 12819325103) (lf 12913153249393756520478) (lf 3285391)) (node (lf 1335331) (lf 14362935495) (lf 131407143297191) (lf 3522875))) (node (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (lf 3154468903) (lf 46734814781461) (lf 132507192090855)) (node (node (lf 10671562903) (lf 138554572243056) (lf 10671562903) (lf 10671562903)) (lf 11584834533905444192282) (lf 1827035) (lf 1153060608667254972)) (node (lf 4228112407) (lf 96718788228421268288241696) (lf 106390194929471084095537184) (lf 3293455)) (node (lf 6778363941) (lf 128106595147913) (lf 7584161865) (lf 3227975))) (node (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (lf 3288719405) (lf 1761367) (lf 111225898279994892218925104)) (node (lf 84628054252200188107210760) (lf 12685107373) (lf 68725718556749) (lf 140203773386943)) (node (lf 35736342749209) (lf 9445602264933595545776) (lf 9445746397716005191840) (lf 3244315)) (node (lf 3288653861) (lf 1679437) (lf 1958123) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 1712209) (lf 139104396091627)) (node (node (lf 14026940553) (lf 138548666662936) (lf 14026940553) (lf 14026940553)) (lf 1080969475564880016) (lf 53332287348809) (lf 679987)) (node (lf 120407194820755) (lf 69823216705583) (lf 139103053717661) (lf 141304224686305)) (node (lf 106113677893785) (lf 125908377247941) (lf 130307497435301) (lf 3309867))) (node (node (node (lf 1677860873) (lf 3408231) (lf 1677860873) (lf 1677860873)) (lf 103915728511141) (lf 132505178579089) (lf 62129856929895)) (node (node (lf 46731190542357) (lf 1638472) (lf 46731190542357) (lf 46731190542357)) (lf 12752044182) (lf 123709622395033) (lf 1794235)) (node (lf 990879889489084556) (lf 9371810785588751483038) (lf 140202833862875) (lf 3449251)) (node (lf 2886000675) (lf 44535120453701) (lf 1071984270166769830) (lf 3326271))) (node (node (node (lf 24740957888517) (lf 3342703) (lf 24740957888517) (lf 24740957888517)) (lf 7449468967) (lf 64327672045589) (lf 132507192058031)) (node (lf 14429708439) (lf 35738222026797) (lf 53332555817045) (lf 14093889002893308969054)) (node (lf 10805829783) (lf 106115691421873) (lf 123710025212065) (lf 3490067)) (node (lf 11611185285) (lf 8560226109437932765320) (lf 132506789404873) (lf 3424585))) (node (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (lf 3288702993) (lf 65427317907479) (lf 141303419314385)) (node (lf 828750302635278472) (lf 12953559213) (lf 105180088500219139439820828) (lf 70927023841377)) (node (lf 53328528777241) (lf 1613893) (lf 6913040483) (lf 3440925)) (node (lf 7046832167) (lf 5436448781) (lf 68727060930667) (lf 3391829)))) (node (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318601250) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (lf 12685090981) (lf 53332287332377) (lf 7852564565)) (node (lf 18143888236557) (lf 12953575611) (lf 53332690034775) (lf 1157564759124213952)) (node (lf 123708011454621) (lf 1026932878649892996) (lf 129757741613220) (lf 3522861))) (node (node (node (lf 9740205143287027277828) (lf 3178857) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8707709976289488486540) (lf 132506252353681) (lf 62129856897071)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 1515673) (lf 1008925627905540248) (lf 14020102025498824769596)) (node (lf 990895282853224588) (lf 35738356260897) (lf 140202833862815) (lf 3326217)) (node (lf 11208532131) (lf 99135754527523827993837576) (lf 57731273498697) (lf 3440961))) (node (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 102762974708232082422267924) (lf 1144046262788374702)) (node (lf 13745439023113) (lf 68723570860077) (lf 51133398294557) (lf 14093884494345342271550)) (node (lf 12819095707) (lf 106115557171377) (lf 141302345490593) (lf 3227927)) (node (lf 1368103) (lf 745549) (lf 1925227) (lf 3162443))) (node (node (node (lf 2214731789) (lf 3539325) (lf 2214731789) (lf 2214731789)) (lf 4362477585) (lf 103367511405016791359471638) (lf 9445818464107209818288)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 123709890977949) (lf 70927023611969)) (node (lf 35736342700049) (lf 46734143692805) (lf 6913024035) (lf 3359011)) (node (lf 7046897701) (lf 7315496973) (lf 68726792478765) (lf 3539285)))) (node (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 62127843385361) (lf 139104396091565)) (node (node (lf 3422740499) (lf 138550008840236) (lf 3422740499) (lf 3422740499)) (lf 1507492) (lf 119311441764553) (lf 2089213)) (node (lf 18143888187405) (lf 12953575583) (lf 53332690001951) (lf 3195139)) (node (lf 123708011454609) (lf 179226167279687) (lf 108203214782563847118798886) (lf 3359035))) (node (node (node (lf 110511187435657) (lf 3457387) (lf 110511187435657) (lf 110511187435657)) (lf 3288719403) (lf 5704933395) (lf 69826438291503)) (node (node (lf 1252017190694215698) (lf 1867876) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11584834534455804051498) (lf 6376087579) (lf 17249050861)) (node (lf 6375612447) (lf 70922862583857) (lf 1144036915530088606) (lf 3162383)) (node (lf 1351717) (lf 119310502125765) (lf 7047274569) (lf 3547567))) (node (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 14765719765) (lf 62129722695761)) (node (lf 84626873552489231146975240) (lf 68723839311901) (lf 53332555767837) (lf 141304358756543)) (node (lf 14966841503) (lf 106115288670369) (lf 123709622460577) (lf 3408153)) (node (lf 11745419427) (lf 1794253) (lf 7449960491) (lf 3293515))) (node (node (node (lf 5435957257) (lf 3441023) (lf 5435957257) (lf 5435957257)) (lf 132503030849709) (lf 122060287959190) (lf 958563)) (node (lf 32437539397651) (lf 139100905906333) (lf 123709890928845) (lf 70926084087873)) (node (lf 87046200935750735069642768) (lf 55531042021381) (lf 59930162274341) (lf 3326247)) (node (lf 10920940892388130586632) (lf 15906513101) (lf 68727060930637) (lf 3490135))))) (node (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (lf 32438747504683) (lf 14832738445) (lf 68726792233005)) (node (node (lf 11879456909) (lf 102264782405656) (lf 11879456909) (lf 11879456909)) (lf 132504104607889) (lf 53332287348821) (lf 974899)) (node (lf 10404369013426501148690) (lf 69823350956091) (lf 139103322218653) (lf 141304358904033)) (node (lf 123705863954585) (lf 125908377215173) (lf 107598678076771388835266596) (lf 3522857))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (lf 90673421238059478307651596) (lf 123709085556937) (lf 9298240007368015970476)) (node (node (lf 46730922074131) (lf 138551351017536) (lf 46730922074131) (lf 46730922074131)) (lf 12752191654) (lf 123709622493385) (lf 2089179)) (node (lf 85837127663781805736230924) (lf 17114325179) (lf 12913288357932668993566) (lf 3293443)) (node (lf 2617548835) (lf 15436677319) (lf 130857454854342) (lf 3195197))) (node (node (node (lf 24740152582149) (lf 3244399) (lf 24740152582149) (lf 24740152582149)) (lf 4228243499) (lf 51133264076869) (lf 140203907735787)) (node (node (lf 14429659287) (lf 2064508) (lf 14429659287) (lf 14429659287)) (lf 12819341499) (lf 14967070875) (lf 2089087)) (node (lf 6375596055) (lf 96718788228421268288176160) (lf 106390194929471084095471648) (lf 3326223)) (node (lf 6778298373) (lf 128106595131529) (lf 13282160193960349040712) (lf 3342663))) (node (node (node (lf 148437157003280) (lf 3219847) (lf 148437157003280) (lf 148437157003280)) (lf 35737416622125) (lf 52232641470487) (lf 141303419363565)) (node (lf 84628054252200188107194376) (lf 12685107357) (lf 51132995575837) (lf 1153061708313116862)) (node (lf 53330676293663) (lf 9445602264933595545760) (lf 9445746397716005126304) (lf 3326235)) (node (lf 3825524773) (lf 5436448837) (lf 1925291) (lf 3244369)))) (node (node (node (node (lf 10872832132) (lf 3342687) (lf 10872832132) (lf 10872832132)) (lf 58827026554915) (lf 53331750395977) (lf 132507057873069)) (node (node (lf 11879587985) (lf 102265050841116) (lf 11879587985) (lf 11879587985)) (lf 3959840803) (lf 53332287348761) (lf 13651122103079349665842)) (node (lf 981886983952629915) (lf 69823216705567) (lf 139103053652125) (lf 141304224686273)) (node (lf 123705863938201) (lf 117111747289221) (lf 129757943210180) (lf 3391789))) (node (node (node (lf 40133852274697) (lf 3424615) (lf 40133852274697) (lf 40133852274697)) (lf 130304812884133) (lf 132506252353737) (lf 69826572574827)) (node (node (lf 46730922074117) (lf 138551887888456) (lf 46730922074117) (lf 46730922074117)) (lf 1515577) (lf 1008925627905638600) (lf 2072701)) (node (lf 990895282853224602) (lf 1581121) (lf 123710025195679) (lf 3514795)) (node (lf 3422871587) (lf 44535120437257) (lf 130857387475110) (lf 3350935))) (node (node (node (lf 42334217805837) (lf 3375473) (lf 42334217805837) (lf 42334217805837)) (lf 7449600047) (lf 102762974726248130400632900) (lf 140203907735727)) (node (lf 963857191877664914) (lf 35738222026781) (lf 68725987057755) (lf 14093889002893308969022)) (node (lf 12819112095) (lf 106115691421857) (lf 123710025179345) (lf 3522835)) (node (lf 15369347237) (lf 8560262138234951729288) (lf 132506789388489) (lf 3457353))) (node (node (node (lf 11678236816) (lf 3441021) (lf 11678236816) (lf 11678236816)) (lf 7583703085) (lf 103367511432038939215151174) (lf 9445818464107210014928)) (node (lf 972865490711134344) (lf 12953559197) (lf 105181121531399715726917660) (lf 70927023841345)) (node (lf 35736342732817) (lf 46734412161093) (lf 7181475939) (lf 3490077)) (node (lf 3825524745) (lf 6241755205) (lf 62129722712109) (lf 3424597)))) (node (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (lf 102816082665643) (lf 53331750395921) (lf 132507057823949)) (node (node (lf 1543675923) (lf 105564659515436) (lf 1543675923) (lf 1543675923)) (lf 12617973924) (lf 48933972287513) (lf 8523800679)) (node (lf 15944730714125) (lf 106115691405487) (lf 69825498701915) (lf 1157564758318907584)) (node (lf 106113677861009) (lf 1026937276964839556) (lf 1062977070777794724) (lf 3359023))) (node (node (node (lf 84122371432581) (lf 3359083) (lf 84122371432581) (lf 84122371432581)) (lf 8707709974640019669132) (lf 1008921229187940496) (lf 69826572574767)) (node (node (lf 17044108140563) (lf 1835104) (lf 17044108140563) (lf 17044108140563)) (lf 12953526425) (lf 1008925627771322520) (lf 14020102025498287898684)) (node (lf 1302559) (lf 35738356228145) (lf 122610245099679) (lf 3178765)) (node (lf 11476967587) (lf 99135754527527676485877768) (lf 7047274597) (lf 3473729))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 102762974726246480931749908) (lf 1144045712696983726)) (node (lf 18143619768329) (lf 68723570860061) (lf 68725718605853) (lf 17249067247)) (node (lf 14966579355) (lf 106115557171361) (lf 141302345474265) (lf 3277079)) (node (lf 6912532515) (lf 876621) (lf 7449976939) (lf 3195211))) (node (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (lf 7583834161) (lf 103367511432038939215052822) (lf 9445818464106941382832)) (node (lf 972878685320454280) (lf 12684992669) (lf 139103053766869) (lf 70926889525345)) (node (lf 53328528744465) (lf 55530236715013) (lf 1876069) (lf 3211559)) (node (lf 7046832137) (lf 100344827939109294114897932) (lf 68727060930661) (lf 3359063)))) (node (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (lf 59926403964965) (lf 62128917192721) (lf 132507057627309)) (node (node (lf 82814444134824463330082835) (lf 105565599039546) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1540260) (lf 119311441764505) (lf 2072811)) (node (lf 51129505521685) (lf 17114341567) (lf 69825498701855) (lf 3227907)) (node (lf 7084274890716363292816) (lf 179227241021511) (lf 108202919607636519910162470) (lf 3391803))) (node (node (node (lf 83572548509828) (lf 3539307) (lf 83572548509828) (lf 83572548509828)) (lf 3288719399) (lf 6107619411) (lf 13503521126143666995246)) (node (node (lf 1252047977422446610) (lf 131956831289446) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 16980484285)) (node (lf 2080595991) (lf 70922862583841) (lf 1843297) (lf 3211535)) (node (lf 3020202019) (lf 110514274869385) (lf 62129454227529) (lf 3178821))) (node (node (node (lf 918820095555379332) (lf 3424627) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452263) (lf 14497259716) (lf 111225898279995991999184944)) (node (lf 84628054144109948558278664) (lf 68723570745373) (lf 68725987057741) (lf 17114718431)) (node (lf 1318945) (lf 141300197695665) (lf 141302345441441) (lf 3424537)) (node (lf 15503515811) (lf 1925325) (lf 13355938164705535475754) (lf 3342667))) (node (node (node (lf 5436088337) (lf 3506559) (lf 5436088337) (lf 5436088337)) (lf 132504104607919) (lf 118761685827734) (lf 958547)) (node (lf 50031738724379) (lf 9298023808194401632412) (lf 139103322218709) (lf 14167680482237615964224)) (node (lf 88521357631641) (lf 11953940561512800755716) (lf 107598678076773038304280644) (lf 3375401)) (node (lf 10920940896786177097736) (lf 14832738501) (lf 68727060930605) (lf 3539287))))) (node (node (node (node (node (lf 141839281831940) (lf 3244383) (lf 141839281831940) (lf 141839281831940)) (lf 32438613270563) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 10805715081) (lf 117657945423896) (lf 10805715081) (lf 10805715081)) (lf 864788446912544912) (lf 48934106603593) (lf 811091)) (node (lf 87421711769747) (lf 69823350956079) (lf 139103053717709) (lf 141304358904001)) (node (lf 123708011454623) (lf 117111478853765) (lf 107598678076773038304034852) (lf 3195179))) (node (node (node (lf 1677795333) (lf 3539301) (lf 1677795333) (lf 1677795333)) (lf 90673421238057828838834188) (lf 132505178579145) (lf 9298226494919463764140)) (node (node (lf 46731190509587) (lf 117661166649416) (lf 46731190509587) (lf 46731190509587)) (lf 12752191638) (lf 123709622493337) (lf 2089147)) (node (lf 121506840682651) (lf 17114325167) (lf 12913288357382577635358) (lf 3326211)) (node (lf 2885984291) (lf 15436792007) (lf 130857454854310) (lf 3277117))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (lf 7449468971) (lf 51133264076821) (lf 132507192090799)) (node (node (lf 10671546515) (lf 2080894) (lf 10671546515) (lf 10671546515)) (lf 855787295844155546) (lf 1794203) (lf 69826975096895)) (node (lf 6375858207) (lf 96718788228421268019740704) (lf 106390194929471083827036192) (lf 3440913)) (node (lf 11611185315) (lf 8560262142083443769540) (lf 132506789404901) (lf 3375433))) (node (node (node (lf 1302673) (lf 3375485) (lf 1302673) (lf 1302673)) (lf 4362477615) (lf 47834326425623) (lf 132507192107217)) (node (lf 119307817394327) (lf 16980091067) (lf 68725718556701) (lf 2105473)) (node (lf 18143888220177) (lf 9445602264933327044768) (lf 9445746397715736690848) (lf 3375389)) (node (lf 2617548809) (lf 6241787981) (lf 1941613) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 58827831894059) (lf 62127843418185) (lf 139104127639781)) (node (node (lf 14027202705) (lf 105563585773596) (lf 14027202705) (lf 14027202705)) (lf 3959840787) (lf 48934106505241) (lf 8389566565)) (node (lf 981886983952621714) (lf 11732696719620923834398) (lf 9298154428528259072156) (lf 141304224555201)) (node (lf 106113677893777) (lf 125908377182341) (lf 129757943210148) (lf 3440941))) (node (node (node (lf 4899086345) (lf 3506535) (lf 4899086345) (lf 4899086345)) (lf 8707709976289488486564) (lf 123709085524113) (lf 62129856929839)) (node (node (lf 46731190509573) (lf 1736788) (lf 46731190509573) (lf 46731190509573)) (lf 4362543129) (lf 1008925627905638552) (lf 14020102025498824900700)) (node (lf 8117414157133615939724) (lf 35738356260921) (lf 140202833862871) (lf 3547567)) (node (lf 3422904355) (lf 48933703852041) (lf 1908841) (lf 3375425))) (node (node (node (lf 9887797112474236461060) (lf 3408241) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 91277957943850287122169894) (lf 102762089264516544363790356) (lf 140203773452463)) (node (lf 1253401) (lf 68723839311931) (lf 53332555816989) (lf 14093889002893308837950)) (node (lf 14966595743) (lf 141300197744829) (lf 123710025179297) (lf 3277077)) (node (lf 15369281669) (lf 8560262142083443769480) (lf 128108541542600) (lf 3490121))) (node (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 103366625961301253300994070) (lf 9445818464107210014896)) (node (lf 972878685320454294) (lf 16980123837) (lf 123709890978005) (lf 70927023743073)) (node (lf 53328528777233) (lf 55530505183301) (lf 6778806307) (lf 3522845)) (node (lf 3825606693) (lf 5167947789) (lf 68726792478821) (lf 3473749)))) (node (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (lf 1053944579064430763) (lf 62128917192777) (lf 132507057823917)) (node (node (lf 1812111379) (lf 109962706092076) (lf 1812111379) (lf 1812111379)) (lf 12617973924) (lf 53332287234073) (lf 8523800663)) (node (lf 51129237069845) (lf 106115691405471) (lf 53332690034719) (lf 3162371)) (node (lf 123705863905425) (lf 1630279) (lf 1892455) (lf 3195187))) (node (node (node (lf 110510650499205) (lf 3391851) (lf 110510650499205) (lf 110510650499205)) (lf 8707709976289488437388) (lf 5839167571) (lf 69826438324327)) (node (node (lf 47830433718291) (lf 126459138850916) (lf 47830433718291) (lf 47830433718291)) (lf 12953526425) (lf 1794139) (lf 14020088509751603462204)) (node (lf 2214846487) (lf 70922862583865) (lf 1008928926708973726) (lf 3195149)) (node (lf 11476983971) (lf 99135754527527676485861384) (lf 62129454243913) (lf 3506497))) (node (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 102762974726248130400518164) (lf 1974385)) (node (lf 18143619751945) (lf 35738221912093) (lf 53332555767885) (lf 17249067199)) (node (lf 12819095703) (lf 141300197728441) (lf 123709890961569) (lf 3326231)) (node (lf 6912598055) (lf 876635) (lf 7315742763) (lf 3244363))) (node (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (lf 62126769446929) (lf 103367511432038389123694614) (lf 9445818463007429755056)) (node (lf 1269787) (lf 16980091053) (lf 121510733455517) (lf 70926889525313)) (node (lf 53330676293657) (lf 55531042086981) (lf 59930430971973) (lf 3227943)) (node (lf 10920724719606016802824) (lf 14027432133) (lf 62129722662989) (lf 3408215)))) (node (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (lf 59926672416781) (lf 12396644407632368042000) (lf 139104127590605)) (node (node (lf 10403111059) (lf 1523770) (lf 10403111059) (lf 10403111059)) (lf 12819308695) (lf 123709622509769) (lf 2072795)) (node (lf 51129237020685) (lf 140200686117039) (lf 69825364451415) (lf 3252619)) (node (lf 8264866511433774596240) (lf 179227241136199) (lf 108203214755541699262988326) (lf 3440955))) (node (node (node (lf 109960827576452) (lf 3309933) (lf 109960827576452) (lf 109960827576452)) (lf 4228259887) (lf 5839151123) (lf 13503584177088541540398)) (node (node (lf 10268893331) (lf 1884262) (lf 10268893331) (lf 10268893331)) (lf 11584834534455803985946) (lf 14967087323) (lf 16980353213)) (node (lf 4228112411) (lf 96716463925156082222497824) (lf 53332690051153) (lf 3244303)) (node (lf 6778298403) (lf 119311039013063) (lf 7584161893) (lf 3227973))) (node (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 14765695172) (lf 111225898279995991998988336)) (node (lf 84628054252200188107210772) (lf 11658900734477227884572) (lf 53332555702301) (lf 17114718399)) (node (lf 18144022470681) (lf 141300197695649) (lf 9445746397716005191888) (lf 3522841)) (node (lf 15503581351) (lf 1925339) (lf 16040960235) (lf 3457357))) (node (node (node (lf 5436219409) (lf 3539327) (lf 5436219409) (lf 5436219409)) (lf 106114751766673) (lf 999917878962077846) (lf 958515)) (node (lf 50031738707987) (lf 1564735) (lf 123709890928797) (lf 141304359002353)) (node (lf 106113677910173) (lf 117111747322053) (lf 107598678076773038304280612) (lf 3408169)) (node (lf 10920940896786848202760) (lf 15906480325) (lf 68726792429645) (lf 3359067))))) (node (node (node (node (node (lf 1204357) (lf 3277151) (lf 1204357) (lf 1204357)) (lf 58826892337187) (lf 8707854109071898083468) (lf 132507057873125)) (node (node (lf 11879456905) (lf 1245208) (lf 11879456905) (lf 11879456905)) (lf 1080961229026328720) (lf 48934106603545) (lf 811059)) (node (lf 102814874558611) (lf 69823350956063) (lf 121510330736797) (lf 141304358772929)) (node (lf 88521223381137) (lf 125907571875973) (lf 128108474179749) (lf 3244331))) (node (node (node (lf 4899020805) (lf 3359079) (lf 4899020805) (lf 4899020805)) (lf 90673421238059478307602444) (lf 132506252353741) (lf 1957999)) (node (node (lf 15944596496389) (lf 131954818023496) (lf 15944596496389) (lf 15944596496389)) (lf 12349390998) (lf 119311307448473) (lf 1925307)) (node (lf 846764701413228684) (lf 17114325151) (lf 123710025195735) (lf 3350935)) (node (lf 3422855203) (lf 1646665) (lf 127558852591782) (lf 3277119))) (node (node (node (lf 42333143965709) (lf 3309935) (lf 42333143965709) (lf 42333143965709)) (lf 4228243495) (lf 51132995510293) (lf 140203907735783)) (node (lf 14429642899) (lf 1548349) (lf 1810525) (lf 69826438225983)) (node (lf 10805829787) (lf 96718788228420168508112928) (lf 106390194929469984315408416) (lf 3490065)) (node (lf 15369281699) (lf 7969930299079227113608) (lf 128108608659657) (lf 3408201))) (node (node (node (lf 1433745) (lf 3391869) (lf 1433745) (lf 1433745)) (lf 4362477613) (lf 52232641372183) (lf 141303419347121)) (node (lf 119309428072601) (lf 103916399599773) (lf 68725718491165) (lf 70927023841393)) (node (lf 35736342732825) (lf 9445602263833815416992) (lf 9445746396616225063072) (lf 3391773)) (node (lf 3288653833) (lf 7315529805) (lf 62129722712165) (lf 3375445)))) (node (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (lf 10994736874783114616866) (lf 44535388905489) (lf 130307900350637)) (node (node (lf 7674638256168252833928) (lf 1277980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1378133375235407890) (lf 53332287332425) (lf 8389566549)) (node (lf 1286173) (lf 11732696719070832476190) (lf 1826911) (lf 141303419248833)) (node (lf 123705863938193) (lf 954875284611965060) (lf 127558718357668) (lf 3457325))) (node (node (node (lf 4899151881) (lf 3539303) (lf 4899151881) (lf 4899151881)) (lf 8707655931444491223180) (lf 132505178546321) (lf 69826572574823)) (node (node (lf 10182981046450943836164) (lf 1753174) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1581241) (lf 977398781112287384) (lf 14020102025498824900668)) (node (lf 990895282651873420) (lf 35738356260913) (lf 123710025162911) (lf 3227913)) (node (lf 87650737709102135901454371) (lf 99135754527527676485877828) (lf 62129454243941) (lf 3408193))) (node (node (node (lf 9887797121270329483268) (lf 3441009) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702695) (lf 102762974726248130400632852) (lf 1080995317913796782)) (node (lf 18143619768341) (lf 33539064438813) (lf 68725718605909) (lf 14093889002892771967038)) (node (lf 10671579287) (lf 141300197744825) (lf 123710025113761) (lf 3211543)) (node (lf 1026915284114751620) (lf 8560262142083443753096) (lf 131957033566408) (lf 3539273))) (node (node (node (lf 1140957193) (lf 3506557) (lf 1140957193) (lf 1140957193)) (lf 62126769446957) (lf 103367511432038939215151126) (lf 8892402629997261095088)) (node (lf 972878684850667656) (lf 106115557073053) (lf 139103322218715) (lf 70927023743041)) (node (lf 53330676293661) (lf 55531042054213) (lf 7181492323) (lf 3178785)) (node (lf 3288637449) (lf 7315628109) (lf 59930565189677) (lf 3490133)))) (node (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 1053944579064422562) (lf 53331750363153) (lf 139104396091597)) (node (node (lf 1812127763) (lf 1409068) (lf 1812127763) (lf 1812127763)) (lf 1540280) (lf 123709622509781) (lf 7986798679)) (node (lf 51129237069837) (lf 12953575599) (lf 69825498701911) (lf 3187075)) (node (lf 123708011454617) (lf 56630687899719) (lf 108203214782563847118798918) (lf 3227955))) (node (node (node (lf 110511187370117) (lf 3441003) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 6107603027) (lf 69826438324271)) (node (node (lf 47830836387863) (lf 131956697071716) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 6376104027) (lf 114852675792886373586534460)) (node (lf 4228128799) (lf 35738356162593) (lf 1144037465621479582) (lf 3244301)) (node (lf 93469629776035) (lf 114912455614661) (lf 7584161895) (lf 3522881))) (node (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 120960776315076) (lf 62129856946257)) (node (lf 48930482233353) (lf 68723839311917) (lf 68725987057749) (lf 141304358887615)) (node (lf 14966579351) (lf 141300197728433) (lf 123709890896033) (lf 3375385)) (node (lf 1324114368627269666) (lf 181426532859980) (lf 7449960547) (lf 3260747))) (node (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (lf 106114751783085) (lf 122060287959238) (lf 974965)) (node (lf 32437673631771) (lf 16980091037) (lf 139103053766813) (lf 70926889394241)) (node (lf 53330676293649) (lf 46734412128261) (lf 57731139018789) (lf 3309863)) (node (lf 10920940896786848202788) (lf 14832771277) (lf 62129722662957) (lf 3424599)))) (node (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (lf 90671650296583557193433100) (lf 12396716465226405969936) (lf 130307497500845)) (node (node (lf 10335994003) (lf 138550948364346) (lf 10335994003) (lf 10335994003)) (lf 12416508055) (lf 123709622509721) (lf 2072763)) (node (lf 85837127663781805736280084) (lf 140200686117023) (lf 69825364418591) (lf 3260675)) (node (lf 8265006124671624741008) (lf 127008023060679) (lf 108203214782563847118569510) (lf 3506491))) (node (node (node (lf 109961364447364) (lf 3162479) (lf 109961364447364) (lf 109961364447364)) (lf 7449485359) (lf 1744981) (lf 13503584176538450182190)) (node (node (lf 118207768879251) (lf 1966192) (lf 118207768879251) (lf 118207768879251)) (lf 11584825526706189451290) (lf 1810651) (lf 141304224653501)) (node (lf 6375596059) (lf 96718788228421268288241712) (lf 106390194929471084095537232) (lf 3260687)) (node (lf 3020201989) (lf 128107668906183) (lf 7047258185) (lf 3162439))) (node (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450033) (lf 120960776315076) (lf 111225898279995991730552880)) (node (lf 84628054252196339615170568) (lf 12953559227) (lf 68725987057693) (lf 17114587327)) (node (lf 35736342749213) (lf 7121298999747529801888) (lf 8302034753247350751392) (lf 3195163)) (node (lf 126455515504802) (lf 15705260236) (lf 1941739) (lf 3178833))) (node (node (node (lf 82209907429036952849055752) (lf 3211649) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607917) (lf 122060220711062) (lf 974947)) (node (lf 10404224882845128286226) (lf 35738356244527) (lf 139103322218701) (lf 141304359002337)) (node (lf 123705863954589) (lf 125907840344261) (lf 107598382910851810972958756) (lf 3424553)) (node (lf 10920940896786848186376) (lf 13758931085) (lf 68726792429613) (lf 3490139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1502463c38308ad 0xf7a464c4cd0a22 0x115227bc4f70a16 0x1aa226c44d0cf6) (w 0x143222ac18f02fe 0x21743ea450b87ba 0x232e00283d70e36 0x21a43f448cd86ea)) (q (w 0x13cc28283de919f 0x1ede39687b68a0b 0x214c41048d1867a 0x1c6e38e871a91a7) (w 0x3e439b871d800a 0x1cde091811f009e 0x18c38c88630e75 0x3e407b88d5800a))) (q (q (w 0x235e091811f0092 0x73a46cc85f0f61 0x209a46dc0070012 0x10c42b148dd90ea) (w 0x2386434886691bf 0xd0435888e38f5e 0x239e471834091cb 0x85a474c17511c9)) (q (w 0x6ce11a82310366 0x1632475c72b0fdd 0x23a476c6150396 0x137c2a048ef80a6) (w 0x18c393874291e3 0x1a2a3a1c7c30e4f 0x65403548f390ae 0x23de27286b091eb)))) (q (q (q (w 0x1ac442b887510c9 0x21a43ac48578d16 0x23ee43a87ac91f3 0x21e447ec85f0fed) (w 0x71c0e6800a91ff 0x240e0b383469203 0x21e2482c5170a81 0xd12483c82b10be)) (q (w 0x21d44394909855a 0x13640b785409217 0x20ae42f882a921b 0x212a439c8fb10e5) (w 0x196c36488fb9216 0x2446470884c921f 0x219e4338869101d 0x205c40a49138a82))) (q (q (w 0xd1a48ac7b5102b 0x13ec22c491791c6 0x246e27e84589233 0x32a48ec36908b5) (w 0x247e15182a702aa 0x1cec490c8630fa5 0x18a4491c06307ae 0x21d442549258c62)) (q (w 0x24a6485880c924f 0x22ba495c8730685 0x217c40f492d8942 0x160c3c6c78d103f) (w 0x129c456492f844e 0x1e1643187849263 0x1e2a499c2ed052d 0x218c3af478b90d2))))) (q (q (q (q (w 0x114249ac74f0ebf 0x1a6c2824937886a 0x204249dc6c11273 0x1e342c247298e52) (w 0x20723c6c5ff044e 0x24f6426881d90d2 0x1e3a49fc6610b0a 0x1db23c7c86d10a6)) (q (w 0x52c035476d8e5a 0x21ba4a1c2511283 0x214c3f64945902e 0xc5403549479042) (w 0x25261c1858e862b 0x1aba4a5c85310d9 0x1aba3c7c2270f1e 0xe7c23d494d8bfe))) (q (q (w 0x254619382a4929f 0x15742b3814d0335 0x1d9e434876692a7 0x209a4aac3110549) (w 0x242c4324827924e 0x10ac2548566924f 0x256634e83de92af 0xc8c152495b8d36)) (q (w 0x257e28b86cc92bb 0x1162189c3130629 0xb2444f43158a12 0x1cae395876a92c3) (w 0x27a3b5c7d307ad 0xe7c23f4963820e 0x259e1c1858a92cb 0x21ac3f5c85f0fd5)))) (q (q (q (w 0x25ae471834292d3 0xeba4b6c6830d99 0x11ba4b7c3b100f2 0x130c29b4971886a) (w 0x175c2bd497382a6 0x185c4ac49758ba6 0x25de36089598c12 0x25e613a841b0cc1)) (q (w 0xf5a4bdc8630e31 0x1aa3e8c7170fa2 0x1aa4bec08b04a6 0x115a4bfc28304f6) (w 0x181c2c5498186fa 0x2616060806a9307 0x168a4c3c52708ed 0xe241ef49898c82))) (q (q (w 0x115c34d869d1317 0xe0c2e3858e931b 0x2646045806a931f 0x21143d34993829a) (w 0xc3e031830f0e7e 0x1f7c0bc802f0839 0x18c39c87170ede 0x1ec0fb81ff048e)) (q (w 0x1c5e16f8294848f 0x11723d3c8750fe5 0x245c35744f389e6 0x25323f9c6f702ea) (w 0x238c19f494d8d1a 0xe7c2e385a6932b 0x23d60c188f4932f 0x163a4ccc8d90eb5)))))) (q (q (q (q (q (w 0x53c086499b870e 0x9540da8216933b 0x267e02c8234836b 0x1f5a4d0c1d10b39) (w 0x2004390c3d70e42 0x268e164833e8faf 0x124c4d2c02f01c5 0x26960b489a4934f)) (q (w 0xa924d4c2fd0545 0xdbc22649ab8186 0x1a1422849ad891e 0x17dc2be49af8b02) (w 0x2744ce49b18ad2 0x12440ba80dc933b 0xdbc2dd85849367 0x26de2b4857a936b))) (q (q (w 0x1fa24dcc81d0ef9 0x59c1a047e991f2 0x1f563ea83d691f3 0x23e24ddc6991189) (w 0x31c15348f98596 0x26fe20a8546937b 0xd1446cc8d90efd 0x24542a349c183fe)) (q (w 0x271605489a49387 0x16424e3c5c50b19 0x72c14d49c987fe 0x1dfe42f877e9397) (w 0x6ca4e6c8d903fd 0x81446549cf80ce 0x1f7c430873893a3 0x16411949d380c6)))) (q (q (q (w 0x275e0a9810c93ab 0xe5c4ecc5690b2d 0x1cee39d806293b7 0x1172396c72d0eb9) (w 0xe2422e475d87fa 0x217c3ad49dd92b6 0x1a342f986ae8eb7 0x269624a89a493bf)) (q (w 0x20824f0c2e90529 0x5a42a348219296 0x9f413b806a9297 0x9f61cb859c84ef) (w 0x1abc4f1c9110cc1 0x279e0e9859c93cb 0x1ad44f4c969089d 0x1a2422749eb8d1e))) (q (q (w 0x26de1b789b693db 0x1a1c35a88210af9 0x20442a349ef8d1a 0x27ce16686ae93e3) (w 0xa9c15282591281 0x27d620b83b29283 0xd1a4fbc49908b1 0xaa24fcc0e11332)) (q (w 0xb8414d49fb83a2 0x1f6e3ed83d693fb 0x1fda4ffc4df0d61 0x168a394c5410e52) (w 0x217439747f78c8e 0x1ef642e87bc8e5f 0x1c5643087150009 0x280602981870261))))) (q (q (q (q (w 0x1ab2501c6e90d99 0x14442354a0590d6 0x17242d24a078876 0x282e2e5858a9413) (w 0x11c2506c4150cc1 0x28461ca8a0f886a 0x1fbe3f789450d6d 0x3c2285c3db0a15)) (q (w 0xc9c03540f18186 0xc5c0354945864a 0xfdc1e24a138632 0x2c42374a1587f6) (w 0x286625e8476942f 0xbf450dc6270d95 0x10042ee83de943b 0x3a250fc6730cea))) (q (q (w 0x10d42274a21817a 0x289605f84789447 0x110634284410b01 0x289e296849d08f1) (w 0x28a6321860b0ce1 0x19ca286c10f0a19 0x19c2515c5c90c8e 0x10bc4774a2d8c36)) (q (w 0x1cfe422873e91df 0x1dbe39c88610edd 0xea629f83a908d5 0x112a3b7c76f00c5) (w 0x14744914a2f8882 0x18542c94a318a3e 0xfdc20086709467 0x28de061847c946b)))) (q (q (q (w 0xa9251cc9e90d61 0x10ac2af4a3b8192 0x218c4204a3d8952 0x1f4e1eb863b0fa6) (w 0x404002871b0ec1 0x1d8601c88ee8e37 0x9e6140827900d5 0x1572477c87511e5)) (q (w 0x14b4479c42b093a 0x290625480ec947f 0x250a521c0c70549 0x21d43cc49438116) (w 0x1e863dc87a08f33 0xec2522c5c50b45 0x1c640024a4786de 0xf5c49088028e33))) (q (q (w 0x25ec3a749218a42 0x1cfc031497b800a 0x29261cf85a28e7f 0x292e31785690b31) (w 0x26d24bcc6f912f1 0x19ec22049b58d22 0x271624789c48883 0x26ba3c6c68d0f19)) (q (w 0x12241d449af8d22 0x235e16788d68753 0x1b5c2ee86630ca1 0x1b5e39280048cc7) (w 0x1238fc71f0009 0x1cf403140058e46 0x1c9639c80628e47 0x1fa031c74100c5))))))) (q (q (q (q (q (q (w 0x1d1403f47398e8e 0x1cf63a4809a80ff 0x6ba04dc74b0135 0x1e4c12641af8ee2) (w 0x1d063ca828e849b 0xf5a147c797051d 0x1f741f943d78fb2 0x1d163ff84ba87e7)) (q (w 0x176a25dc7fd0975 0x20e42ed4747906a 0x1d2e41d85da8e93 0x176a3b8c8330bb5) (w 0x216434545db906e 0x1a2e42d868a8f27 0x9320d7c875035d 0x21d425d424d90ea))) (q (q (w 0x1dc643a87708977 0x21423cac8530f95 0x214c1f9479790a6 0x1d26429874887e7) (w 0x1fe23e5c8170f99 0x205c39c47cd902e 0x1cf640b873c8e73 0x1e6a3a2c8170e89)) (q (w 0x21a43a3479b90d2 0x1e4e43487928e8f 0x1a2a3e4c85f0f91 0x1ee43c8468b90be) (w 0x1e0e3dc87828f23 0x1efa04dc7b90135 0x218441f47b990c2 0x1c9643087248f7f)))) (q (q (q (w 0x1e8a39ac8630e69 0x218c38c47a390c6 0x1dae431876a8e33 0x1f023a0c8630e81) (w 0x21743a847c190ba 0x1dd642e87748ea3 0x1c7a147c85d051d 0x2024002471f908a)) (q (w 0x18e4048062800b 0x1cc21ebc80907ad 0x1eac3aa47318f56 0x1d8e3d587628eab) (w 0x1ea23bcc7ab0ef1 0x1eac36b47a98f56 0x198e12e86628daf 0x16a123c137048d))) (q (q (w 0x15b4477405b803e 0x1f662b588ee8f57 0x23a3aec4010eb9 0xf7a3eec039085e) (w 0x12fc28387f98d4e 0x1ffe393880a8ffb 0x202621887030acd 0x205e26f816f023d)) (q (w 0x1ce2419c1c103fd 0xa1a41ac045082e 0xff41c7483780ca 0x26c241cc58f0b1a) (w 0xe7241dc1c10d22 0x9ac330483f8e86 0x21461b8844c908b 0xf7a429c20311a9))))) (q (q (q (q (w 0x1b0434d869d0c42 0x216613389a28c43 0x1eba42dc1b90535 0xb2419f82bb0f36) (w 0x104113485d84ce 0x3d43d7812d0f16 0x99c164885d067e 0xed4223854690bf)) (q (w 0xbc2e08415134e 0x83a430c1750922 0x291a002c0050f12 0x1e261ca802f0b7e) (w 0x18ea431c4111245 0x26d2434c063108e 0xbd414b48758bee 0x26c647d86609347))) (q (q (w 0x89a523c439089d 0x7ea526c269008a 0x15c40d74a4f804a 0xe7c4544a51840a) (w 0x294e2d685c10b46 0x295601785c103fd 0x295e014817301c5 0x2966289851b1245)) (q (w 0x26ba52dc6190d81 0x213a52ec5bf06de 0x1f041cd484f8f92 0x18bc3654a5f8e46) (w 0x1a544af4a618d26 0x298e204856292bf 0x299619f887314c1 0x105449f4a678606)))) (q (q (q (w 0x11aa49fc26b0bee 0xec247fc6c911fe 0x96c32841eb83d6 0x2182534c5a30b4e) (w 0x1ec43e4875b055a 0x77a430c7b5102a 0x13642274a6b84b2 0x11da536c4910152)) (q (w 0x196a537c0c90a6e 0x21841a2493d927a 0x2186156827302ea 0xa62538c5dd0c9d) (w 0x7042be4a738372 0x29de181895e94eb 0x1f1a53cc6950d99 0x1f443ef4a7b903a))) (q (q (w 0xc1c3914a7d883e 0x189c2d14a7f860a 0x29bc23d4a81872a 0x2a0e2498a5c94df) (w 0x1cf607c80b30e79 0x2a160e880b10551 0x13410487d10e65 0xafa543c2270442)) (q (w 0x3e438c4a8981f2 0x2a3618188f89517 0x22ca547c2f51395 0x5d4548c8c50dfe) (w 0xab442c83470606 0xdfc1ef4a938592 0x1ae434d869d0b16 0x1ec43bf8a551152)))))) (q (q (q (q (q (w 0x2a5615682731526 0x22f254bc2031245 0x299c4dd4a9994ce 0x22a454a85c7117a) (w 0x2a4c3d8877f14aa 0x2a5615682730592 0x163254dc88710b6 0x2a540dc8a9b0d7e)) (q (w 0x18c412646bf910e 0x235c0f2820305fe 0x124452b84d901c6 0x299c46286ff1166) (w 0x269c45485c7117a 0xbdc44781670152 0x6e40dd86bf0536 0x1ec43b3875b152a))) (q (q (w 0xb2454987ad0f5e 0x22744568a8f112e 0x18c61398887055a 0x1a741ef80590261) (w 0x196a35fc2f50d36 0x18bc53088fb91f6 0x22ba54ac303151f 0xe7c3658a9b8d2a)) (q (w 0x2a762d285a70c4e 0x8b411980830511 0x76c0fb82170372 0x29e2116c1d103ba) (w 0xe7c2af88af0a1e 0x127423b4233877e 0x1b3c34a850f115e 0x8cc2d586270d96)))) (q (q (q (w 0x108c54c822d153a 0x1ae438983df0606 0x1a6434d869d1376 0x1d6c3bf89a71152) (w 0xd1c3d687b11216 0x223c16581670152 0x227445682f50d7e 0x195444382ad0656)) (q (w 0x18c445c85bd04e6 0x134050873c845b 0x1ddc39a871900c6 0x15a41bc81d70ee6) (w 0x81410186870d0a 0x7dc33083e900e6 0x89c110857d0b0a 0x1e2c40e877f0f2e))) (q (q (w 0x1ebc3d887b30f6a 0xb2454985f70382 0x1a442de822d112e 0x22b413986311172) (w 0x8b644382ad113a 0x1041b48409080d 0x48c22685470467 0x1ed43b388cf102a)) (q (w 0x2a426c88f90f5e 0xf7c35f888f0596 0x227430c869b0d3a 0x1f92144c49102ea) (w 0x12c20f80bb0eaa 0x48c2a380f701f2 0x27144d98a57023e 0x5d415680a909b2))))) (q (q (q (q (w 0x4c2318c2c90922 0x29ba35fc58b07fe 0x17142e583a30966 0x740e746bf8d7e) (w 0x22a239ec29b0262 0x1e2654e85a70f12 0x17240ff802f1151 0x1e260ed87890b5a)) (q (w 0x18d431c802914b1 0x16cc36586cd03fe 0x1cf43c488bd0d26 0xf8435f88b90382) (w 0x1a6c34e86b907be 0x22bc318888f05ee 0x1dfc3e4881514ee 0x1ed448587670eb6))) (q (q (w 0x2a4c3d687af0f62 0xc0c144889704ce 0x1bf445988c50922 0xab411688bf0e12) (w 0x8b644e8887115a 0xa262db862f121d 0x18c61bf85c70b15 0xbb435fc2af052d)) (q (w 0x8b439ec8a10dfb 0x1dcc545888e845b 0x1a1c0eb885f10ba 0x7dc1028203002a) (w 0x89c11085850afa 0x1ec43c5881d0efe 0xb2454a88590f5e 0x16f413582ad0606)))) (q (q (q (w 0x1afc45047898382 0x22e4348878910bb 0x18842f2861d112e 0x1a741ef89bb0d82) (w 0x221c44e822d0d36 0x8cc2c24789915a 0x17dc0e08661044e 0x18c445c86910b7a)) (q (w 0x1d6c3cb89a71152 0x1ec43d9878b103a 0x2a447c88bd0f5e 0x9cc1818a6702ce) (w 0x228444b888f055a 0xbb417a82f70d76 0x26ec1ef8789058e 0x221c456869b0d3a))) (q (q (w 0xdfc5054233913a 0x237c53688b28f13 0x1b3c365850f0d02 0x22f43138649050a) (w 0x16b42d9866b0cea 0x172454e46cf8d22 0x243e2b188b290bf 0x1b3446b850f09b2)) (q (w 0x22f434981d503a6 0x7fc0e8802910be 0x22e40e086cf03ee 0xf7c18184250f12) (w 0x1a6c34e89bb0d76 0x1d6c3bf89a71152 0x1ec44858767119e 0x2a41a387ad0f5e)))))))) (q (q (q (q (q (q (q (w 0x223c156826702ce 0xbd417b88a1112e 0x22fc4bb82c705da 0x221c456822d0466) (w 0xc2c366422d913a 0x10dc264844e8467 0x179c2b5857c8d77 0x18bc34986c88bcf)) (q (w 0x217e3ba81d68d9f 0x230a4e2c31912fd 0xc0c530422d845a 0x16141ba876a94df) (w 0x18cc3654a798bce 0x11044774a8b8612 0x8ca549c1bd0ada 0xa2c54942338a36))) (q (q (w 0x11441f5837a952b 0x1eec38c8439089e 0x2ea54cc7250e76 0x144c25d497b92f6) (w 0x113a54ec4370992 0xcfa54fc437096e 0xd02550c26505fe 0x12ea551c1610602)) (q (w 0x10dc07d84d1153e 0x1c8440084ea954b 0x113c1f5845089d7 0xa2c3d5837a87d7) (w 0x1f6c3e886d70f76 0xf941f1844c8f57 0x2a9e26485409003 0x1f52554c30310b1)))) (q (q (q (w 0x1c6438e873b0c5a 0x7dc00881fc8c5b 0x113c1f584ea8023 0x5bc1a044eb953e) (w 0x68c0eb4a9f8596 0xa40b880e29557 0x27ee17e89fa955b 0x15f214ac2af0529)) (q (w 0x18741ef4aaf837a 0xa40b280e29563 0x2ace13481fe82cb 0x1b3255ac1750681) (w 0x274c20e4ab78a1e 0x196c33082491573 0x2af605188ca9577 0x179c53c85f50ed5))) (q (q (w 0x88c0df804c8beb 0x2a140fe4a798442 0x2b060eb81fc957f 0x17641074ac38052) (w 0x7fc0d181fc958b 0x940e181fe958f 0x2b2e1cc859c9593 0x1c8a566cabf01c1)) (q (w 0x27141b14acf82e2 0x2b4615789c586ce 0x2aba569c5c70b19 0x17e43564aaf8ada) (w 0x4ec15d4ad589c2 0x13a63eb84e895af 0x1f5e1388171068d 0x112a56cc6370d95))))) (q (q (q (q (w 0xf5c41e4adb886e 0x70c4d74add8c0a 0x26be40e88cf06f2 0x16924f0c1cb13c1) (w 0x2b862e48adf83b6 0xcfa571c7850e75 0x1c72572c265060a 0xa8a573c7d50ada)) (q (w 0x1a142ce4ae983a2 0x2bb616988f695d7 0x8fe124823f03ed 0x2bbe14684390f25) (w 0x1e4e145856d0f25 0x4d609a81430a81 0x29d2578c6450ce1 0x99c3f94af38ad6))) (q (q (w 0x21ac3f5844a95eb 0x21ac3f5844c95ef 0x2bee025892295f3 0x2bf616682730fe5) (w 0x9cc57fc9170d61 0x23a2580c2cd02ea 0x2bf2474c68f09ae 0x1f244354afd855a)) (q (w 0x1a3c26b8b009607 0x10444924b01855a 0x2496330865b0836 0x57607b815d023d) (w 0x240a511c4871445 0x2be4356490384e6 0x2c16347849109ae 0x24da583c2f30535)))) (q (q (q (w 0x31c4a74937890e 0x17ec13589e49613 0x2c3657b86b09617 0x2c3e3478437099e) (w 0xab40548167134d 0x4043b187da9623 0x25c15c82bb0baa 0x1a142254b138576)) (q (w 0xdbc2df8b158af6 0x28ce0e58a32962f 0xd9a58cc5ff14e9 0x2bb258dc27f05d2) (w 0x1a3c05484e515f2 0x2a4c0e186d6963b 0x1a0421c84410fb6 0x112c2fe85ed0d12))) (q (q (w 0x16fc4d68b17161e 0x207c3f5886506de 0x135c34786b110d6 0x2a043644a93891e) (w 0x1a543d3890b08d6 0x1a342f98afc9503 0x1a5428b86c895fb 0x234c43686ae963f)) (q (w 0x2c8658c85ff11a7 0xa5a591c3690b15 0x244432d4b25858e 0x222a594c6af164f) (w 0x20c098488b85d6 0x245e48b86b69657 0x10a614084291459 0x28b605b80b511a9)))))) (q (q (q (q (q (w 0x232a596c0c308f5 0xa9a597c43b087a 0x17bc5794b318562 0xa940ee898495e7) (w 0xacc5098b338546 0x9405380e2966b 0x116c1fd8458966f 0x2cee21583ce9673)) (q (w 0x29b23a1c7430731 0x7543a14b3d8d02 0x26a22ccc5990b2e 0x1cd439d474383a2) (w 0x47c091813d009e 0x26a63788ab4827b 0x16fc4d689470b09 0x101a4a3c69106de))) (q (q (w 0x238c3574ab5884a 0x13944f48aec967f 0x1eca4f4c68f0152 0x58c1a04b418f2e) (w 0x2d16009804e9687 0x2ac24e6c9cd068d 0x9cc52a4ab18c1a 0x1e544094b47855a)) (q (w 0x2d263d8833c9027 0x59c22787e901b9 0x20943c18a548fd3 0x11ac46787f49697) (w 0x2c7a5a6c435089e 0x2d3e2cb882b10f2 0x165a49dc9591275 0x5d44844827904e)))) (q (q (q (w 0x2566467844e9213 0x165a5a8c5f70cb5 0x841c74b53872e 0x19ac129865296ab) (w 0x1a142c142538cea 0x218e20d886296af 0x11aa5acc01b01dd 0x1ccc0264b5b886a)) (q (w 0x2d542c5404d8e4a 0x2d7620a854496ab 0xaa25afc6470b55 0xb5c19f4b6183b6) (w 0x2d960e4800a96c7 0x276a5b3c4c70d61 0xa624edc6950c5e 0x16bc5254b698396))) (q (q (w 0x1a4c31789d89497 0x219c29f49d98b5e 0x241c2cf4b6b8d5a 0x18bc18281d514c2) (w 0x2dbe0dc8b4696db 0x23c24acc959101d 0x26640704b7182d2 0x17b44914b738682)) (q (w 0x2dde4858a0296eb 0x248a489c9130d61 0x1aba5bcc6330c56 0xc1c4914b7b8bd2) (w 0x1b9c3574b7d860a 0x1ade4f186b696ff 0x248a4f1c25b0dc5 0xd1a5c0c5190a22))))) (q (q (q (q (w 0x1f525c1c27102ee 0x1ac435783ef0996 0x2e1e26586b0970b 0x29ee2bd8a7b075d) (w 0xed25c4c8e10ef9 0x248a427c661109e 0x2ac38c4b8b899e 0x2e3e06f8b8d8146)) (q (w 0x150247dc8fb0d95 0x1502494c6cd1252 0x2e460ba849109ae 0x163a5c9c7b70ff5) (w 0x21cc4d44b958372 0x2e6631a8922972f 0x238426b86f70d61 0x2a3e2d78a8e9737))) (q (q (w 0x2e760ba86f7068d 0x1b2a5cfc5f10d5d 0x2bac2354ba1924e 0x49c201805c9747) (w 0x5f4035405d8256 0x5f632085a4824f 0x49a5d2c6411491 0x17144764127831a)) (q (w 0x2e9e2e2858a831b 0x1c8a5d4c7750e45 0x151c2a0807d028a 0x14441d4423d847a) (w 0x2eb626986b09757 0x1502573c56b15cd 0x1aba266c4cd0a26 0xb3c15d4baf8bda)))) (q (q (q (w 0x2ece15a82969763 0x38a4e4c4051391 0xf7a5dac02f092a 0x299a304c6170c12) (w 0x125c48c46178dde 0x2d3c34288fe94cf 0xe5c34a84890a2e 0x2ede34689fe969f)) (q (w 0x288a5dcc4df1225 0x6c1c94bbb89ca 0x2ef60ed82a68037 0x8363ea820d0e45) (w 0x2efe2d283bf0b55 0x2ed20a7c14f0195 0x22825e0c175055a 0xb94176889d0606))) (q (q (w 0x2f16378895e9787 0x2f1e03580c50549 0x2f1a5e4c2f30525 0x1a3c5764bc79426) (w 0x25664ac854095db 0x2f2e2b485af0af9 0x1afa5e6c31106c1 0x1e9c50b4bcf85d6)) (q (w 0x28e63478a38942f 0x28e25e8c2d71299 0x113a5e9c0a909ca 0x1a3c05484e50fde) (w 0x2f5617182968fdf 0x2f5e34685f31651 0x1ab429f8657163d 0x145c435881110f2))))))) (q (q (q (q (q (q (w 0x195e24184d70d1e 0x2562547c5f3151d 0x1b2a4acc16f09b2 0x2f6634983050c72) (w 0x196c5edc9110d59 0x53a5eec5f309ae 0x17ec357409d813a 0x2bae5758470829f)) (q (w 0x219e2a388670d65 0xe425efc16909be 0x2f8622d845907f6 0x2f8e28384f507bd) (w 0x219a5f2c8e10d61 0x26da433c4df02de 0x207c58a49b78d22 0x2c5635a886b0fd6))) (q (q (w 0x125420a86f317bd 0x139405489ea97cf 0x8242ed4be9886a 0x1ba436445db8c52) (w 0xa9c0aa82a297d7 0xdb41b988ca97db 0x1a345d78b8497df 0x16c42b4827c97e3)) (q (w 0xb9c083812e84fb 0x105c0bb854697e7 0x2fde063847e97eb 0x11aa0a8c1510651) (w 0x244c406867b0f4e 0x18d4104877097f3 0x198e33185a297f7 0x1aa5fec78303f1)))) (q (q (q (w 0x11e251dca131476 0xa8a1dfc47f077e 0xdbc2284bff8622 0x221c59688ae9803) (w 0x2cb624084950912 0x372481c2ad1205 0x208435a4c039332 0x10542da83ae980b)) (q (w 0x301e37986b2875f 0xf2604c38308b5 0x8c5fe4c0b810a 0x30363c181f697fb) (w 0xec4058802301dd 0x208c3d387cb08e2 0x16c41b785811036 0xe5c21a86910ad2))) (q (q (w 0x12f429c4c0f890a 0x1fa627287e89823 0xb02609c4a91675 0xffc02d42c1840a) (w 0x2e9e3088ba680b7 0x29ba5d2c5c91749 0x1bc453b4a6f8dde 0x1e26309878894ef)) (q (w 0x2eba4dbc5b1136d 0xb6440b4baf8d1a 0x29461458a50902f 0x1f5a556c2ad1559) (w 0x1a3c56a47d7855a 0x2c663468b1895ab 0x276a5c8c6f71721 0xb4c4ff49db8b5e))))) (q (q (q (q (w 0x2a3e3738a8e982b 0x20d2160c28b0581 0x1be4430416d82da 0x218637b8b00906b) (w 0x219a580c68f1735 0x1a3c5f2486785b2 0x2f5e3738bd69737 0x2ca247fc69511fd)) (q (w 0x1a345904be58dce 0x2c5e3488b169643 0x23a2144c6930511 0x1a3c35648e98dee) (w 0x303e34b8c0e982f 0x17d249fc5c1127d 0x1a4c5b645f58d22 0x2c563478b1496db))) (q (q (w 0x2f725d5c43b1755 0x1a3c3f44bdd8de6 0x2a563488a948fd3 0x1c943ef862f083d) (w 0x1c8c3e0839b07c6 0x5042a0853f00f6 0xea44af824b12e2 0x1fac225886f102a)) (q (w 0x1a5428b846b10d6 0x2c7c24187a7086a 0x1ba435888651216 0xf7a60cc4d70d1e) (w 0x219a60dc6a10d46 0x70449f48678dee 0x2db63778b6c927f 0x1fa25eec69117b9)))) (q (q (q (w 0x182c1ef47e98152 0x216c2c04c1d8c36 0x20ca60fc691104a 0x26e44da48338b7e) (w 0x30860e28b64936b 0x5e25a4c77f1691 0xacc15241798ede 0x10d42428a388edf)) (q (w 0x12244944c2389ca 0x309626f816f0a2e 0x1ac42fe84cb1245 0x1eb2613cbaf0d5e) (w 0x2ea5bbc9a916ee 0x2ea614c73f0ea6 0x238460b4c2b8126 0x17fc1b78b14985b))) (q (q (w 0x5cc01480e0985f 0x1b3412586c89863 0x17fc0e0878e9867 0xbf4366478f8d1a) (w 0x30de0e58b06986b 0x19b261cc3a308fd 0x8c21fcc67307f2 0xdbc49f4c3b80b2)) (q (w 0x18bc49e493f8d22 0x291e0518a46927b 0x27d24d7c0ab135d 0x1c0c45f49f5805a) (w 0x1aba61ec8c51166 0x17cc2c24c3f8cee 0x16cc2de88ba9883 0x22d42db88b69177)))))) (q (q (q (q (q (w 0x187c1ef48b59176 0x22ee0e28b06916f 0x230a45bc60f116d 0x310e45c88bf0be6) (w 0x310242fc85f14fd 0x16f434681c306f2 0x24f649e8bca988b 0x25325e5c1c513f9)) (q (w 0x311e16b8b6311c6 0xb5c34784d7122d 0x312e13883429893 0x27f2626c2671739) (w 0xb9414b4c4f8396 0x314e158829698a3 0xa6262ac0bd054d 0xb5c5904c578562))) (q (q (w 0x316e058847298b3 0x112c4b4c9690d59 0x3176347836f0be6 0x75a62fc1b91399) (w 0x6241af4ba99752 0xb644814c618566 0x31961f2892298c7 0x2be38f874d015d)) (q (w 0x4ba38fc2f318a5 0xe5c235405780ae 0x9bc2fd8be48e9b 0x31a64b586b298cf) (w 0xd1a635c0210721 0xeba636c17704ea 0xbdc62943af872e 0x31c61b5844a98df)))) (q (q (q (w 0x2ea639c7bf0fbd 0xf942a24c758ea2 0x142446143e58a82 0x22e2284c8ad111e) (w 0x22f445788a9132e 0x40449a80ba98ef 0x1a6c1ef4935812e 0x188463cc4ff09de)) (q (w 0x17dc2de8a7498f7 0x31fe2de857c98fb 0x31f633f867718f9 0x11dc50a84bd07bd) (w 0x32065d285c9073e 0xf7a641c69b14d1 0xe24642c6a70d52 0x32261c5845e990f))) (q (q (w 0x3172645c97308f1 0x6da646c68109ae 0x191c2d245e38bc6 0x5d437c8346991f) (w 0xbf41504c9184de 0x32560588c9383a2 0x26fa64bc4c70251 0xe8c23b49bf8df2)) (q (w 0x1fde2e487f69933 0x326e32385c90cd5 0xf7a64ec1db123d 0x25f43354a299452) (w 0x10ac64d4c9f8cea 0x32262838c889943 0x287a651c64307bd 0xf7a652c283085e))))) (q (q (q (q (w 0x136c3564ca78f12 0x524040819e9953 0x22f2655c12b025e 0x22fa656c8af0d2e) (w 0x4ec49a4caf8de6 0x32c637a88be926b 0x7d2659ca430015 0x2c8a4fdc33f13f6)) (q (w 0xe40354b238bca 0x2cce4a28b32996b 0x323265bc915068d 0x76c2d34c8d891e) (w 0x32ee351898a9973 0x19b265ec4f907bd 0x61c3b04cbf811a 0xe1422d47618502))) (q (q (w 0x33060c380e8870b 0x2b4a661c18700d5 0x181c1ef4cc59562 0x307444b4cc78c26) (w 0x274610489d0983b 0x1aa646c6f31919 0x8c2664c1930302 0x76c1514ccb842e)) (q (w 0xa0c33a4ccd8016 0x25460608950999f 0x4c2307c60f0b21 0x2a6c4624cd180aa) (w 0x32760048c9c9537 0x334e00c80210791 0x27c63f5840913e1 0x322e0638c8b013d)))) (q (q (q (w 0x135c47486c51225 0x5d437b86770922 0x2b5e56b8b1299ab 0x31c04f897317ed) (w 0x2c4e0c3894092e7 0x21cc53b40e781ce 0x3945894a9f953e 0x30cc3e986c89627)) (q (w 0x2b9446c823e99af 0x19401e4cd98fa6 0x3376410858499b7 0x74401185c103f1) (w 0x2cc407488a90f06 0x1ac405e892d10e2 0x2c3478c1909ae 0x6e40e381cd1186))) (q (q (w 0x314c14c82c705ee 0x225a66fc2b11626 0x22cc454893f0e3e 0x235249fc8bf1172) (w 0x31145578093026a 0x205420d844f12e2 0x2dac3f588fd103e 0x145c21a865710de)) (q (w 0x2f7449686ad0c66 0x22e449f8c430b7a 0x120466f868f09ae 0x31bc46188b30de2) (w 0x26c232bc8bf04e6 0x227444b8a770bf6 0x17045ea88af05e6 0x22a424d8297082a))))))))) (q (q (q (q (q (q (q (q (w 0x9cc32b8931115a 0x22cc37882b1117e 0x336a32bcc6f1186 0x2f5414c83290032) (w 0xa9407481dd11ab 0x2c4c25580c31662 0x314a49fc43f0562 0x54415249b1858e)) (q (w 0x2c0ee80bd013e 0x17140e381cd0b4e 0x21dc4708bd11172 0xbcc44e889714ee) (w 0x2f5414c88af0742 0x24fc456849b052e 0x22cc46286f10562 0x54663788c31142))) (q (q (w 0x5444968c191261 0x31bc46186571362 0x54646288a11166 0x3a432bc0190079) (w 0x25aa49fc0650296 0x225c34786b104ce 0xca417282e11186 0xa5c14c82c7127e)) (q (w 0x2cc415281dd05fa 0x10fc26c84ab0186 0x5bc46286f10562 0x29da255c8b31142) (w 0x225c44e82671256 0x1bc45e182f505ca 0x285c152492b858e 0x19ec17e880d12d7)))) (q (q (q (w 0x137c4898c2511e2 0xb1c28b892b1186 0x22b424d8297115e 0xac424088a90956) (w 0x223c0b788c50de2 0x12ae45988a102a2 0x2c415282fd12bd 0x20343d3890b12e2)) (q (w 0x145c26c8a178a82 0x5bc255892d1262 0x23143788151111e 0xac424088b31142) (w 0xe3c01089c682a3 0x1502255cba70c22 0x28bc4d64b1382c6 0x26b61b7881d119e))) (q (q (w 0x1c8c53f82650689 0x2dae28b8b5a945f 0x15041f284c90ed5 0x57c0b587228993) (w 0x336e1388a7e984b 0x83a072c0e501cd 0x15ac17f80e795c6 0x1e6447782bb057e)) (q (w 0x337e1728c52841f 0x2ee2670c93f0531 0x5e2671c16f05b2 0x9c40bc407580ea) (w 0xca2672c33f0682 0x2cc4152825919c2 0x22bc49680c319be 0x1a4445c4ce78562))))) (q (q (q (q (w 0x339c495829699d3 0xac4637888f02de 0x77c0d8829899cf 0x30c59882a504b2) (w 0x9661588151115e 0x230c675c9b11831 0x966673825919db 0x339e457849b1159)) (q (w 0x223c0b7892b18a5 0x339a677cc6f19ce 0x136c3584ce784b2 0x11ac0b189230cf6) (w 0x1f341a189f5140e 0x21ec3db88e10f96 0x29dc133887d10ee 0xbcc44e88970606))) (q (q (w 0xb1c28b86f105c6 0x137c5fc88f093eb 0xb1c4fa888f02de 0xe5c62986350c72) (w 0x24c445485b9169e 0x339c28b88bd1186 0x544240825919de 0x2cc20a8c8b30de2)) (q (w 0x544450425994d6 0x18d452c4151918a 0x27d637886cb17b2 0x1672535c17b1985) (w 0x11ac34286cd1926 0x33b25fcc7a711ba 0x2f0c4614c9398de 0x2fe64858bf89987)))) (q (q (q (w 0x22e20d1c1a30b39 0x1a2c3ce4ce78ad2 0x2a9e2898aa699db 0xeec29b814d01d5) (w 0x11e422c845b097a 0x259a075c47b0746 0x30c0754cef8b96 0x3b4042894081d7)) (q (w 0x30c678c0ef010b 0x22bc0b7892a99e7 0x31bc6798297111e 0x223a67ac2b102a2) (w 0x33ac4574cf785b2 0x33d467988ad1186 0x22a2675c2b102a2 0xe5c45f85e519de))) (q (q (w 0x11ac45c86cf0d66 0x1a343d3890b11c2 0x244c406880f0cf6 0x33d626f851711e2) (w 0x33e61c185cb0789 0x33ee2b485b31631 0x102467c8cfd9172 0x20543678543117e)) (q (w 0x21ac437890b103e 0x33bc45f4cf990ca 0x1acc45c85e50bf6 0x2cb44548cf917a2) (w 0x225c0b784df19ea 0x2f5416382e1111e 0x145c66f88c3052e 0x54467983a5115e)))))) (q (q (q (q (q (w 0x33ac37882b10b2a 0x24ac0b7888e965b 0x2f4005492b98de 0x7340e380ed19df) (w 0xd0c45c815b19eb 0x305267cc26717a2 0x72c44788b90d1a 0x230c67c889705e6)) (q (w 0xa5c14c82c71256 0x21f443b87b711c2 0x54407588af14ee 0x227418186f10b2a) (w 0x22841588ceb165a 0xd0466d834681d7 0x22ca596cae5184a 0x33cc45740eb81d6))) (q (q (w 0x324e1588c9319b7 0x285a675c2b119e5 0x223c0b784d90906 0xac437888ad1926) (w 0x285e67588af0a2e 0x102445f85c50cd5 0x189c2f285fb1172 0x2fac359894d0a86)) (q (w 0x1ed448588e1102a 0x116a5f5c7ad0f5e 0x33fe0058c938042 0xa9415180bd03b6) (w 0x99c5f5834305fa 0x223c44b816f09be 0x145c3788bd505c2 0x24ac46182c70532)))) (q (q (q (w 0x33ac45782b1052e 0x223c5db88b897d7 0x33e444b82f316d2 0x21f443b87b711c2) (w 0x2fac44e830312be 0xb1c49587111186 0x22bc50b8299052e 0x1bc445e82b119d6)) (q (w 0x11ba075c0eb02a2 0x3ac45041418282 0x9cc30b40eb9166 0x1e9c62d8bf882a3) (w 0x285e0e48be09257 0x3ba5dbc07102f1 0x25040764beb817a 0x3ac4624bf9817a))) (q (q (w 0x33e63e383b081d7 0x225a649cc9317c1 0x340e1338d019396 0xa6a674cce91159) (w 0xde42c04d059202 0x16a60e885a89a0f 0x1ec0bc4d098c4e 0x34361338b629a17)) (q (w 0x22f4687c5b91151 0x344e56a8b789a23 0xe4268ac7b71a19 0x262c22e4d17803e) (w 0x239616c88e49a33 0x258c4804d1b8d1e 0x70c6834d1d8536 0x27f45e58b649a0f))))) (q (q (q (q (w 0xb5c44e889716cb 0x84c0354d1f859a 0x348624789be8427 0x164a691cb790d95) (w 0xb344484d25870e 0x2aa444f48919132 0x137c47248999a1a 0x1c9a44fc16f0de2)) (q (w 0x18ec3e988490826 0x1bc454f441390c6 0x5bc16c834090c7 0x2a7e3468c2691cb) (w 0x15fe2bf86790b09 0x12242dc83971745 0x5bc16a83409747 0xd1403e8546984f))) (q (q (w 0x146c5894d2782ee 0x1fac5ab844a9627 0x34a64358b57903e 0x3462695c14d0a6d) (w 0x25b268cc6a90d4e 0x146c5bc4d2d8a36 0x135420885469a5f 0x34ce01280e29a63)) (q (w 0x145c49b83e506f5 0x124454c80030176 0xf962728d1a8007 0x2a663658d2f0d99) (w 0x221a398c7310fc9 0x51c0cf4d2f81d6 0x334c0978131085e 0x99c09e4147803a)))) (q (q (q (w 0x2b943eb801507da 0x48c22683470682 0x1d6c3b388cf0f62 0x34d605482ad0eb2) (w 0x5d41568d030689 0x26b467c4d378de2 0x16b467488b906de 0x20fc44b86190cde)) (q (w 0x99c12f849113ea 0x9c413284090a2e 0x1b2c313840b005e 0x28c05d49ad8de2) (w 0x21f439680e301c2 0x12440178d37135a 0x99439187510a2e 0x5d4156834504e2))) (q (q (w 0x74c5c649ad8de2 0x2374475859d089a 0x15a42bf881b1046 0x33e624888b90b66) (w 0x21e46748b571171 0x340c67c84130d96 0xe641e983e307ce 0x1f043ef89ad083e)) (q (w 0x1c8c392873b0a2e 0x195458985410a8e 0x9c41328491154e 0x1bc40ba82ad068a) (w 0x2b9c2df85808827 0x28c22384491172 0x1cb440e8bc10156 0x1244553887d10ee))))))) (q (q (q (q (q (q (w 0x112626a81750de2 0x29ea4d6c6f10d99 0xdbc2e985d7107e 0x22e452c89f50b7e) (w 0x145c29e86cb19d2 0x34dc22489ad0a36 0xd1413882650922 0x13543788175055a)) (q (w 0x6ca224cd2f0826 0x225c26486190ba2 0x8b40cf80670102 0x1c9416e8133056e) (w 0x107c3f087df0f46 0x1bc432a86ab0a8a 0x22940c68c988267 0x1a7465384b3112a))) (q (q (w 0x172452444c98d36 0x95412b82a88a7b 0x4bc0d98231133a 0x174434e83df00b2) (w 0xadc44b8a590c32 0x146c39f87a505ba 0x131c26a84490266 0x99c13282710826)) (q (w 0x3ac4d4834504be 0x1244156810f0d56 0x4ce69781750de2 0x22ba118c2671065) (w 0x956287851708f2 0x12cc07080b10d9a 0xab407583a7005e 0x95e0ba86f10922)))) (q (q (q (w 0x1f7c3b58ad90e49 0x2272209c41f0fc2 0x186616484498d3e 0x1e8e1f483e7044e) (w 0x74463b81d312f5 0x30c405580a303ea 0x1e8c2098a570052 0x195407585730992)) (q (w 0x95c3d7878b154e 0x1eb4485875b0efe 0x145c28785471626 0x124437881750a82) (w 0x34bc15681330f62 0xf8c1f38b568f47 0x16cc4b288bc912b 0xa461881ff0162))) (q (q (w 0x33a445c88950826 0x22a455386550f46 0x242c3ad877f04ae 0x143c2a38b130f5a) (w 0x5d42a08517115e 0x4cc3d884910de2 0x22e23d1cd2f055a 0x13242098ce9112a)) (q (w 0x145c3d1826704e2 0x2c4c2a085470a1e 0x1244553865501d6 0x1d6c12b81750de2) (w 0x4cc3d6890b0f62 0x1a7465347a39a5e 0x14f445e48a58d36 0x1b2c4fa86270a7b))))) (q (q (q (q (w 0x259628b88af0de2 0x22a437889f58d9a 0x22f450d85a494af 0x7d42d685b303a2) (w 0x295c138802903fe 0x1e8c26a88a51172 0x1d6c3bf82571152 0x4cc3d687b11216)) (q (w 0x4ce69786f1055a 0x38405882551359 0x3ac1d3802f0966 0x2034485872d0922) (w 0x5d415681331032 0x259449442559a5e 0x16cc31d42578de2 0x113422586cb0882))) (q (q (w 0x211c67488b906ea 0x146c28b80630992 0x95c1e986cd0a1e 0x5d432a849101d6) (w 0x95e45486f11a5e 0x22a412b84d513e9 0x99c132827104aa 0x1edc467881d068a)) (q (w 0x203440c880f1216 0x5d437882ad0266 0x2af407141339a5e 0x10c0378209040a) (w 0x13da021c2270442 0x348a12ac6210d36 0x242c58985470836 0x20546988aa70f5a)))) (q (q (q (w 0x1bc424881750f6a 0x2a64164804284af 0x1a7c360889d0bca 0x2a9c6988257098e) (w 0x242c3c5875b102a 0x1eb43d787b10f6a 0x5d424886f1068a 0x95444b82ad04de)) (q (w 0x34bc0998713117e 0x4ce1d584128087 0x34bc3788a8d0891 0x4ca12bc043111e) (w 0x2c4c2a380791002 0x205422680e3154e 0x1ec43da88cf0eb6 0x124437882570f5e))) (q (q (w 0x136469780a902ea 0x4ce32a8043111e 0x107c3ef82650e49 0x151c69388010756) (w 0xd14071844d1626 0x1edc39688cf102a 0x4cc43e887710f6 0x5d424886f10caa)) (q (w 0x223c26c8d2f0152 0x9cc1a241338086 0xf4e0ba86f104af 0x34c4365807916f1) (w 0x38c5538b130a8e 0x1ec43da875b102a 0x5d424886f107a6 0x223c26c8d2f0152)))))) (q (q (q (q (q (w 0x10e09988bf0086 0x10c43e87b704ad 0x5d43788133117e 0x2a6420940439a5e) (w 0x151c1f680450756 0x11340718aa71626 0x233c3ad88150246 0x1ec43da890b0ece)) (q (w 0xb5461387ad0f5e 0x34bc156804280f3 0x4ce18184488087 0x3c02640438086) (w 0x106c4e1834484af 0x1bc403c427584ea 0x136405481750922 0xbd444b8bc300f3))) (q (q (w 0x34bc15682f7111e 0x1ffc29040438086 0x10e02188b287a7 0x7d220dcc030689) (w 0x2b5454c444181a6 0x9d448588e10a26 0x135c3d687af1252 0x124413988c31212)) (q (w 0x2aba13ac6f102ea 0x1cb440f80e103e6 0x7ce356887110d6 0x13262e985fd14b1) (w 0x2ec68188b903e6 0x124437880a3171a 0x146c132827102ea 0x151a0f9c68f09ae)))) (q (q (q (w 0x251c1ba880f0826 0x144c2488b05185a 0x132426b86cd0a36 0xb1c0f98d031172) (w 0x1cec3658bc51352 0x1b3428d873f0ea6 0x5d4484826504e2 0x1cfc3d282dd0de2)) (q (w 0x9c44d486cd0a36 0xadc378890904ca 0xf9c5ba88b883e7 0x1ab458985471a06) (w 0x2a9c46184d70d1e 0x21dc43d88e1102a 0xb1c0ba849103e6 0x242413282711352))) (q (q (w 0xb3444e41f38de2 0x9d44d481f31186 0x18ec0e986d683e7 0x211c564823f03ee) (w 0x1f6c56e825f0b5a 0xf9c338866b07ae 0x189c2e985e50812 0x1b2c3568a470a8e)) (q (w 0x230c45f84d70d1e 0x23843bf8815154e 0x1ec43da890b119e 0x12440f987ad0f5e) (w 0x7ce13a86f102ea 0x7cc26c8d1b1185 0x23a20f9c6f102ea 0x221c0f988c305ae))))) (q (q (q (q (w 0x7ce07580430e22 0x21bc36388151721 0x17cc2de86ad17ba 0x9d634784d70de2) (w 0x1a3c2fe88951409 0xdbc69486ac85bb 0x248c20f85ed07af 0x135c553854705ba)) (q (w 0xb7639387e50d1e 0x17f42f68a9d1245 0x238452386ad01fe 0xb74406880f119e) (w 0x135c248873b0ebe 0x31410940ff8d1e 0x347c0838963058a 0xcbc13a80ff00da))) (q (q (w 0xc1418382fd0de2 0xb8c4e588b902ea 0x3fe181889d111e 0x2e745c1827305b9) (w 0x21c443787b7102a 0x272c45c80ff0d62 0x223c44b889d05c6 0xc0c46184d70d1e)) (q (w 0x5d42488305060e 0xb7400140ff8de2 0x2c444d987bd0ea2 0x2cb45c18903166e) (w 0x1ebc3ac880f0fd6 0xb644ff8b0110d6 0x3fc05488c30d1e 0x5d42488305060e)))) (q (q (q (w 0xb5c57f40038de2 0x99c46184d70d1e 0x221c00181750de2 0xe075804303e6) (w 0x34ba021c9270d59 0xab444340ff855a 0xe07f800283e7 0x34ca07fc0c708f1)) (q (w 0x10c36542138156 0x19cc33a86270bca 0xcac21f80028087 0x1b0c69740038d86) (w 0x29cc00142c58656 0x7bc61480e085bb 0x1fac3eb8b9d148e 0x21c443587b70e5a))) (q (q (w 0x1a3c3788c190d62 0xaac248817509ae 0xa6a0f7c307060a 0xc0dc81ef058e) (w 0x216a0f7c2c505ba 0x7bc15588e9058e 0x7be00182dd058a 0x6e446182e50535)) (q (w 0xc0c44e800303de 0xe42d800285bb 0xbdc44b8079111d 0x7cc461800305ea) (w 0x7bc361832b01d6 0x106a001c2c505ba 0x22ca03cc0a30166 0x32ac04f40b38006)))))))) (q (q (q (q (q (q (q (w 0x71c2c641ef820e 0xb760b8873a858b 0x225a197cc5303e5 0xc0c44e841385c2) (w 0x2b8c108432f865e 0x7045798aaf0442 0x135615582988993 0x16f44548c13117d)) (q (w 0x11426485ad0b7e 0x6445c878f0bfe 0x6c400581cd0042 0x132615282a3017a) (w 0x144e2b485b314e9 0x207c26446218bfe 0x1ac4438886b0f22 0x2274171888f09ca))) (q (q (w 0xc0c17e82ab0166 0xcb41998307060a 0x7cc19784d50d1e 0x24f2196c1f318a6) (w 0x2222197c1c10bee 0x314a199c88318a2 0xc0c15583331986 0x18bc5f2432d865a)) (q (w 0x16bc5eb43338bf6 0x121463844c98c5e 0x1ac22d7c4351462 0x12143a64711899e) (w 0x1c7c447474d886a 0xb6447b471f912e 0xb5c0a747a38d1e 0x22e23ffc71f0f4b)))) (q (q (q (w 0x1abc435881f136e 0x127c51b48838d1e 0x78c13e88af1113 0x22e42b4836f0b02) (w 0x242c40f86cd0a1e 0x1a3c432886b11ba 0x22562ca83a70746 0x2804005803d1441)) (q (w 0x2f2417981c9038a 0x23de44788970316 0x2f4447b89b116cd 0x2cc1d388950f46) (w 0x225645c868f0556 0x28dc59883951341 0x28c445749278186 0xd0c1ca816b146e))) (q (q (w 0xdd40f181ed0b3a 0x143c2b4857b0afa 0x7b60b58c4a83c7 0x78c0f685fd1461) (w 0x33ba0f1c68f05b2 0x2f2407681c9038a 0x78c44781c58316 0x225c2548927115e)) (q (w 0x143c31a86211152 0x207c36686cb17b2 0x21ac46e890b0f6e 0xaac059886510e2) (w 0x7120f1c5690d1e 0x22a444b888f0952 0x78c3d18bd1038b 0x22e415580b3112a))))) (q (q (q (q (w 0x16ba0f1c8b90b66 0x1a3c16c84e503da 0x734036803c8c43 0xd0c14c80e902f2) (w 0x223c16b82670316 0x11c405886210e3e 0x10d424283970a3e 0x143c31a8889115e)) (q (w 0x1fac36686cb17b2 0x21ac3d3890b0f6e 0x2cc29d886510e2 0xcb40f981e30556) (w 0x5e62ca83a70746 0x19c46a81df0541 0x73405e80e9007a 0x62c14c8901038e))) (q (q (w 0x5e43d18889911e 0x2cc361832b074e 0x7cc0f185950556 0x33d414c4179865a) (w 0x1edc1a1815b112b 0xb5c05984a910e2 0x22a45b4889704ce 0x223c0c5889491ab)) (q (w 0x22a425488d50f46 0x78c15581790166 0x9f20bcc32d03e6 0x127c457839703d6) (w 0x2adc51b41e38902 0x1f2c0f18c0f115e 0x206c41188dd1216 0x15a41b781c10b02)))) (q (q (q (w 0x2cc21f8ce91172 0x16e42ca83a70746 0x7ae15589a3112e 0xb44b787c900fd) (w 0x3094023840f06d6 0x1d4c3a8876b0e7e 0x147c05c86350e9e 0x11c43658bd90a3a)) (q (w 0x10d43d3890b1256 0xa82023c397090a 0x19c03281d10652 0x3a4011803d03f2) (w 0x1dec3d6834302b6 0x24405e80470656 0xa640dc8901039a 0x16e41d386c318a2))) (q (q (w 0x268c44b82d504ce 0x1fe4578c6f111e 0x1fc05cc49f19e5 0xaac05988c303d6) (w 0x7ae0bc81f3065a 0xa843a9c1d103f1 0xf1c06081590046 0x160427783690a72)) (q (w 0x20741a1815b12ae 0x21f443b87b70f06 0x12a4361850f0d9a 0xa8a44ac42b0e12) (w 0x1914338824f04a2 0x13bc47a83df0c12 0x1c242ae856509fe 0x33cc1d28894924f)))))) (q (q (q (q (q (w 0xcbc45f842b124e 0x22e42b485b30382 0xb54254859519d2 0x225c1338c6f111e) (w 0x2502197c2ab1346 0x2f45f580ed0072 0x22a425482991202 0x230c45482ab065e)) (q (w 0xe43228284865f 0x23b41e686750cd6 0x184421585cb04a6 0xcba142c4a90e12) (w 0x2cc21f817903d6 0x31020bcc1f3065a 0x1a3c1b785f311a6 0x18ac31985ae83d7))) (q (q (w 0x1fac36686cb03da 0x21c4435890b0f6e 0x1a3c27287a310ca 0x139457b87a2865f) (w 0x70466e45af8d1e 0x2c32322cbd10bfe 0x16bc4d888f7098e 0x1a3c1d38435090a)) (q (w 0x234e24f8cea912b 0x16fc3228895115e 0x1a3c05988b906de 0x162c3318042912b) (w 0x16bc45f83690b8a 0x21c44784e5065e 0x1ac0748bd50112 0x24fc0ee88f50652)))) (q (q (q (w 0x240405e8b31054a 0x10d42428b250532 0x1b0c19588af0742 0x234c34783a70166) (w 0x10e0598895117a 0xd0c228811b0895 0x209441187b711d6 0x24fc0ee83288237)) (q (w 0x2942688ae6865f 0x160452e844b015a 0x28c2331c5bf06de 0x1b2c36681ed048a) (w 0x1e6448587b70572 0x227433187e70fe2 0x1614343860118a2 0x121408d858115e6))) (q (q (w 0x16fc1b788af086a 0x99c637888f05aa 0x234c4d188970382 0x10fc45c88c319d2) (w 0xa9208dc0430166 0x240405e8b31065e 0x230c628829903db 0xcac021811b117a)) (q (w 0xaac021c3a70d86 0x3cc0608cb48237 0xcbe25488f501da 0x1b341a1851f176d) (w 0x2194438890b0f6e 0x2f44133878f021e 0x2f4610889705f6 0x77415182a70642))))) (q (q (q (q (w 0x22e4454832f046e 0x14ec14c8c53164a 0x2cc457832b0d56 0x5e408d82ab117a) (w 0x2cc05c832d03e6 0xaea190c1f30556 0x444024871d051a 0x1e441a18227184a)) (q (w 0x198e16a87b70f42 0x17dc2fa8a4d0e75 0x7042d685c9117e 0x147428f85a50f43) (w 0x242c3c5881d0d9a 0x56c1a187ad0f5e 0x2cc254803701e6 0x1e2c3d0489584ce))) (q (q (w 0x11d43d7851d0a3e 0x56c3fd88250686 0xf042fb80f30cc6 0x2b7c2d588bf072a) (w 0x225400581a115c2 0xa9c12e80b1017a 0x227411b81dd0546 0x3144197888f058e)) (q (w 0x99c0e08c6f18a6 0x230c25489a3112e 0x22bc21a88b91152 0x46c15580b3117a) (w 0x5e4059832111a6 0x2402190c32d03e6 0xcbc14c81dd18aa 0x198e45e88a908eb)))) (q (q (q (w 0x46c15580b30642 0x46e19681f302f2 0x16ba0bcc26f16a1 0x1602190c435090a) (w 0x336a10dc9b70436 0x23743e581e3181e 0xdbc2c0881b1046 0x16cc2b4843f19d2)) (q (w 0x268c44b88b90382 0x31e44bb41e38556 0x1e8634e85388b5f 0x249c679832f00d2) (w 0x78c45484a90856 0x78e45e82ab0d86 0xf4338855901d1 0x77c033824f04b6))) (q (q (w 0x234e05e8b30912b 0x2254033803d17d5 0x71c30888d303be 0x225605e8299039a) (w 0x12a41428cf30749 0xa1614c8901112a 0x78e15586c303c6 0x10c435e87a10ac5)) (q (w 0x6407480c100d6 0x7740ed88f5039e 0x127c4d182990b5e 0xca432485aa8d7b) (w 0x1af43d0c2a317da 0x16bc172849f0742 0x6407946bd874e 0x7740ed88f5039e))))))) (q (q (q (q (q (q (w 0x33ac1d087a111db 0xa6417283a70d7a 0x19ca35ec9a30b5e 0x23b432482a304a2) (w 0x12a42e4842b065e 0xa644d186bd1152 0x94423a81ec84a3 0x1b0c0f181ed8532)) (q (w 0x221c2d782e50556 0x1b94059832b117e 0x46c37786eb1186 0x207410d82b88237) (w 0x78e1b785690f36 0x23020f5c5bb03d5 0x27a10dc6eb0dde 0x46a128c0c5020a))) (q (q (w 0x9cc532411b855a 0x1af647187a288eb 0x319a3cdc2d91206 0x15a462c47a185ae) (w 0x24ae0b383e491eb 0xae0b8802b13f1 0xa5a264cb250991 0x4e4672494785c2)) (q (w 0x1fe209ccae50682 0x259627889578a02 0x794221844701c5 0x2ae20f2c57b0d5a) (w 0x362221c029005e 0x1ec43ad877f157e 0x111e0b887d70052 0x2c5a4b7c02f03f9)))) (q (q (q (w 0x7f43308031075a 0x1fac40f87970022 0x21c4435886d0f06 0x462f9868f0d5a) (w 0xeb608389650255 0x35c06a88010885 0x35442f81fc81ab 0xc142de8aaf13ca)) (q (w 0x207c3f58783060e 0x1edc1a387d710d6 0x9cc34786af10e2 0x10e422940d78be6) (w 0x13841ba8b8d0e32 0x198401484430e76 0x1e5c56481fd155e 0x21b43c187eb103e))) (q (q (w 0x16f4347887110d6 0x18c01480d88887 0x2c43b98777171a 0x74455782a903ae) (w 0x21ac221872d103e 0x1dde2de868f10e2 0x20fa42fc9b5168d 0xd141d88a3102c2)) (q (w 0x242c3db87c90d9a 0x20fe432887110d6 0x248c38e816100f1 0x20fc35684cf0faa) (w 0x213c0de840d0832 0x124c017836f10be 0x18cc315868f0236 0x1e613985bd11f6))))) (q (q (q (q (w 0x5c406a8ba903f9 0xd14557866102c2 0x1e0c3f5881f0f2e 0x21c4435886d0f6e) (w 0x9cc08d80b30a76 0x2b0c20e41bd8b7a 0x1f6c3b587790fc2 0x46c059853b00f2)) (q (w 0x1ab42678ad50c56 0x1dfc47d8633037a 0x20745578c450f62 0x1e5c330868f0f5e) (w 0x1e613985bd0f66 0x6f468984cf0d59 0xd14319816102e2 0x35433041bd91f6))) (q (q (w 0x1e0c3f5879703fa 0x1de6438886b10da 0x242c3db81390d99 0x2c4241fc86510e2) (w 0x213e0b384e51a6a 0x2b3a42fcac71581 0x1bac42748fb82c2 0x2ebc632484f8926)) (q (w 0x2a8c57283b50d62 0x1eb43e288650fae 0x2e3a4b2c02f0dd6 0x1f5c563873b145a) (w 0x26863db872d0f06 0x7ea4d6c1c30e39 0x1cec3a081a70356 0x1edc3c187d715ca)))) (q (q (q (w 0xec423386cc834f 0x2b120d5c7cf10fa 0x1c6c3c382bd048a 0xcc04747418e3a) (w 0x24dc59186ae8067 0x1e1e34787f110e2 0x2a324d9c4d108a5 0x10824dacb111332)) (q (w 0x2e3430081710fc2 0x16141da833d152a 0x20743e587b11506 0x1df43c0877f119e) (w 0x99c0e088330ef6 0x124c08d80b30a76 0xc0c1b785bf005e 0xc4398841c8b0b))) (q (q (w 0x7fc330804907d2 0x1dfc3cb8a4d044e 0x1ebc3d887b30f16 0x1bbc2de85f710b2) (w 0x1cc60e082670606 0x1e06530890713b5 0x132216ec16105b9 0x221c15888b904e6)) (q (w 0x9cc5eb44c9917e 0x132446149078c5e 0x241e48388b88993 0x207447081e51495) (w 0x215442688dd0e5a 0x196c49e83311096 0x1a3c08d8273151e 0x22e42f985690c5e)))))) (q (q (q (q (w 0x7962ca88b5120e 0x1a3c27085fd0d59 0x230c0f288be916b 0x5420f2c21b0992) (w 0x313c44e4151859a 0x2e2c35844c9912e 0x1322483c68f0fae 0x46c2db87a102a2)) (q (w 0x230c45f862f0d1e 0x1cbc008415183ca 0x342c53f81d109ca 0xbf4183807b0546) (w 0xac43db833f068e 0x1abc4f2863310e2 0x221c139868f17ae 0x310c44389b10b7a))) (q (q (w 0x46c059853b1172 0x240414c40118436 0xbf415882a5017a 0x23843d187fe80f7) (w 0x1a3c08d833f0f5e 0x1ffe16684c883cb 0x1ec0f2893d85ae 0x86c1398011110e)) (q (w 0x1645f98d1e8023 0x1a9c35683df098e 0xcc435488970eee 0xc1c06b889d05ae) (w 0x1a3c17e8303060a 0x35e3cd888f04e6 0x16f406b80790379 0x2cc29d88b91886)))) (q (q (w 0x9cc347821b0236 0x35456381d680f3 0x17ec3478b0b0ef2 0x21ac3f588710f06) (w 0x22bc2438a80837b 0x1b1c5bc8a53086e 0x16b420e865d0c4e 0xf843fc41d78b82)) (q (w 0x1dd43f281bd03ae 0x1f5c1a38a7f0e4e 0x21c443687b70f2e 0x1e942fd86a910ca) (w 0xc1c44e84c905ae 0x9cc3478303060a 0x1bd917a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8264713367052251471937),(2,32038231518424479794610180),(8,5111761469727084919636446730002456),(13,1026937276964839561),(21,21269432965362668307553994996195704849),(25,62870636594534725597626501),(33,30575347428673461588083556457957040190),(35,20740672146228243827163108980521145001205009218079932316581906),(38,22971287808256118655918084),(43,8117414164280441520261),(45,108312365498509),(46,56825859922511189674950788),(49,222654191878160),(58,29015916919841163728584713),(60,343044507320883382833113865274224292667417),(61,15369183295),(63,189337996221910348449361677871556161596236116053704728),(66,972878684850667657),(77,130869245464505973024653331),(78,117658147291287),(87,3099206142165107490820),(89,1008876143438897217),(92,123709488038041),(106,6896256975421772983689383793336329),(107,11693429366127291036861467339546373654441793880089),(114,119307817427097),(115,32038231518424479794708496),(117,1144037463540572278),(120,7969961814928219381896),(127,122060287959187),(141,572022029566877753),(147,106114550341789),(153,139096744271935),(154,106390194929469984315006999),(156,435582699882837524752777467112900486463512),(158,3166831054731319291781066349023288816226664452),(160,846786653651262990050518360095),(163,2687555615682289229251340577479976733759438981),(167,114852675792886373921816621),(168,76171181644899049366265921),(174,703177749821822150881258446868),(178,84628054252198538839752721),(182,1062181872851422762905601449992),(188,911162558709727164258098618413),(190,1085496718383702182),(198,132506655170733),(209,886400735277397600362400358435),(211,39553315480840989862055416990659381419710032789512),(213,4817135208558366134001906523601902014895939592),(215,124825206662251983023669283),(217,584378427639960483573290868876),(218,128655344099495),(222,2553609570907649884290408960221991976193949721),(226,8301863579618206122012),(241,4649863282193939523939907038285707392359743533),(245,316950433158339378490752073764),(246,42540448223627141639652886573101809817),(247,554663635604325671608704499859),(249,10201079865),(262,119686976898087566174306320),(263,309054070091599432097617795501069758745754391713890320),(265,84628054382817771910275077),(269,1135039056150782017),(278,66498742336049359281455228),(280,89464237222583958942097416),(281,115457138711701986201788447),(286,8032705751522923705994622194294816),(287,10920972448373055807524),(291,402911604345648235855822991653678539350044),(294,124825649438156246720266278),(296,10671595667),(297,633902075796053851399440351440),(298,1153060605445644445),(299,22971287808256118655918089),(300,1035932928528556182),(314,21104030014090973775643334008560287769),(315,106114751766686),(316,132503030833310),(318,108203214751036999385817126),(322,42540448223627141602777430966536700057),(324,38690312209628994250457136),(327,1787960941326123026),(330,12953551012),(352,11584834533905108590618),(354,129757943210147),(366,1765446791144415257),(391,4648863265240255807504),(393,106115691405456),(394,139102718173341),(400,316950432199036622466412191773),(406,316951037805644557952609624088),(407,1013420429426409625),(409,2576175539736601690325920241811501),(450,118761551634565),(468,479174399717941774146602776945495844134981),(470,8301881612714319782035),(471,812122821726079750340384202820),(479,1049460773398061206),(489,29017724957496353558347792),(491,21270183520993844263258407574474137636),(498,316950432125159568130907045917),(501,102762974708232082422341652),(505,128452353245149422426816524),(508,9445818464106941358256),(521,12685107244),(525,21269432945554720837013209443140288532),(532,9445818464105129156753),(544,732877429989478315204108558359),(545,285109740804462941767813751874272714463133039499395097),(547,31571761305832194825069034647165501457),(548,2072634),(550,12544200349672429617172),(554,123706736386205),(570,316951037621258182008739692600),(597,76473450461726245536760008),(605,15237433993832704917530),(612,15368405036),(614,871548477969045275582340005917),(618,1343545),(628,32040076413534074370097180),(629,462804624399432962835866693401405840130068),(633,139102919499972),(635,139103926198429),(642,139103926198485),(644,121504357056540),(645,1135036313546424476),(646,9298154428528259072029),(649,13134604257418516668461),(670,1085498366510047334),(703,13134568226422339960868),(706,1416257952659959071288742270151591342702436377),(716,59485346408086460724119711791028879376),(724,1071984270166769703),(727,1153060609002840252),(749,1039903789139102205902267572269),(753,129203757678755),(755,107598678099292685909925924),(762,973128469445687188618243383332),(772,139104396091610),(775,1058471819668201636),(779,314470925933212749247818432560),(780,139092583489581),(784,254447436486730774978954851965832565733253512977301533),(790,2292187135104995111894308496736260),(792,1062976521022054601),(802,316950433269033362527649013805),(811,109962236919945),(817,8449622196840471248968),(837,15532689998597723930674),(859,21270183520995355678841388287092293680),(861,102762974748767778006278164),(862,11843386224799017082909),(863,1581244),(871,14093889002892973367390),(875,224852409729028),(894,2072769),(904,114852675792886372445626428),(906,213857293451268),(907,106115422945444),(908,216056316706820),(909,27202085455049552476389380),(910,218255339962372),(911,10268016668),(912,220459195646028),(913,217706389553168),(914,213858098855952),(915,224853215133712),(916,103670111835338168452448288),(917,3514653),(918,3547417),(919,3252489),(920,1416251144519993570062529926945522509093773336),(922,3219725),(923,3166831054731258442075770483596567635896172548),(924,129660245848911147956273160),(925,215507366297616),(926,2072640),(927,220455168622608),(928,3501368096495293340445253474417172755804995588),(929,12348547111),(930,15827729804191410569242),(931,15385080012813586153514),(932,15680227917992938979370),(933,15938482335024872701994),(934,103367511472574634396393545),(936,3252503),(937,10921224649951651594248),(938,3350807),(941,3449113),(942,15906545869),(943,3219739),(944,8892235962171398496401),(945,3350811),(947,3416349),(949,216061149134924),(950,3547421),(951,106115624018070),(952,15237506060223909740586),(954,3252519),(956,285109740670651664264576157071867070903582082415706137),(959,3449129),(960,316951037621258201801626820670),(961,3547433),(962,3219755),(963,71783017858428732555353649383066509332),(964,132506520756425),(965,3416365),(966,2535558722512516134796365530431500),(967,38690238368583111913349132),(968,3547437),(969,126034870648899574532890659),(970,3481929),(971,3481969),(972,3383611),(973,38690238422640052477861913),(976,314474553190503139324715343917),(977,14020102025496744173597),(978,114852675792886373921857581),(979,3383639),(980,3350847),(981,4605264516049716458835140625186680922339164164),(987,3547457),(988,3187015),(990,3252549),(991,3187055),(992,3252551),(996,3449161),(997,3514697),(998,3514711),(1000,213862125879372),(1001,33854018603831622046941230),(1002,217710416576588),(1003,11806492703664571097105),(1004,124825944829288245168324658),(1005,224307486343244),(1006,72845197015620544632070284),(1012,2535519103596072255525511036608534),(1013,3449173),(1015,2596457946921479298736985873817625),(1017,2535588435190149101929435264057369),(1019,1148550411634417862),(1020,14631403707),(1022,121510330589341),(1023,1031393038507155500),(1024,12544182333624384331796),(1028,77077913344507014825640081),(1033,2892105),(1034,3514721),(1035,85838345315541998721253396),(1038,3416421),(1039,3449189),(1040,3121509),(1043,111527760786504077349240902),(1045,3449191),(1049,89464237222579010602901512),(1050,34155733455309678701953049),(1051,1080961229026328735),(1052,8560320691077555454084),(1053,107598567378293647781568557),(1055,518611597411600979501800882962004785201176),(1058,111225898279994892218925101),(1063,314474552046624838027663613977),(1064,102762089264516543759417349),(1065,146090526637718666236546646020),(1067,2596457949944826923993980736077874),(1068,96718788228421268221132845),(1069,1540133),(1070,1540160),(1071,732949363142068963267748151304),(1072,37783101264013717529911321),(1073,314466089639638481471925583901),(1075,37782916796574630708518941),(1076,33854018603831619093774352),(1081,3137857),(1082,107598567364772951415431204),(1089,564539348152533537305288843324),(1092,5152301560964900671205235913596956),(1093,869298644414054428),(1096,9297996777242667491372),(1098,42540427911503652425342423901114933395),(1100,6490995051168107917877686804348973),(1103,314474553190431056988847144989),(1106,139104396026057),(1114,14020102025497818079309),(1115,130307497607341),(1117,11611168925),(1123,1031445275444158665),(1124,871548476862213607912668135453),(1125,3911115109376611991556),(1126,262473817026242664836754456580),(1127,3416405),(1128,130868618329269356407947296),(1129,11141324947),(1130,4248603689543530716768548628489951450432544830),(1131,47189459978138878384724701075998933008),(1132,2629929),(1133,125355869642899),(1134,3383655),(1135,77380144799411771899379857),(1136,3416445),(1137,3121473),(1138,792320315380993947398562054173),(1139,115154906977544363202510880),(1140,309514329408709984077557989401),(1141,3514709),(1142,4685801187111497176856803295928473),(1143,15237542093418371104818),(1144,871548477895258300936769241117),(1145,77380144799411771899830473),(1146,38690238382117553852391469),(1147,68010194821536414091804700),(1148,792320313167227029267520135193),(1149,1783461189653897241),(1150,3449175),(1151,316951037510537197815897669702),(1152,15369281682),(1153,96718788444595699669245977),(1154,871548477969045276132096270368),(1155,4237577170420660694353110822929903036987064345),(1156,96718788372538105765691417),(1157,3383679),(1158,871548476862227118711416299549),(1159,9445732885816805687392),(1160,3121521),(1161,2596457949339663019897467078934560),(1162,2892097),(1163,21270183520993843931095401662654054432),(1164,139103322177749),(1165,123709555384477),(1166,14497259589),(1167,963871486468358290),(1168,32040076422541273759055902),(1169,3911115109377417396240),(1170,61147084234342491280401618561539637278),(1171,626470505961068951554523332761),(1172,2596462901704283071225881262800928),(1173,316950432125159568130907021337),(1174,119310501748822),(1175,19275996689211983664765799015047790604),(1176,119310501748820),(1177,16980123832),(1178,405371247342608407),(1179,102762974703728481855021076),(1180,16980353237),(1181,1153060609002741948),(1182,125902470520893),(1183,60453338465720667601051798),(1184,101165875511440),(1185,12819243169),(1186,17114325136),(1187,12550865069),(1188,1044961021927170212),(1189,871548476862218111511825719321),(1190,14020102025497817874477),(1191,1040450275608436886),(1192,140200081875097),(1193,5192853998051396058752934149816464),(1194,106115422945430),(1195,1013431426824495261),(1196,21270000932261458185364615987217014804),(1197,2072780),(1198,140200283406486),(1199,14093889002891899494462),(1200,9297996750854388424749),(1201,102814874517651),(1202,2525647695448725769649350969946718110075597144104072839193),(1203,1062977070777934025),(1204,12581255987749479874652),(1205,1022595903215089097516572663890),(1206,14093889002891697963059),(1207,89464347903043452860153881),(1208,103367511432038939215175702),(1209,1144037465084444819),(1210,107598678090285486655184964),(1211,1153060609002799292),(1212,111225344855152483302383633),(1213,3172993119559591542788),(1214,131403519107230),(1215,132504104607902),(1216,990910679573176521),(1217,1085496718383685828),(1218,95667780509840),(1219,1013430327178879174),(1220,1085496718383702214),(1221,1053968221517553861),(1222,1139536614571835605),(1223,1040457422299799716),(1224,97318457319582),(1225,122607426191521),(1226,115154906977544363202510896),(1227,1040457422434017446),(1228,2629913),(1229,1044961021121560709),(1230,119859250946199),(1231,71334187369106840803901597),(1232,2654378067251765614602296817902705369820827230278778945540),(1233,16980050093),(1234,84628386370167902952431636),(1235,84627943648310134124519444),(1236,792320012116377258776055971865),(1237,118210252177561),(1238,1787984579886596114),(1239,126034354072504369630355461),(1240,1253437),(1241,841834288920517683645476216852),(1242,2596462891729759485067119229640729),(1244,2924841),(1245,2072702),(1246,118209849376915),(1247,871543943390394556651951104032),(1248,2596405940442917390593261083820040),(1250,9445818439364976771232),(1251,1085497268072390820),(1252,125907840041101),(1253,15369470125),(1254,2596405940442843603616966245613576),(1255,584378427639960483573223530636),(1256,27203635112165480195047428),(1257,185270796533776),(1258,71334187369105191335133341),(1259,1004422576154566802),(1260,13208440776058035019846),(1262,139103590645973),(1263,14020102025498623516732),(1264,125907034898605),(1265,9445881505702812704935),(1266,2596457949340253378764817100668976),(1267,108203214755541699262988323),(1268,316950432235930115561029345305),(1269,309517654213071936777011822612),(1270,102762974726248130400378900),(1271,309517654655852345188011106340),(1272,103068637437684032528384032),(1273,114852675792886373586313275),(1275,120960709206217),(1276,21269432945554116374103402128552935432),(1277,53175123796060015620786497750353346568),(1278,12550774948),(1279,114852675792886372848074781),(1281,115457101809206639528230974),(1283,103367511445551387431854150),(1284,1085498367583789222),(1285,1085497267937943748),(1286,911162558709718157058575507504),(1287,103367511405016791560798230),(1288,103370499912665271219429398),(1289,12953575568),(1290,8560284664479895593158),(1291,8412688192242479112357),(1292,995415928669397190),(1294,14094388937636990410870),(1295,77380144830936419401334960),(1296,828750302635253896),(1297,102762974726247580644352020),(1298,999917878961709203),(1299,1148541614467653782),(1300,633902378027427675967910707373),(1301,77380661380308376802107568),(1302,26295833830209098598187012),(1303,8032626523361516124686667017863184),(1304,38387305910397901178519568),(1305,1085495068914647213),(1306,9445818464106203160752),(1308,316950432383517580600399069204),(1309,968380035106193552),(1310,72846082666534654119772313),(1311,77380661380305079072645321),(1312,8301940157860208124054),(1313,118210252177555),(1314,1085498367584018630),(1315,102762974726248130400165907),(1316,1071984270166909129),(1318,90673421238057828436123665),(1319,89464347826472362784792581),(1320,124825391170226766032961571),(1321,1071983719336517737),(1322,89464679944436779632066585),(1325,9445872508950931800237),(1327,3763460089245669244944),(1329,9445746397716004733009),(1331,139103322169557),(1332,9372026982013452738758),(1333,95668317429913),(1334,102762974748764479068282905),(1335,14093884491596093202491),(1336,1080995318115123374),(1338,107598678076773038304280621),(1339,14093884482798926438459),(1340,49851485795126144171606686325478227984),(1342,33853834064321745101848592),(1343,1783495275789672464),(1344,8377209640306557322774308088111186),(1346,12751003671),(1347,3345258796717459880927393157022775789674954756),(1348,94902890714777103984992275),(1349,115457138711701987275530287),(1350,792320315454636805206386647065),(1352,141304223744096),(1353,38690238368603455361720380),(1355,262470491963612783758809481232),(1357,17047404663),(1359,7707632599820350360592532994506768),(1360,96718788228420168709505071),(1361,792320313167218022068265410585),(1362,8377477000597060416286307802914836),(1364,96718788507646094385545261),(1365,1324114368627269669),(1366,10330573033780363296785),(1367,13134604257418583777315),(1368,139104127590618),(1369,89464347826476211075424264),(1370,72846488485888830138253452),(1373,4103511359879034376755541690397597659153285136),(1375,89467520882635719351394312),(1379,10920940896786848178184),(1380,89464348029144242426421253),(1381,7261909810680061145035885890830374),(1382,49187115389179560011793236223382986760),(1384,1153054008711544992),(1385,1062976521022021796),(1387,52174409840056924993158278359130800151),(1389,102762974726249779869425732),(1391,130857454854307),(1392,1085498367583789219),(1394,96718788507646094452654127),(1395,3726688208735562776580),(1396,12752191527),(1397,59489889687644719326815724927050891286),(1398,14020102025496744124445),(1399,126034870648897925466775571),(1400,77380144848958513820860591),(1401,13134604256868827963437),(1402,2535588435190149101929435264032793),(1404,14056833363716612849684),(1405,262470490856745080694176350221),(1406,37783101282034713109159961),(1408,15385147560759206092860),(1409,3121481),(1411,11611177117),(1412,1040450275608436883),(1413,316950433269073896574368055341),(1414,2596457949339478525431283525910588),(1415,38690238323562511285649468),(1416,10330559527382212124697),(1418,2535568626940742411795582427889724),(1420,13134644787616005505069),(1421,9445818439364708245664),(1422,316950432235930107864447950873),(1423,14093889002892771991639),(1424,38690238382116454139396141),(1426,1507389),(1427,115154907193743536816980016),(1428,2596457949340253387774216989278256),(1429,8117414166479666126993),(1430,980545229902528823814559039517),(1431,3911101602428839280644),(1432,11141324950),(1433,1148544910921769104),(1434,127006546272400),(1435,84628054252200188375670789),(1436,14497259725),(1437,72846340934460285912645768),(1438,102763085514803911516725273),(1439,11843386224801097809980),(1440,3023169),(1441,792320314347832162433349648415),(1442,9887797121270665052173),(1443,10920981438530484207641),(1444,89765140462371964467937312),(1445,107900798693559874546335769),(1446,2393611563733162676467502080901140),(1447,316951037510582242059179712585),(1448,911162558709727164258098479149),(1449,886400735498763035597200875593),(1450,71335183677954199131848869),(1451,8539181677871191242982996369244196),(1452,7969880750134456926341),(1453,103367511432038939215175750),(1454,871548477452536443167740338208),(1455,1148550411634393254),(1456,127006345027734),(1457,792320315380849830560816037933),(1458,12550774930),(1461,846789374619841371450957799494),(1462,38387564205356125449101359),(1463,10921215647701877137433),(1464,871548477895258300936769216537),(1465,21269432945554720984623190829835665416),(1467,21104030026469165131906984044103401497),(1468,38387564236874176417480720),(1469,114852675792886373922201660),(1470,38387305887873854989656080),(1471,114852638899398226503106620),(1472,32040113316027771239383056),(1473,96718788372538105631539217),(1474,980563363789814064093558743100),(1475,114852675792886372848328764),(1476,3121449),(1478,1769961385082691605),(1481,2810177),(1482,127558718357541),(1483,948300457066335173413345624089),(1484,314470321470415540719135735824),(1485,15385161086951720919100),(1486,792319407653467450361688490009),(1487,114852675792886373519163437),(1488,14056995514745889865790),(1489,7261949424761281356692738523340838),(1490,1085496718316462281),(1491,1139543212379906244),(1492,3763342978062366261264),(1493,58492968715569064226871214046093844549),(1494,114852675792886372445421597),(1495,14020102025498220863548),(1496,94902964501753399024525338),(1497,12953551001),(1498,84628386370167903153758228),(1500,2596457949339663019895266176401437),(1501,841837009925958029092501790740),(1502,127005942374550),(1503,1071983719471456422),(1504,10330613570577740537876),(1505,139100905529407),(1507,869295894830407824),(1509,12550774947),(1510,9445602263834016809136),(1511,1581213),(1512,14020102025497817915437),(1513,316950432235930115561096454169),(1514,12550865053),(1516,14093889002892301967407),(1517,13614273655877214765148),(1519,2596457946921811353640012016230425),(1520,1026939476592099460),(1521,128657693253789),(1522,2576175539736601717350269737992240),(1523,309519165960682791220285775897),(1524,309517654065493480586231390233),(1525,972878684850643080),(1526,12349391007),(1527,32040260867454665727688722),(1528,119697676243873786114089020),(1529,8117409660680814092428),(1530,871548476862218111511356252177),(1531,122060220711059),(1532,972878684850643088),(1533,1022576859829475533255791304749),(1534,15975497418159247638564),(1535,106115422945446),(1536,841834289289466077568756686868),(1538,13171538282360964087868),(1539,114852565058374337016070204),(1540,125908578640073),(1541,109961968427140),(1542,15975348772983265345572),(1544,1144036915731415198),(1546,114852675792886372848066589),(1547,14020102025498287898709),(1548,4686035998007800537148),(1549,2089164),(1550,132507057733676),(1551,130570924962581558820773956),(1552,11611185298),(1553,316950432199036622465875025940),(1555,792320314347832162433081122845),(1556,3173047162755119988752),(1557,1252047977422446613),(1558,15385161086952794718293),(1559,2535558722513401704633035999641645),(1561,14093889002893308837935),(1562,14094172730220193169502),(1563,15369347229),(1564,1035949974515941526),(1565,71334187369106840803950749),(1566,141295700803680),(1567,14020102025499026227260),(1569,138554573095021),(1570,13134644792563807723525),(1571,316950432715455378489612828717),(1572,21270183501183478498270957802543751200),(1574,792319407653467450361688465433),(1575,15369461933),(1577,1540249),(1578,101166211080339),(1579,1343641),(1580,38690238382116454139437101),(1581,103368729025237493704482886),(1582,2596457948433116220129686395174985),(1583,3346914528687052334258378611359752),(1584,7121298999746992775321),(1585,96718788498665283812302873),(1588,2596457946921626782606587886698528),(1589,1026932878649893029),(1590,792320314938272089629398597649),(1591,16979828889),(1593,3006801),(1594,1787976333079535634),(1595,747653619948109896),(1597,1153060607928795309),(1598,1603346895869878317),(1599,107598678099293235464388644),(1600,8892371096552458608841),(1601,9372085532107143438534),(1602,1671355),(1603,125908377182395),(1604,972894631258988677),(1605,1144037465151692947),(1606,37783322697008994323177545),(1607,1148550411701772454),(1608,792315780876008606474164346905),(1609,1026939476592099493),(1610,101159297933335),(1611,720662262377971805),(1613,77380661380311127124738249),(1614,1040449174016123032),(1615,77380144848956864553296030),(1616,77380661380311127124877513),(1617,1148550412171428044),(1618,633898146455031147735266369681),(1619,1085496168426455241),(1620,114852675792886373586575437),(1622,15436791927),(1623,131950053400673),(1624,131950053400641),(1625,968378385838653572),(1626,905319193217540233),(1627,106692426240240859199438880),(1628,127558852591779),(1629,1148546563209601221),(1630,1053966022695665877),(1631,77380144857966264442298513),(1632,6789108968389319205000),(1634,9335092958719668461732),(1635,132507057823962),(1636,106114550341785),(1637,4787228079226556281432398798012556),(1638,1040435979876450436),(1639,77380144848956864553558161),(1640,8117490733720645378193),(1641,8560226109437932511365),(1642,2576175540642705673637249776287769),(1643,63473233261631437767684383914425270348),(1644,11693429348432275609413853865346522231805802119204),(1647,16980074649),(1648,7379557918178389729430),(1649,316950433269001833483308900381),(1651,15301664867),(1652,15302557813),(1653,14497276057),(1654,11621980254971298988082),(1655,89070710743172),(1656,118759605084310),(1657,118761685713049),(1659,85770296107069),(1661,1603350193733673005),(1662,1603406820058914861),(1663,972894628574675090),(1664,15369469996),(1666,15369470098),(1667,107598678058756990325923845),(1668,1044962120431427623),(1670,96718788498638895332130861),(1671,13422633063),(1672,15436677225),(1674,130870942902752169517580333),(1675,1026932878649893005),(1676,125908847075515),(1678,1031427681311498390),(1679,80272737968189),(1680,871543943390394555002683662368),(1681,63473233261631437804505800172007309328),(1682,8707908163812029923461),(1685,1144037465621479585),(1686,115457138711690438980821023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2465525,get4 s2465525 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2465525 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75e68687ff067d 0x1e940f2cc37112d 0x6f40eb87af11c2 0x46c059853b111e) (w 0x75e3cd82730d1e 0x1e2198ca8501c1 0x440a8821b03ae 0x1e92008c8c3117e)) (q (w 0xb5c03cc26f132a 0x59c05480dc82a3 0x86e5e18c5283af 0x221a3bbc16b068d) (w 0x1aa3d2c0110436 0xac44d147ff8192 0x337c0084995912e 0x114e34284529347))) (q (q (w 0x223a4d1c9a3110d 0x171c1d049b798de 0x276e1ff8d169387 0x2f424fac6e912bd) (w 0xbcc02b4a018dd6 0x28163818ca080af 0x9f250dc2b117d5 0x1a5c3a6427d8d2e)) (q (w 0x28de37c8c6c8e9b 0x27fa525c69516d5 0x1a4468349ff8dd2 0x218e181886294af) (w 0x952472c6f711c9 0x1c242d7425585f2 0xb9e17383ac85f3 0x311a1d6c5b716d9)))) (q (q (q (w 0x55449f45af8dd6 0x296637b8ce2927f 0x2d5a037c06f04ad 0x1bac49542578d22) (w 0x297634686ae9257 0x2e8a530c6f71891 0x5546704a658d2e 0x78e2d881e294e7)) (q (w 0x176a525c4831495 0x126464045db8bd6 0xf9637583e494f7 0x2a7a0f1c69103c5) (w 0x72c50b4a838dd2 0x198c39888b8942f 0x441588043132a 0x11d444380b30a76))) (q (q (w 0x227416587a50dde 0x11d608d86551346 0x221c32a89b70021 0x10dc3a2447588ea) (w 0x13442718d228cc7 0x2c94585889689c7 0x10542e088b9189e 0x24b445988a9191a)) (q (w 0x230c54d8ceb093e 0x29cc19447318cee 0x30c4968b3103ba 0x2a6c45e8ceb1356) (w 0x245469047458656 0x1e9626c816f0686 0x1b0c15887310e89 0x11d434a86930dde))))) (q (q (q (q (w 0x1e944544731910e 0x26c413782fd1166 0x26544d5849f125a 0xac454d8ceb136e) (w 0x11d434a86ef0d86 0x35a23ac731110e 0x1bbc45c8c4304ea 0x195400888c30d26)) (q (w 0x35e23a82ad04e6 0x6f42fd82d70fe5 0x1a4c33b80d70992 0x4446182ad04e6) (w 0x35e37784750caa 0x2d940dec0c712c5 0x35c0a88275912e 0x1b0c54d8677056e))) (q (q (w 0x230c3cd888f055a 0x195400886ef08ea 0x16444ea838e81af 0x131c0e5805715a6) (w 0x3d410085e51886 0xaec15c8c3f0d62 0x1ebc179879911c2 0x54419f88970f5a)) (q (w 0x35c44e8303059a 0x9cc156879b111e 0x19dc23a86ef087e 0x1a4c45e88c30d06) (w 0x1a7c008c6550022 0x35e610829a80af 0x54618180571139 0x2b3442f877511f5)))) (q (q (q (w 0x3fc682438f855a 0x140c0ad822c8e63 0xb2c3db888f068a 0x2274537861710fa) (w 0x1bbc21f88bd00ae 0x9cc00886ab019a 0x5440598475055a 0x11341f681228c2f)) (q (w 0x59428e84e316f2 0x233c3ad86cd0d96 0x1ec405b890b0ece 0x2a420d87ad0f5e) (w 0x1bbc0b388f90596 0x11d424382ad04e6 0xbc0148a5e8837 0x138e2438a0f01c2))) (q (q (w 0x1d165c6877310bd 0x13ac2de879301a2 0x233c21f8ce91172 0x16ac4e185a481a3) (w 0x189c31584e301a2 0x1dfc36686cb0a3e 0x1ec43d3890b0eb6 0x8dc0ee87ad0f5e)) (q (w 0x8b40ad8455068a 0x10d420d888f0a06 0x1bbc21f88af090e 0x9cc00886ab019a) (w 0x2cc29d8475055a 0x11da068c89d0b2a 0xe7c24e86cd0a1e 0x26d43d688a91216)))))) (q (q (q (q (q (w 0x11d415686ef11f2 0x15c068889d0166 0xe3a20dc1510c2e 0x16aa271c493005e) (w 0x216c52a44eb873e 0x1b2c31384eb1152 0x1eb43d8890b0efe 0x56c22a834503ba)) (q (w 0x223c17b8503045a 0x185c02b80d10836 0x1aac06686ef087e 0x11d415682730022) (w 0x331202bc1510166 0xbd406b40d19202 0x22e463e88970837 0x1274584898701a2))) (q (q (w 0x1ebc454881d073e 0xab444788f9136a 0x22f40a8869f113a 0x11d40088a9b0d26) (w 0x34602b86c30dde 0x156c2a880ff01ad 0x269a06bc2f718f6 0x8142e0802f0e8a)) (q (w 0xb2463e82b918ee 0x1d6c3bf80d7112e 0x1ebc3d88799103a 0xd1411b81dd0f5a) (w 0x140c116815b08aa 0x10fc34f889d01a2 0x4435580cd0dde 0x1a0c23a82ad04e6)))) (q (q (q (w 0x22f43618a9b0d2a 0x3460a880570d26 0x31f445c85c71905 0x29b44478255112e) (w 0x1ebc1cf88cf103a 0x1c4c41a89091152 0x22f40a880d11166 0x19dc34086931536)) (q (w 0x1954361832b00ae 0x9cc00884750dde 0x4ec04b8c288023 0x221c4d58a9a80af) (w 0xcb415582fd0d86 0x172c6738596812f 0xb8462940d18b5a 0x308c01840d7912e))) (q (q (w 0x2934024811903ea 0x7040e8872f068e 0x2cb413385ff0f1e 0x1e0c03d88b90546) (w 0x1e8c43887b70f22 0x22bc10d88c305b2 0x221c06b82b11356 0xc617e8303113a)) (q (w 0xc403dcbd5111d 0xc0c44e88870562 0x1bac4614031812e 0xc601888870436) (w 0x1ec3d18d1510e1 0xc408d82b101ae 0xb9417c407b910e 0x22fc059807b1186))))) (q (q (q (q (w 0x17f42bd407b8022 0x22e42b485b306ea 0x18d43108a3111aa 0x207c36586cd17b2) (w 0x21ac48587b70fd6 0x1e8c0b5886510e2 0x221c158811b07ca 0x33f204bc8bd0d1e)) (q (w 0x1ebc44488f7103a 0xcac2878139147a 0x22f4158853b0d86 0x35e443888f0316) (w 0x1f3444c874d0389 0x1b3443e887b0f6e 0x20fc35884c701ae 0x22fc059853b0236))) (q (q (w 0x1a3c44382b10022 0x230c04b88bd059a 0x25e03d8031113a 0x2cc04b80b9115d) (w 0xcba04bc8870562 0x2cea06bc2b103ba 0x2c01b82990042 0x2f4194825d15be)) (q (w 0x35c59882a317da 0x10c45485c90952 0x2cc361832b0b2a 0x10e1588011117e) (w 0x22e4023828d03c5 0x221c158807f0b72 0x1ebc3d68267115e 0x249a023c11b10b2)))) (q (q (q (w 0x11c454842b0952 0x1eb448586cd0a1e 0x22fc059811b10b2 0x22f444382b10022) (w 0x26dc4ca89b10172 0x1ec44e8043012e 0x221c05980310562 0x11e1738c208087)) (q (w 0x148415c843519d9 0x18ec1ea85d90bae 0x24ba03dc6cb0d9a 0x1c6449183770c02) (w 0x3e407d81110e76 0xaec10182050412 0x26cc491407f8572 0x208c30085ef11d6))) (q (q (w 0xde40248a57125e 0x704391871d015a 0x75431c824c812f 0x290444a40b98406) (w 0x35e14c8901017a 0x1a24145828d012d 0x15a42d981c100fe 0x57c0b580d71172)) (q (w 0xbdc44782c702b6 0x99c05c87990b2a 0xb9444e82f5112e 0x1fe00888bf05f2) (w 0x7042c08a571199 0x250204bc5690b66 0xa640ca8901017a 0x3ec04b88b901ae))))))) (q (q (q (q (q (q (w 0xaec102820901f2 0xbdc44782c70572 0xbd444b82e5113a 0x234205cc59505f2) (w 0xb1c40d882500fe 0xbe417a889704ce 0x25a03fc011117e 0x7dc21b843903a6)) (q (w 0x2e43ce877f0d16 0x16cc57981c10ad2 0x1b0c2ca82851172 0x2e617c82f5112e) (w 0xa3429c84b5012d 0x249c67980690516 0x10ac254832f0172 0x1604579836f1152))) (q (q (w 0xb9444e811b00fe 0x7042d9856904ce 0x1b0c2ca82851172 0xbe417a88970656) (w 0x33a40598011117e 0x1b0c21f832b050a 0x165400888bf0166 0x221c37588c30dca)) (q (w 0x7b203fc8870562 0x1b0c19582f905ca 0x2cc00888bf110e 0x1bac46186e5117a) (w 0x221c02182b100fe 0xb0c19440318062 0xa940ee8a73052e 0x33ac25082b11662)))) (q (q (q (w 0x221c54d88bd0186 0x1b0c19580310d26 0x10e3a181f68063 0x2fe203fc1cd0531) (w 0x285c610832f00ce 0x23d204bc299094a 0x21450d40b98b66 0x22e4042c901017a)) (q (w 0x129404b88970172 0x208435840d78532 0x1a342d985690b02 0x3ac06b88ac8223) (w 0x1b0c1958693110e 0x30d206bc6eb0062 0x18cc151890b1462 0x15ac43283e900e6))) (q (q (w 0x2c2c47688af1536 0x31644a6878f0f42 0x16f4592829919e6 0x9cc25288970d1a) (w 0x22b445e80971172 0x1bac01886c3117e 0xa6208cc88701ae 0x46445684a5010a)) (q (w 0x33aa08cc8870062 0x22b409cca9b0936 0x1b0c195811901d6 0x21a208cc8870062) (w 0x9142ec851f00e2 0x1b2c36683430442 0xbf448587b70f22 0x1e3c151886510e2))))) (q (q (q (q (w 0x22e447685ff129a 0x99c0dc88bd0dd6 0x22bc54d8085112e 0x1b0c04b84a519d6) (w 0x4e407540718532 0x19544568b2500e2 0xcac06b88870232 0x3aa038c0310d86)) (q (w 0x1b0c24d84a51536 0x2a6c48c80ea810b 0x22b4461808519d6 0x1b0c1958071110e) (w 0x99c2d740318062 0x7fc1d5866080e3 0x20743bf87970afe 0x7043d787b10f66))) (q (q (w 0x1ff40f740858bee 0xc41588886812f 0x99c13880e68063 0x17e420c8a3081af) (w 0x196c32f86cf0bd2 0x2374415884b10f2 0x262c22b40e78c5e 0x165a08cc6a70d52)) (q (w 0x8400541398d8e 0x54613887768277 0x2bd20e2c4ed1979 0xab434682d70bfe) (w 0x12dc21d846a83c7 0x2eb42fe8b7c83db 0x2474088421b975e 0x238410d86ae8223)))) (q (q (q (w 0x27e407082710eb2 0xab434686eb16e6 0x2cfc481421b82ce 0x93634686eb0be6) (w 0x1aba142c51714b1 0x1bac2f98b471712 0x39c4ec42c38d1a 0x16cc3758273075a)) (q (w 0x204c1d940e7872e 0x132c39442e18a8a 0x99c4e642e7940e 0x4e609c846a865b) (w 0x2d3c20584171731 0xe5c2dc82e705c2 0x184c2c542e18a2e 0x1645f98c2085cf))) (q (q (w 0x1aa41ef89fd0a02 0x223c44b86a7065f 0xc841d5c64506ef 0x230c34686eb06de) (w 0xaa2190c8af0b7e 0x165c0e886c718b6 0x15a43d388dd04fa 0x10821d6c2fd072e)) (q (w 0x2b321f2c7250fbe 0xdb41f2827102e2 0x1dec3e283b10766 0x16fc15683ad0eae) (w 0xbf41cb848d005e 0x1b0c54d8305060e 0xeb645780e70062 0x59c4478047160d)))))) (q (q (q (q (q (w 0x6aa023c89702b6 0x2dcc3db80b517de 0x16fc15686eb0682 0x11721f4c48d005e) (w 0x347c5f9842193b6 0xfa416c888f09fa 0xc844568031008e 0x9f40e980b9112e)) (q (w 0x16fc46e85970c6a 0x1b3428e8569072e 0x1bac3618a9b1216 0x230c45c853b075a) (w 0xf9213ec8af1152 0x2dc132832184e2 0x11c15680e1068a 0x1f141d883b306da))) (q (q (w 0xeb413e87570f5a 0x1bac07380b9072e 0xbc2df853b1186 0x22e401888af091a) (w 0x7b45be40e79152 0x1f1c4708baf0d62 0x1a3437583e50766 0x1aba0f6c305060e)) (q (w 0xdb42fe83b11606 0x9cc0f6427d8d1a 0x9f415687d7068e 0x1bac2df802f091a) (w 0xecc2f98320875b 0x1dfc3e486af159a 0x1ebc3d888e10eb6 0x1a34375827d075a)))) (q (q (q (w 0x123401785bf055a 0xc86182830705fa 0xeb616b82d906ed 0x11c0f681c10585) (w 0x1bac190827d02e2 0x2a6c01785bf0a76 0xc4457848d0d86 0xb8c14d41ed875a)) (q (w 0x934161888f0372 0x21c45d742c38062 0x1b24477863b034e 0x28b423384650ada) (w 0xab434686eb016a 0xc1c03188471216 0xcbc44741a7860a 0xa3c3ec4321912e))) (q (q (w 0x69c36480010c76 0x86c05a846708ca 0x99c42386a70642 0x1f5c1a38a7f00c6) (w 0xab415b868d0dd6 0xeb418283070062 0x2eb419040019216 0x119c3538cd7034f)) (q (w 0x2ebc35780e10bfa 0x1ec4470875b129a 0x1a3437580010f5e 0x242c1d68031055a) (w 0x28045c488328003 0xbc1568337008e 0x40f6421b8062 0x2a6c01785bf0f4e))))) (q (q (q (q (w 0xc4457848d0d86 0x610d83ad0586 0x17f435381a716f9 0x1f5c4a68baf0d5e) (w 0xeb400087ad10ca 0x22e434686eb0062 0x1abc2bc8cd88003 0x23840d5827d175e)) (q (w 0xb0c3d787b708ce 0xab4346834116e6 0xc4246802f0b7e 0x2a6c366851d0d96) (w 0x21cc45786eb0d86 0x1bac02383ad0682 0x401882ad00e2 0x22a446188b901ce))) (q (q (w 0x39e0e284588003 0xc41b7884f0755 0xeb42df868d0dd6 0x7b60e0832c834f) (w 0x125c073c6a701cd 0x22e446181a7115a 0x1162000c0011152 0x23840d3c6b1098e)) (q (w 0xa3e1a0821b8f5e 0x1482161cbf30015 0x2dcc3db81ab0286 0x1dac40182dd0682) (w 0x2f6436685fd0bda 0x16fc15686931106 0x1bac1b78b0f005e 0x1edc0d543218926)))) (q (q (q (w 0xc0c375834116e6 0x25d448341ab859a 0x1edc40e88e115ca 0x10241da87cf0f8e) (w 0x13840d5815b0abe 0x2c34287851f098e 0x12bc21a86cd0d96 0x33436188af1536)) (q (w 0x242c21f802f0606 0x1a343758b0f12ca 0x230c16685bf06de 0xc415688a90926) (w 0x26414588ca8357 0x26bc15d88b5175e 0x2dcc3d7893511c2 0x26615682cd0682))) (q (q (w 0xe7431b827d0e41 0x201440387c10e7e 0x9f636686cb0a42 0x2c3407a84c70255) (w 0x9f434186810576 0x2640ad816102e2 0x242c19081ab08c2 0x2c3c17989650f32)) (q (w 0x124c4da836f111e 0xb3429d868d0dd6 0x225c454802f0b7e 0x230c01882ad00e2) (w 0x444e83031172 0x118c3c983e88133 0x1b345d786b1096e 0x1eb43d7890b11c2)))))))) (q (q (q (q (q (q (q (w 0x1a34375834116e6 0xbc15682cd0606 0x108409841ab891a 0x59c44782f309fa) (w 0x2a6c0d5427d82b6 0x6ae01886c3115e 0x6ac190c49708b1 0x1ebc47086b1098e)) (q (w 0x264456827d0682 0x22a4166868d0dd6 0xc41568071112e 0x227418188b91186) (w 0x2ac3a040018002 0x24dc4a6851f0146 0x23843c986cd0d96 0x1ebc3cc890b119e))) (q (q (w 0x26621a868d0f5a 0x141c02c8c890585 0x22b4161cc851796 0x12c414280b3111e) (w 0x33436188af1536 0x225c45484950d1a 0x22e400088b303c6 0x382196c0311186)) (q (w 0x21c43968bc11856 0x2e0c5178a830ea2 0xab424a81750dd6 0xcbe1828307005e) (w 0x1dfc54182711599 0x1ebc3d888e10eb6 0xab424a8175065e 0xc1c17e802f0b7e)))) (q (q (q (w 0x6f468f432f860a 0xcbc16c8337911e 0x9d2197c4610062 0x1a3444f888f03c6) (w 0xcb41978031055a 0x22e400088b31152 0x34b405d42759186 0x132c049832d95ae)) (q (w 0x1ac45e087510bfa 0x23843ad8bf10d5e 0x1ebc3d887991216 0x26a45b984610f5a) (w 0xc0c16681ab113e 0x1a343758275113a 0x12540ba88c31172 0xbc15680011166))) (q (q (w 0x3472000c8a90062 0xbc15689f90162 0x4aa0d5c2e30926 0xa6c480810712ae) (w 0x10dc51c410785c6 0x2afc06f4275899e 0x41a197c72d0f06 0x99c35481ab02b6)) (q (w 0xeb4427888f0992 0x230c15b80010dd6 0x41e4548031115a 0x22f416b818d112d) (w 0x22cc001869319aa 0x22b400888bf020e 0xc415680011186 0x7d40d4821e820f))))) (q (q (q (q (w 0x4743ed86d70376 0x1ac45cf8bad0c06 0xe5c09c418d8d5e 0x4e645488bd1a22) (w 0x7440fa8c871729 0x16541c782a90b5a 0x63433c867b0272 0x1d6c3bf80e3166e)) (q (w 0x1e9c46e878b11c2 0x2d43d687af0f62 0x59c4fc83470162 0xbc15688c30dd6) (w 0x2a6c000830505fa 0xc4457848d0d86 0x346209cc2671152 0x125c08c41ab89fa))) (q (q (w 0x46435381c48233 0x6ac44781390233 0x313c44b88c3075a 0x291445f41398002) (w 0x2c7c5ae88bd0c4e 0x2a6c1d0851705c2 0x71645486c3115e 0x30a45fa84c71a31)) (q (w 0x2f0404981c508c2 0x1ed4485875b102a 0x2e744fc87ad0f62 0xb5c4598175092a) (w 0x313c44b82670272 0xbc15688c30dd6 0xc1418388a90062 0x344209cc1070002)))) (q (q (q (w 0x2b1c0fa85ad0b52 0x17c43ed41c58376 0x1764111421f8c06 0x1acc273811d0fb6) (w 0x38c05a86d7043e 0xab40b38b3713f2 0x6ac44742e184ce 0x147431381c505c2)) (q (w 0x27d436686cb1166 0x1e2c470875b0efe 0x1eb43d787b11216 0x230c37582671a1a) (w 0x2a6c01782ad0002 0x22bc24683a10d86 0x426488a90062 0xb5c26441ab856e))) (q (q (w 0x133410f86b2871f 0x125c3aa88b309be 0x143c0a184790176 0x24c0c686770d9a) (w 0x2cdc5b980e30162 0x99c23088a9005e 0x23843c587ad1216 0x1ec43bf875b0f5e)) (q (w 0x1bac68687b5102a 0xc40b382ad1186 0x6f41718d048287 0x22cc24a8143111e) (w 0xadc1c781ab0232 0xc445480011186 0x63662788968233 0x4e408380010232)))))) (q (q (q (q (q (w 0x84c05186d6820f 0x22f208cc493134e 0x2f6433481398b46 0x56c16e85610abe) (w 0x131c0e2876b0232 0x147431383ef043e 0x1abc3588b9f0a1e 0x1d6c3bf86cd0d96)) (q (w 0x1ebc3d8890b11c2 0x1bac1338aa90f5a 0x22fc34788a9005e 0xb3447488b30022) (w 0x41c44e8303055a 0x12bc0f280311186 0x1b0c4578a9b0742 0x26d44478001019a))) (q (q (w 0x22a446186eb115a 0x41c44e8031055a 0x46449a82c08357 0xb3401782ad16e6) (w 0x25b415c41198926 0x58416e85210406 0x1f6c3b588030232 0x1ac45cf83ef099e)) (q (w 0x242c470875b0d5e 0x1eb43d787b10f32 0x1bac4da868f1552 0xc0c15682cd11d2) (w 0x223c0d5846103ca 0x1bac45488ad136a 0x227401882ad0002 0x13a20d5c8c3020e)))) (q (q (q (w 0x1abc3588b9f07de 0x4c10f8226837b 0x40438d8763002e 0x5e5b980e3016a) (w 0x40405a809501bd 0x80c00b82dd0ebe 0x6f433e82bb0572 0x147431381c505c2)) (q (w 0x29dc36686cb0a3e 0x1e2c470875b0efe 0x1ebc3d887991216 0x1bac1338aa90f5a) (w 0x5e1668303055a 0xaf415d81ad0dad 0xfbc2e981150fb6 0x28ca04ac6af0d62))) (q (q (w 0x7ec1c688bf0b5a 0x6940d4800b168e 0x176404f80050342 0xaec15c80f5048a) (w 0x38c28e80950cfa 0x1dfc36686cb166e 0x1e6448588e10eb6 0x1ebc3d880b1016a)) (q (w 0x59c47c8b730f5a 0xc0c01782ad0dd6 0x225c018848d059a 0x25661b888e800b) (w 0x123400b8897000a 0x1b0c4578a9b0742 0x22a4018802f0002 0x10fc4618107113a))))) (q (q (q (q (w 0x1bac0d340058356 0x143c39840179186 0x120400b86770d9a 0xcac087814305f6) (w 0x1416683030002 0x1eb448582190356 0x1bac55487af11c2 0x230c083889d055a)) (q (w 0x1d4419640178062 0x2e142658b730126 0x125c45981751782 0xfbc26384590902) (w 0xbc5cf86af0d62 0x1e6423082cd0606 0x1ebc47087ad1216 0x1bac55487b10eb6))) (q (q (w 0xf4a06fc031055a 0xae5b9802b02ea 0x120424a891b1165 0x24d409f82030056) (w 0x1b3415d82b90972 0x223c06f86770cfa 0x1eb43cc890b002e 0xab437582671552)) (q (w 0xc0c4548031005e 0x230c083889d059a 0x5e0d5800508c2 0x1ac445984c70641) (w 0xae46186eb113e 0x1d3c35983e70ed5 0x45408982710e72 0x2dcc0718c290176)))) (q (q (q (w 0x1ce206fc167055a 0x1cfc089840f04e2 0x200c40380d90ed6 0x125423c85210162) (w 0x9142ec80df0902 0x143c07c80f701f6 0x1b3436582bb0572 0x1d6c01586770cfa)) (q (w 0x1ed43cc890b11c2 0x23e43d687af0f62 0xbc15686eb02ce 0xb3418188a90062) (w 0x225c04a84611186 0x22740d58005002e 0x20ca000c001020e 0x296a002c2671692))) (q (q (w 0x2e5c53b401785ea 0x25616480048057 0x225a06fc6ef0f01 0xb1c17a889d0b0a) (w 0x2cc45f82f90d3e 0xc44568ce90022 0x41e45c88a90002 0xa6c22e875d18d5)) (q (w 0x50e34f8000822b 0x1dfc3658d0903f9 0x6963d687b11216 0x21641a2827d112d) (w 0x9cc06f88bd034a 0x22bc45f85cf0dde 0xc401782ad0742 0x41c45c88a90b7e))))))) (q (q (q (q (q (q (w 0x227418186c31536 0x59c00240df8286 0x5c17b8897111e 0xbe4163802f055a) (w 0x227418180df0e12 0xc445c84fb0286 0x1b0c54d81071152 0x142422c40058002)) (q (w 0x1aac0a1889d10c6 0x41c21f82ad115e 0x12c400086c31536 0xc400288b3019a) (w 0x5e1568030800b 0x2c4445684fb13b9 0x99c19e87b10eb6 0xbdc44b888f02ce))) (q (q (w 0x22a401882c705ea 0x22741818001000a 0xa6a06fc0170286 0xcfc3d8877f16de) (w 0x22a401882c904de 0x5c0a1889d0606 0x37c17c88bf0dde 0x1406f8d010002)) (q (w 0x41e28489dc81bf 0x22cc0018863115a 0x22bc00086ab01be 0x227400286c31536) (w 0xaa001c0170286 0x299c45640058606 0x25601780948057 0x2f0c45488b9002e)))) (q (q (q (w 0xbd444b82e5113a 0x417b888f02ce 0x125c4c640df8062 0x1d6c58888ad09f6) (w 0x5c133833d0f62 0x225c447816701be 0xb1c5e182f505ee 0x400188a90062)) (q (w 0x22fc008802a81bf 0xc00080df05f2 0xae414587188057 0x30a405d82030e9e) (w 0x146c4b68bb081bf 0x28406f414381ee 0x2ed459b816d13f2 0x12540ba802f04ce))) (q (q (w 0x50c3d8875b0f6a 0x309c3d687991216 0x223c15680df8de2 0xbd417b889d112e) (w 0x118416382e51786 0xac45980010006 0x225a0d2c0311152 0x30840ff81a784ce)) (q (w 0x1e0c14d8c8b0372 0xbc2df836f183e 0x1a7c695822c8353 0xf641fd890101fe) (w 0x18445d384ab138e 0x1a4c45e81a91172 0x4405988bf0cfe 0x33436188ad0966))))) (q (q (q (q (w 0xc45486ab0062 0xac45986f10002 0x7b20d4c1a5002e 0x1a0c11941ab8c32) (w 0x9c407a8c290576 0x7ec4e0809f0476 0x28414d81b91842 0x242c3ad877f176a)) (q (w 0x1eb43d880b10f32 0x11841658a8d16e6 0x1a7c44e8303092a 0xbc2df81ab112e) (w 0x5d437880171152 0xc01581a51166 0x273a0d6c0310002 0x2704128819f04be))) (q (q (w 0x276c0dc8c210262 0x117414d869b0d72 0x6b4447850904aa 0x225c34f889d0606) (w 0xcac45c85bf0356 0x5d400086ab019a 0x5c01588b30de2 0x22a4018802f034a)) (q (w 0x41a0d5c1a9087e 0x3402083c43f0d56 0xc0c08382cb01be 0x6a40d5869f113a) (w 0xc23088a90002 0x5c01588b30062 0x1f5c4914001834a 0xec00c89488007)))) (q (q (q (w 0xe0c1e583c50112 0x16740f081108057 0x37e34985b30ad2 0x27ea083c37d07bd) (w 0x297c50780b101a6 0x1edc3c187d7068e 0x70443288710f4e 0xddc13380b9129a)) (q (w 0xc1444e83ad17a6 0x41d38303060e 0x10d401884870dd6 0x1b0c54d811b115e) (w 0xc445a89068223 0x14743d541a58dd6 0x307c36688b5175e 0x242c47089af15de))) (q (q (w 0x1a3c3d687af0f6e 0x15a42d98435090e 0x215c1458b8c8353 0x2e820d5c68f1472) (w 0x13843ed8baf0c6a 0x1c9c39d81ab099e 0x6a43eb8ae51546 0x1bac00083a70ad2)) (q (w 0xbcc4578435090e 0x24ac4478071112e 0x1b0c54d811b0062 0x1c741bc89368353) (w 0x1ec05a80cf0516 0x1e9c48587eb141e 0x1ee243886510d6 0x1ec45a8baf120d)))))) (q (q (q (q (q (w 0x1c8c52f880b1092 0x2b941a08aa30e4e 0x41d380310fae 0x22bc34780110dd6) (w 0x1ee3618a9b0236 0x1f4c2ba8579047d 0x1abc5d7851d0132 0x1dfc36686cb116a)) (q (w 0x1ebc3d8890b11c2 0x1bac0d4807b0f5a 0x24ac457868f0022 0x1b0c54d811b0062) (w 0x1c41bb889d059a 0x46c29d80311256 0x230c08886c31536 0x2c1c0801a80f7))) (q (q (w 0x172465c83c5079a 0x167204cc39f1612 0x15c1cc80d903ce 0xd1c596811f0f82) (w 0x1edc396876d0fae 0x1394432887111ba 0xddc0b387a30152 0xc415685b30172)) (q (w 0xeb43758001074e 0x26445e85690d26 0x22e41818305113a 0x22b400888bf0856) (w 0x15e000849d08c2 0x148406b84b90579 0x1674366863503a6 0x1e6446e890b0b32)))) (q (q (q (w 0x202c16686930dd6 0xe9c39387c30732 0x2ebc0d240cf8002 0xcfc55180cf10ca) (w 0x1bac01887d715ca 0x16cc349811b0ad2 0xe644f340cf859a 0x133c3ea87c10e3a)) (q (w 0x295c45a86b1175e 0x237440e88e115de 0xb3406787ad0f5e 0x1c42d98377113a) (w 0x1a3c3758001074e 0x46c49585690a76 0x26445e80310d26 0x4445f842b1172))) (q (q (w 0x424e8461115a 0x22e4461807b00ae 0xcdc4894057915a 0xc0c362889d14b2) (w 0x12440ba868f0dd6 0x2a6c01888b309ae 0xcda03dc0b30d86 0x1a3c1568cd5113e)) (q (w 0x33e3618a9b0062 0xb3406bc2ad19a9 0x2cc03d80cf113a 0x230c01880571166) (w 0x1a9c6534057915a 0x10d43f7407b8d52 0xc0c03d889c819f 0x44600888bf0002))))) (q (q (q (q (w 0x4008807b117d 0x22fc2e5878680f7 0x24f43db80010022 0x1bac6868031115e) (w 0x40416086d68237 0x147c08d80a30156 0x1b0c4578a9b0d9a 0x242c3cc80311256)) (q (w 0x1abc10f87630f5a 0x1ebc47086b1099e 0x1bac347893d1a1a 0x2404692800a8147) (w 0x1a4c3664101858a 0x2c2407f88bd0a1e 0x1794051849d0202 0x1ebc48588e10d5e))) (q (q (w 0x1a3c3758d0d0f5a 0x400888bf0b96 0x227400b8111127a 0x24ac44781e500f6) (w 0x22b40888031002e 0x2ca03dc8c300ae 0x24f403d88b301ae 0x230c01888ad00ae)) (q (w 0x13f4171813080af 0x1040ad8167111e 0xb5c133878f068e 0x15c0188303113a) (w 0x253443887b7002e 0x1c446186eb05ae 0x2272038c8c3002e 0x4251830301ce)))) (q (q (q (w 0xeb4023828e80f7 0x425186eb0062 0x1ec00b88c30d1a 0x2a32023c05700e2) (w 0x128c37580310436 0x2274166868d0002 0x230c00b8057008e 0x11c48d888e808f)) (q (w 0x22e402b80010946 0x15c2518c08808f 0xc2023c0470002 0x11c45988c303c6) (w 0x131c0f7889c80e3 0x3341958913000a 0x145c01881750dd6 0x22cc4618285111e))) (q (q (w 0x25c44e407b808e 0x5c610807b059a 0x1c444b82f3160e 0x223c01880cd0656) (w 0x424c88af050a 0x11c45988c30d1a 0xa1203dc0570902 0x29ec45e40978916)) (q (w 0xe6406f84590147 0x22fc5968b9d0f82 0x22bc12688dd0f6e 0x27fc04b886510e2) (w 0xb0c447801709be 0x41d38303113a 0xc402388b30dd6 0x1ec02b88c30d1a))))))))) (q (q (q (q (q (q (q (w 0x22ba04bc071112e 0x242c61089f51916 0x26a444787ad160e 0x1b0c04b8017113e) (w 0x1a3402388b30062 0x1c444b807b1186 0x2274161888e812f 0x225c04b82cd05b2)) (q (w 0x1ec02b88c300e2 0x282c45f40719172 0x238435985e50bf6 0x1bac26f88f1101e) (w 0x230c49e803102ea 0x145c24080710706 0x15c0008499115e 0x117203dc0471166))) (q (q (w 0x225c03d888f0ffa 0xe0c181889d189e 0x1ee02b800100e2 0x145c03d82ad16ed) (w 0x1b0c24c88af1536 0xc402388b30002 0x15c03888c3127a 0x4038838308b6)) (q (w 0x2a44ac404780ae 0x1c6099804680af 0x1e4c31b80291459 0xfac26883790f56) (w 0x288c49b80b5113a 0x2a6c36582e5086a 0x1b0c24e82f9115e 0x242c0548481074e)))) (q (q (q (w 0x2cf4059407b919e 0x38c06e807b1166 0x1ebc3d888cf0eb6 0x59c05483410f5a) (w 0x22fc02380010062 0x1ee24080170022 0x25e14d81470015 0x32e406bc4f712e6)) (q (w 0x22f42e4839f174a 0xbe405984ad0d26 0x1c403d888f05ee 0xc406686c30656) (w 0x4445f80470002 0x1ee67488b9115a 0x225c2878bf70835 0xbe445982d500ae))) (q (q (w 0x35c4474057858e 0xe7c5d28cb900ae 0x1a0434988bd0b92 0xb1c17c80b3095a) (w 0x334361832b00f6 0x22fc02380010062 0x12044568ce90022 0x17bc31b874680af)) (q (w 0x28b43d58ae70406 0x75c5568213016a 0x1d6c22883eb154a 0x1ebc3d888cf0f26) (w 0xe9c133833d0f5a 0x2a40b384350002 0x227444b888f0062 0xb1c17282f505ee))))) (q (q (q (q (w 0x22fc00b804705f2 0x2a6c038807b8022 0x1bc4459849d115e 0x4361848100ae) (w 0x15e4568ce91172 0x3ec02585d11241 0x57408f812307be 0x131c27f84ef1446)) (q (w 0x14ec054850f0aba 0x22f206bc8cf0ece 0x1b0c3498a9b0132 0x1ebc133833c81bb) (w 0x10ac384816701ae 0x1a6c32940d7858e 0x19c04586090ce2 0x15742b389530a4e))) (q (q (w 0x11457d40df8e12 0x5745528639008b 0x1d9c46786d10246 0xcf43d687af1216) (w 0x13bc1ef85d104ce 0x22f406f84c709fe 0xcac03d88af0132 0x43c45c80cd0d86)) (q (w 0x37416380a902ce 0xbd444b80d70856 0x1c417c82e5113a 0x22fc674801700ae) (w 0x402388ad0022 0x3ec022407b8062 0x47c091815d0c72 0x1ebc48587670da2)))) (q (q (q (w 0x99c2e8833d0f5a 0x131c27f84ef07be 0x22bc04c88bd01be 0x37406b807b090e) (w 0xb9417a889d112e 0xcac21582f9058e 0x22fc00080cd0d86 0x15c00b8ce90022)) (q (w 0x59c087804700e2 0x11645680310152 0x1a0406e89f1089d 0x2cc378849109b2) (w 0x59c05480451166 0x4445f80010062 0x11602b8ce9115a 0x2e9465c84f7012d))) (q (q (w 0x22f42e48b09073e 0xbe405986931536 0xcac022888f05ee 0x401880cd0d86) (w 0x22b400888bf008e 0x2294023404580ae 0x22b400888bf008a 0x26044ad40118002)) (q (w 0x4425184fb008b 0x112202bc001008e 0x1264457801710c6 0x1c602380110002) (w 0x11203dc48b1209 0x4400080711272 0x11602b88b3008e 0x1445784990629)))))) (q (q (q (q (q (w 0x5c34f889d0592 0x11c00880010062 0x11444780571166 0xdf402c8ab4800b) (w 0x95438986b912b6 0x142402b8005112e 0x1b0c1958045111e 0x4421f86ab0002)) (q (w 0xac44d54001808e 0x462678ada800b 0x258200bcb550b19 0xae2018c89105ae) (w 0x1c42022c28b040a 0x272c45c40478d1e 0x1f5a038c89700af 0x248a04bcaad1332))) (q (q (w 0x198a04cc27507d6 0x17f435940b3899e 0x11c5d7892309c2 0x3c1f6813c81af) (w 0x38c091844d00ee 0x21ac396876d0fd6 0x139405487a310e2 0x37e47087a281bb)) (q (w 0x37606e86bd068d 0x2312073c6030d65 0xb8c44741118d4a 0x13841f6844a8237) (w 0x39e27080e68267 0x2620a3c0010221 0x1a3c1048205171a 0x88c0998a788133)))) (q (q (q (w 0x5c416e87350132 0x21ac3f588710f22 0x26634782cd0d5e 0x248a099c9cb1885) (w 0x4ca04bc09704ea 0x2682099c6550d56 0x279406a832f0156 0xd1c43587eb090e)) (q (w 0x1a3c35788710f6e 0x313206ac2ad04e6 0x15409441a5855a 0x1fa444784550a02) (w 0x1ac06680b1013a 0x18a455582468353 0x17a459489e50ef2 0x6ae43887830d1e))) (q (q (w 0x6b62968a271871 0x6f622a850111bd 0x48c1338025009d 0x1cb43b6834701b2) (w 0x2bb427288710f6e 0x6f444781670152 0x1ffc03687250e66 0x191c32581ad0162)) (q (w 0x30f41f082ad0dc6 0x1a8435183df117e 0x14b429d8001059a 0x11c5bd8002804b) (w 0x1df43bf88e10f62 0x17044b740038d1e 0x11e40e8849d1152 0x4ca06cc52d0552))))) (q (q (q (q (w 0x223c2fd889705e6 0x2e3404b41338f36 0x16dc3bc81ab03a6 0x1dd416e879b0602) (w 0x21c43db834711f6 0x9cc156868f0d5e 0x22a204bc2ff059a 0x9cc2758a5309c6)) (q (w 0x298c32e41ab917a 0x25c0d586270da6 0x1cb43cb834702b6 0x1abc438886d0f6e) (w 0x14b429d868f0266 0x223c2808273055a 0xf7c1f080030f36 0xbf401286a30d42))) (q (q (w 0x227416682ff0602 0x111c49141ab828e 0x11c3588b7b088a 0x16dc1a387af11c2) (w 0xe7c2af88bd02b6 0x124c23b88a90846 0xab41f0868f0902 0x1e6c447850104e6)) (q (w 0x333403f88b8838b 0x74414f88bd0886 0x4cc0d586af012e 0xc06c80c7038a) (w 0x941f082ad04e6 0x1a3c17e852d07be 0xbfc16686a10d46 0x14ec0a3889d0602)))) (q (q (q (w 0x961798c3a8007 0x97c13388970c36 0x22e42d981fc8357 0x12bc4b8878901a6) (w 0x56c2b185670a1e 0x1e9c3db8783068e 0x10fc066886510e2 0x109c15688af090e)) (q (w 0x87c036872681a7 0x9e4127889700d6 0x109c29886db0ce2 0x179435186a107be) (w 0x158c3258454838b 0x32b406941e18dc6 0x26444b40d3917a 0x28ac64d82790bca))) (q (q (w 0x56c2b384af01a6 0x33443887b7068e 0x109c15682cd087e 0x121c4f4888f0a02) (w 0x1a841ef88af086a 0x71435740d38d46 0x6d40d580d3008e 0xf7c166868f03a2)) (q (w 0x27a444786a30d42 0x22bc21a889d090e 0x186c44b40d38a62 0x97c13386710357) (w 0x32b41ca8b5e838b 0x79621a897108da 0x4a444b81cb1391 0x1c9c0ad821f1172))))))) (q (q (q (q (q (q (w 0xd1c02386af01ae 0x1fd43db88e10fae 0x26740e281e50ff6 0x1b6c06982a90162) (w 0x223c28081e10a1e 0x121c156842713d2 0x22bc45f8c3d086a 0x1a84351868f07be)) (q (w 0x14ec000889d059a 0x26445b889681a7 0x22e445483470c62 0x16f42e088bd0f6e) (w 0x1abc06a809710e2 0xab4139879b0266 0x22bc1f08435090e 0x1a84351868f07be))) (q (q (w 0xc069853b059a 0x51c44e82ff0602 0x2a4c02b400385fa 0x1f7c447841f05e6) (w 0x151c392889701ba 0x1edc40a87d7034a 0xab4358887110de 0xf840ba849109ae)) (q (w 0x1a8c34783df1166 0xc0417f82cd0d42 0x15e0018147113a 0xc02b88611165) (w 0x4f2001c147113a 0x113435a8015043e 0x1d9c46788e10246 0x75c3f48759086e)))) (q (q (q (w 0x15e27280a90d1e 0x207c5648cfb0279 0x21c4435876d0f06 0x12ec3b2811e812f) (w 0x17b4491843701f6 0x16b445c80970d6a 0x22a40458a1f0f12 0x120424985650aba)) (q (w 0x2a4272852300ae 0x1cfc393888f100e 0x2c43ff806d037a 0x192c32388bd035a) (w 0x4230852d0dc6 0xbfc166868f05fa 0xf7c21383e10602 0x15e45986a30d42))) (q (q (w 0xfe433886130b99 0x159c22a824f03ba 0x25e2808427095e 0x33ec0e08c0d1049) (w 0x9e401240998b66 0x84c54340258c36 0x1cb43c880d38166 0x1d2a06ac87110de)) (q (w 0x15ac10482210f22 0x35435a84cf1246 0x18c07a88470c7a 0x1ac202806d0252) (w 0x22f40ee8a0508aa 0x225c2ff81c10132 0x25c3c488b9004a 0x10fc06681d1036a))))) (q (q (q (q (w 0xf8445f889d0d1e 0x140408788af090e 0x1e4c5048cac804b 0x22a438e87891172) (w 0x384014802f0e46 0x1fec3fa872d0426 0x2c406581e50122 0x14c436d80250552)) (q (w 0x33428081e10a1e 0xf7c213889d0d1e 0x10d445f86a30d42 0x87a012c8af090e) (w 0x47c09e872701f6 0x1cb43b6821302ca 0x139451189eb0fe2 0x121c012888f0152))) (q (q (w 0xf8402b88af086a 0x41ef88b3117e 0x1a84351868f05fa 0x227418082ff059a) (w 0x1bd437b86e5028e 0xc19c833b066a 0x109c28081e08007 0x25e381852d00af)) (q (w 0x1b6c06ac2790ce1 0x231206bc7030a62 0x248a001c0010006 0xf7a06ec3df07c2) (w 0x22fc457888f012e 0x230a04bc6a10d46 0x74c52840038006 0x7040fb41338376)))) (q (q (q (w 0x44dd413d8b7a 0x230a001c003028f 0x446241659376 0x59c054811e836b) (w 0x79e3ad81d683c3 0x7b64618b011165 0x4b20f7c6f5012d 0x240402c899f12fa)) (q (w 0x324063899d112e 0x3642f285fb1886 0x1ec4470877f0d5e 0xf7c19f85010f5e) (w 0x1a8c350865504e6 0x14b435280970dc6 0xf7a06cc88f115e 0x6f427882138d42))) (q (q (w 0x8d20dec45511be 0x72c2b18053011a 0x17ec62184c7112e 0x238435786b10bca) (w 0x22fc139833f0f5e 0xc944a28455037a 0x22bc296888f01b2 0x17ec6808c42811b)) (q (w 0xcfc3d788e10d5e 0x23461e870304e6 0x1a3c00180010a76 0xc47488b2811b) (w 0x22a43a688bc81b3 0x17fc45c87890b8a 0x179406b866b112e 0x1ebc3d388e10d5e)))))) (q (q (q (q (q (w 0x1b6c0e2833f0f5a 0xf7c02b84270a1e 0x86e351868f0d42 0x1abc4ef85fb00e1) (w 0x9cc19f87af11c2 0x1c63478003117e 0x97c0e28a29112d 0x19c210fc33f1a1a)) (q (w 0x1ac42f284c71656 0x87c3d788e10d5e 0x6f421885290dc2 0x86c192894508aa) (w 0x23403887030d1e 0x1c6447800301b2 0x7bc19281bd1289 0x1b9444788af0a5a))) (q (q (w 0x1bd445f86f71166 0x3660ee8bbe811b 0x1e0c0f28ac91459 0x20940e881d30f4e) (w 0x118467d80991036 0x35a0f7c5b3090e 0x22f206bc4270c36 0x12bc11b80d903de)) (q (w 0x36621f80cd08c2 0x3640f7ccd100d5 0x159c25787891172 0x10fc230815b02e2) (w 0x14c42878501019a 0x86e21381c500ae 0x25c40f281dd1959 0x118411b8025016e)))) (q (q (q (w 0xf7c02b850f090e 0x79645f86a30d42 0x1e9c0f2845503dd 0x225c10d833d0f5a) (w 0x1b6c29881c501ae 0xf7c2808057084e 0xc00086a30d42 0x6f206bc6a5117e)) (q (w 0x35c19289450dbe 0x1bd445988bf011a 0x223c03886e50dee 0x239c35740719186) (w 0x6f638181bc81af 0x56c46f8945012d 0x30f447988a90232 0x1f6c2fd84c7117e))) (q (q (w 0x2e7c07386af0d62 0x1e64470875b008e 0x34343d687af0f62 0x4457808d0a5a) (w 0xc47488b30d1e 0x1840b88024811b 0x8dc38186550002 0x9600188e91166)) (q (w 0x12bc06c87891171 0x192c230843f019a 0x18635186a107be 0x56c19e8b9303c9) (w 0x109c01280610ace 0x435083df0a02 0x1a8c32a846104ce 0xc47488b30e06))))) (q (q (q (q (w 0x1e2c3ad80d2804b 0xcf43d787b10f6a 0x11b2030c2670006 0x25e3fa877d0882) (w 0x82410184cf01b9 0x1e2c47082210d6a 0xe540308161012e 0x70404c88bd0fee)) (q (w 0x4a445c80f50bfe 0xaa425781d10f12 0x14040d480551012 0x1b435083df07c2) (w 0x14c4012845500d6 0x1a3c21f80cd0a1e 0x121c21a846104ce 0x1a8c1798897011a))) (q (q (w 0xb8c44e88e91166 0x328a012c003111e 0x1a8c01286e300ae 0x223c47488b30e06) (w 0x172c33540258006 0x1b7c0de40558c26 0x22cc0128325128a 0x96447800311d2)) (q (w 0x9445f86f500f1 0xc44782f3112e 0x9603888c30d1e 0x28fa02bc5b71075) (w 0x26ec01240618e06 0xd02012c2ad0002 0x16c458a40718d7a 0x179430988b906de)))) (q (q (w 0x97c0d981a680f3 0x10dc63a820c811b 0x75c467844f148e 0x1d9c3ad82b902ba) (w 0x1eb43d787b10f32 0x139434780a90006 0x11fc1df83a2812f 0x2c40f3876881a7)) (q (w 0x19d402080d30246 0x2a40b3825f011a 0xfc435a40d389ca 0x25c3b388e10246) (w 0x1a3c05481670f5e 0x9789ca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,46733606772761),(2,14429962393),(8,102763306875729497698246724),(11,8707908163812768448712),(13,1026937276964839561),(18,9408222319298352480281),(21,70126147119328882098487448),(24,1135009372222005309),(25,62870636594534725597626501),(33,89467299521710683664547876),(34,11584834534455804010531),(35,14020102025497146990652),(38,22971287808256118655918084),(42,77380144857962414540955849),(43,13134590743870721138733),(45,108312365498509),(46,56825859922511189674950788),(48,9408924968811891450057),(49,222654191878160),(55,2804112281281264459785),(56,2596457939969307182130591154044957),(58,29015916919841163728584713),(60,40047800811689854956430191793952858172),(61,871548477969045276132028710937),(63,15369437317),(66,6510970429578235045221745908121645),(70,584378427639960482471496654897),(74,2048704128861886609084839085998105),(75,29322770515319832041698566575067394066779157504016),(76,37782732347130697788792870),(77,130869245464505973024653331),(78,117658147291287),(81,8892326057257448579174),(87,3099206142165107490820),(89,15827869416879370706970),(92,4722929489454693883949),(103,2596457946921479307745834396000281),(104,886437914506052084987870371910),(105,57902698697551104064051954158021569701847245851377619892537400814561025826841),(106,77380144857966262831390878),(107,2596457949340068717646204941828128),(110,70730203705302985696591888),(111,15385161086951250993181),(114,119307817427097),(115,114852675792869329075666989),(117,1144037463540572278),(120,7969961814928219381896),(127,122060287959187),(128,1062977070777835666),(131,1053962173867958469),(136,1532030),(138,8744783632613942821052),(141,12685107228),(147,106114550341789),(153,1860043274912636963),(154,106390194929469984315006999),(156,130857454583910),(157,108312969625746),(158,89464680070537569198514214),(160,846786653651262990050518360095),(161,63477005792296316586447627330926141469),(163,2072641),(167,114852675792886373921816621),(168,96718788228420168507957265),(174,703177749821822150881258446868),(178,1032316),(182,1062181872851422762905601449992),(188,911162558709727164258098618413),(190,1085496718383702182),(198,15369461804),(209,886400735277397600362400358435),(210,96718677692073663374139417),(213,132507057627180),(214,1148544363917926550),(215,124825206662251983023669283),(217,584378427639960483573290868876),(218,2080833),(226,77380144857950869466390577),(235,693273021504083733080027897878),(240,703177750744186392107418861593),(241,4612140935320428716057),(245,316950433158339378490752073764),(246,15385719587730870509628),(249,10201079865),(263,309054070091599432097617795501069758745754391713890320),(265,17114546380),(280,89464237222583958942097416),(286,8032705751522923705994622194294816),(296,10671595667),(297,633902075796053851399440351440),(299,1042378157802076468892043608100),(300,1035932928528556182),(314,38690238323562511285583892),(315,106114751766686),(316,132503030833310),(324,38690312209628994250457136),(330,12953551012),(354,129757943210147),(371,1085495068914720964),(391,4648863265240255807504),(393,106115691405456),(408,693303849223123828823946371080),(409,2576175539736601690325920241811501),(450,118761551634565),(468,479174399717941774146602776945495844134981),(471,812122821726079750340384202820),(491,21270183520993844263258407574474137636),(498,33853465088905123471802384),(505,128452353245149422426816524),(508,9445818464106941358256),(521,12685107244),(532,9445818464105129156753),(550,12544200349672429617172),(553,102762974757775526815367188),(554,123706736386205),(605,15237433993832704917530),(618,1343545),(633,139102919499972),(635,139103926198429),(642,139103926198485),(645,1135036313546424476),(646,9298154428528259072029),(649,13134604257418516668461),(670,1085498366510047334),(703,13134568226422339960868),(749,126941380505638513257439277),(753,129203757678755),(755,107598678099292685909925924),(762,973128469445687188618243383332),(772,139104396091610),(775,1058471819668201636),(790,2292187135104995111894308496736260),(792,1062976521022054601),(811,109962236919945),(859,21270183520995355678841388287092293680),(861,102762974748767778006278164),(863,1581244),(894,2072769),(906,213857293451268),(907,106115422945444),(908,216056316706820),(910,218255339962372),(911,10268016668),(913,217706389553168),(914,213858098855952),(915,224853215133712),(917,3514653),(918,3547417),(922,3219725),(923,3166831054731258442075770483596567635896172548),(925,215507366297616),(926,2072640),(927,220455168622608),(932,15680227917992938979370),(936,3252503),(937,10921224649951651594248),(941,3449113),(942,15906545869),(944,8892235962171398496401),(945,3350811),(947,3416349),(949,216061149134924),(950,3547421),(951,106115624018070),(952,15237506060223909740586),(959,3449129),(961,3547433),(962,3219755),(964,132506520756425),(965,3416365),(966,2535558722512516134796365530431500),(967,38690238368583111913349132),(968,3547437),(970,3481929),(971,3481969),(972,3383611),(979,3383639),(980,3350847),(987,3547457),(988,3187015),(990,3252549),(991,3187055),(992,3252551),(997,3514697),(1000,213862125879372),(1002,217710416576588),(1003,11806492703664571097105),(1005,224307486343244),(1006,72845197015620544632070284),(1012,2535519103596072255525511036608534),(1013,3449173),(1015,2596457946921479298736985873817625),(1017,2535588435190149101929435264057369),(1019,1148550411634417862),(1020,14631403707),(1023,118209178165392),(1024,12544182333624384331796),(1034,3514721),(1035,85838345315541998721253396),(1038,3416421),(1039,3449189),(1040,3121509),(1043,111527760786504077349240902),(1049,89464237222579010602901512),(1051,1080961229026328735),(1052,8560320691077555454084),(1058,111225898279994892218925101),(1064,102762089264516543759417349),(1065,146090526637718666236546646020),(1070,1540160),(1075,37782916796574630708518941),(1082,107598567364772951415431204),(1093,869298644414054428),(1117,11611168925),(1123,1031445275444158665),(1124,871548476862213607912668135453),(1125,3911115109376611991556),(1127,3416405),(1129,11141324947),(1131,47189459978138878384724701075998933008),(1132,2629929),(1133,125355869642899),(1134,3383655),(1136,3416445),(1137,3121473),(1138,96718677692073663508447261),(1141,3514709),(1150,3449175),(1151,316951037510537197815897669702),(1152,15369281682),(1153,96718788444595699669245977),(1157,3383679),(1158,871548476862227118711416299549),(1159,9445732885816805687392),(1160,3121521),(1161,2596457949339663019897467078934560),(1163,21270183520993843931095401662654054432),(1165,123709555384477),(1166,14497259589),(1167,963871486468358290),(1169,3911115109377417396240),(1170,61147084234342491280401618561539637278),(1172,2596462901704283071225881262800928),(1174,119310501748822),(1176,119310501748820),(1177,16980123832),(1181,1153060609002741948),(1182,125902470520893),(1183,7379557918178792431769),(1184,101165875511440),(1185,12819243169),(1186,17114325136),(1187,12550865069),(1188,1044961021927170212),(1189,871548476862218111511825719321),(1190,14020102025497817874477),(1191,1040450275608436886),(1192,140200081875097),(1194,106115422945430),(1198,140200283406486),(1199,14093889002891899494462),(1203,1062977070777934025),(1204,12581255987749479874652),(1205,1022595903215089097516572663890),(1206,14093889002891697963059),(1207,89464347903043452860153881),(1211,1153060609002799292),(1212,111225344855152483302383633),(1213,3172993119559591542788),(1215,132504104607902),(1217,1085496718383685828),(1218,95667780509840),(1220,1085496718383702214),(1221,1053968221517553861),(1223,1040457422299799716),(1224,97318457319582),(1225,122607426191521),(1226,16979796012),(1227,1040457422434017446),(1229,1044961021121560709),(1230,119859250946199),(1234,84628386370167902952431636),(1237,118210252177561),(1238,1787984579886596114),(1244,2924841),(1245,2072702),(1246,118209849376915),(1247,871543943390394556651951104032),(1250,9445818439364976771232),(1254,2596405940442843603616966245613576),(1256,27203635112165480195047428),(1257,185270796533776),(1259,1004422576154566802),(1261,125357748953229),(1263,14020102025498623516732),(1264,125907034898605),(1265,9445881505702812704935),(1268,316950432235930115561029345305),(1269,309517654213071936777011822612),(1270,102762974726248130400378900),(1271,309517654655852345188011106340),(1273,114852675792886373586313275),(1274,14093884498192760496190),(1275,120960709206217),(1276,21269432945554116374103402128552935432),(1279,114852638899398225428971549),(1281,115457101809206639528230974),(1286,911162558709718157058575507504),(1288,103370499912665271219429398),(1289,12953575568),(1290,8560284664479895593158),(1292,995415928669397190),(1294,14094388937636990410870),(1295,77380144830936419401334960),(1296,828750302635253896),(1297,102762974726247580644352020),(1298,999917878961709203),(1302,26295833830209098598187012),(1304,38387305910397901178519568),(1305,1085495068914647213),(1306,9445818464106203160752),(1307,96718234970215894344990737),(1309,968380035106193552),(1313,118210252177555),(1315,102762974726248130400165907),(1316,1071984270166909129),(1317,12618144956902162473030),(1318,90673421238057828436123665),(1319,89464347826472362784792581),(1323,13134550210374361849861),(1324,37783211944483109133099037),(1326,14020102025498287972412),(1328,2535568624824531810044838058237984),(1330,886468435086375507653118468134),(1332,9372026982013452738758),(1333,95668317429913),(1334,102762974748764479068282905),(1336,1080995318115123374),(1338,107598678076773038304280621),(1340,49851485795126144171606686325478227984),(1342,33853834064321745101848592),(1344,8377209640306557322774308088111186),(1347,3345258796717459880927393157022775789674954756),(1348,94902890714777103984992275),(1349,115457138711701987275530287),(1352,141304223744096),(1355,262470491963612783758809481232),(1357,17047404663),(1360,96718788228420168709505071),(1361,792320313167218022068265410585),(1362,8377477000597060416286307802914836),(1367,13134604257418583777315),(1368,139104127590618),(1369,89464347826476211075424264),(1370,72846488485888830138253452),(1373,4103511359879034376755541690397597659153285136),(1379,10920940896786848178184),(1381,7261909810680061145035885890830374),(1384,1153054008711544992),(1391,130857454854307),(1392,1085498367583789219),(1395,3726688208735562776580),(1396,12752191527),(1397,59489889687644719326815724927050891286),(1400,77380144848958513820860591),(1401,13134604256868827963437),(1404,14056833363716612849684),(1406,37783101282034713109159961),(1411,11611177117),(1412,1040450275608436883),(1413,316950433269073896574368055341),(1418,2535568626940742411795582427889724),(1420,13134644787616005505069),(1421,9445818439364708245664),(1422,316950432235930107864447950873),(1423,14093889002892771991639),(1424,38690238382116454139396141),(1426,1507389),(1427,115154907193743536816980016),(1428,2596457949340253387774216989278256),(1431,3911101602428839280644),(1433,1148544910921769104),(1434,127006546272400),(1435,84628054252200188375670789),(1436,14497259725),(1440,3023169),(1441,792320314347832162433349648415),(1442,9887797121270665052173),(1445,107900798693559874546335769),(1446,2393611563733162676467502080901140),(1448,911162558709727164258098479149),(1449,886400735498763035597200875593),(1452,7969880750134456926341),(1453,103367511432038939215175750),(1456,127006345027734),(1457,792320315380849830560816037933),(1464,871548477895258300936769216537),(1468,38387564236874176417480720),(1471,114852638899398226503106620),(1472,32040113316027771239383056),(1473,96718788372538105631539217),(1475,114852675792886372848328764),(1485,15385161086951720919100),(1486,792319407653467450361688490009),(1487,114852675792886373519163437),(1490,1085496718316462281),(1492,3763342978062366261264),(1493,58492968715569064226871214046093844549),(1494,114852675792886372445421597),(1496,94902964501753399024525338),(1497,12953551001),(1498,84628386370167903153758228),(1500,2596457949339663019895266176401437),(1501,841837009925958029092501790740),(1502,127005942374550),(1504,10330613570577740537876),(1507,869295894830407824),(1510,9445602263834016809136),(1511,1581213),(1513,316950432235930115561096454169),(1514,12550865053),(1517,13614273655877214765148),(1519,2596457946921811353640012016230425),(1520,1026939476592099460),(1521,128657693253789),(1522,2576175539736601717350269737992240),(1523,309519165960682791220285775897),(1524,309517654065493480586231390233),(1526,12349391007),(1527,32040260867454665727688722),(1530,871548476862218111511356252177),(1531,122060220711059),(1533,1022576859829475533255791304749),(1534,15975497418159247638564),(1535,106115422945446),(1536,841834289289466077568756686868),(1538,13171538282360964087868),(1539,114852565058374337016070204),(1540,125908578640073),(1541,109961968427140),(1544,1144036915731415198),(1546,114852675792886372848066589),(1547,14020102025498287898709),(1548,4686035998007800537148),(1549,2089164),(1550,132507057733676),(1552,11611185298),(1556,3173047162755119988752),(1558,15385161086952794718293),(1559,2535558722513401704633035999641645),(1561,14093889002893308837935),(1566,141295700803680),(1569,138554573095021),(1570,13134644792563807723525),(1571,316950432715455378489612828717),(1577,1540249),(1578,101166211080339),(1579,1343641),(1580,38690238382116454139437101),(1582,2596457948433116220129686395174985),(1583,3346914528687052334258378611359752),(1584,7121298999746992775321),(1585,96718788498665283812302873),(1588,2596457946921626782606587886698528),(1589,1026932878649893029),(1593,3006801),(1595,747653619948109896),(1598,1603346895869878317),(1599,107598678099293235464388644),(1607,1148550411701772454),(1608,792315780876008606474164346905),(1609,1026939476592099493),(1610,101159297933335),(1611,720662262377971805),(1613,77380661380311127124738249),(1614,1040449174016123032),(1615,77380144848956864553296030),(1618,633898146455031147735266369681),(1619,1085496168426455241),(1620,114852675792886373586575437),(1622,15436791927),(1623,131950053400673),(1624,131950053400641),(1625,968378385838653572),(1626,905319193217540233),(1627,106692426240240859199438880),(1628,127558852591779),(1629,1148546563209601221),(1631,77380144857966264442298513),(1632,6789108968389319205000),(1635,132507057823962),(1636,106114550341785),(1637,4787228079226556281432398798012556),(1638,1040435979876450436),(1639,77380144848956864553558161),(1641,8560226109437932511365),(1643,63473233261631437767684383914425270348),(1652,15302557813),(1653,14497276057),(1655,89070710743172),(1656,118759605084310),(1657,118761685713049),(1659,85770296107069),(1661,1603350193733673005),(1663,972894628574675090),(1664,15369469996),(1671,13422633063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2465525 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99407d85ed01b9 0xcf40ae81e10d6a 0x20a43db876d11c2 0xe5445c80d1105e) (w 0xfec50f83c70b96 0x2a40b3800307b2 0x372068c4e50d1e 0x57435a82390baa)) (q (w 0x1d9c470833d0572 0x1d6403680970f32 0x1ac34484370eae 0x32432587e903ae) (w 0xc0d686e30162 0x139434780a902ce 0x1a8c29686a108c2 0x22a206cc6a5113a))) (q (q (w 0x34c51a807900c2 0x109c35284e504be 0x14b435086a307be 0x36436e8325117a) (w 0x233c4f64061804a 0x1e619e87af012e 0x1b421482fb00c2 0xcac06c89450dba)) (q (w 0x2a40b3810f0006 0x9446184e50d1e 0xf7c352889d08c2 0x1e2030c6a10d46) (w 0x1b8c4a281c500da 0x59c00180610c8e 0x230c272868f0152 0x1a9444e8461004a)))) (q (q (q (w 0x1a8435183df084e 0x189c06840618a5a 0xf04036808b146a 0xe7c64f819b117a) (w 0x11dc45484010192 0x124c2b2855d08f2 0xf7c21380610902 0x33435286a3113a)) (q (w 0x230c012810f0656 0x1cda03cc52d0d42 0x1e7c40f872b14ae 0x85c15c81a10f3a) (w 0xbec610822f0402 0xc195808d04ce 0x13940548167021e 0x372046c89d1186))) (q (q (w 0x1ad42ea80fb0482 0xae415d859b02ba 0x1e6446e876711c2 0x23419e87ad0f5e) (w 0x16b42e583951172 0x10041fd8a1f078e 0x59c00183d907c2 0x230c272868f0152)) (q (w 0x189c07f889d117a 0x1b4033808b146a 0xe7c64f819b0782 0x22a420184010192) (w 0x15942ae847908ee 0xf7c2408493084e 0x19fc35286a300c2 0x14b435080790d06))))) (q (q (q (q (w 0x94087832b019a 0xae411c872480c3 0x1cdc027828b0e66 0x27ac44e821d07e2) (w 0x48c03b800f0d4a 0x1cb43b6833d01c6 0x1fc405b87990f6e 0x121c51187e90fce)) (q (w 0x139403088af086a 0x59c00188c30d1e 0x26ec45f80250152 0x1bd4038400f8002) (w 0x26ec0b380031186 0x3e0008025001e 0x230c0f687af11c9 0x13e4dd88b30006))) (q (q (w 0xab4012800f0002 0x1bfc06f88c2801f 0x1b940b383410f5e 0xab4000804f0006) (w 0x2eea001c00f004a 0x245a007c0a90d1e 0x75451640258be6 0x2312027cac703fa)) (q (w 0x2272001c0010006 0xc16680618d4a 0xe00089bb1186 0x14e0d9805300d5) (w 0xe00080031189 0x17ec64888e3180d 0x1de4c582e680e3 0x246a03cc6130ce9)))) (q (q (q (w 0xabc151408d892e 0x65466480ea812f 0x3460d882a28193 0xa4415381b1039d) (w 0x4a4098899d05e6 0x366128800a81a7 0x22e444e8095112d 0x25645088a9110e)) (q (w 0xaac0ad8bcf0392 0x37619182fd0562 0xaac0ad8bcf0129 0x25619182fd0562) (w 0x1174092809f0015 0x25445d80dd053a 0x250c66581ce812b 0xff4097810d0012))) (q (q (w 0xe441ec83db0a0e 0xa4406e809513b6 0x25619383250646 0x22e444b81e31185) (w 0x37645088871166 0x3b206fc5071835 0xb4444d40e3817a 0xc601888a31126)) (q (w 0x67c033808b00a5 0x2f3c14880d3039e 0xaa2029c2b101be 0x156c2a6806b13c6) (w 0x4c404e818f012a 0x246c4ed80d9025e 0x23415880df08ba 0x11743508cba8117)))))) (q (q (q (q (q (w 0x2561798896811b 0x17fc41989b90afd 0x2762df82670382 0xbcc04580d900a5) (w 0x27444b88bb160e 0xe2c1ff88a9005e 0xda445c875d06fa 0x1a8422e808d07be)) (q (w 0x230c44386a50d46 0xaac15886991142 0x372029c0df179e 0x344192845514d6) (w 0xe441ec80d3039e 0xb8c06f8bcf13b6 0x8414b82f305ee 0x306a010c0530532))) (q (q (w 0x37c046802106fa 0x2c62010c0df08ba 0x9ac09e40538b7e 0xf641ee86248117) (w 0x80c1308220811b 0x1e4452688d701a7 0x17fc35a88710eda 0x5a426f82cf0d1a)) (q (w 0xae412286ca81b3 0xb541a340dd8612 0x17fc1eb40df82de 0x4fc36640eb8d1e) (w 0x4c208cc30b0576 0x1ef43f1412585d6 0x17ec16d86b2825f 0x4fe4108cfa827b)))) (q (q (q (w 0x1ea0b0c2e31119 0x16e44b741719022 0x2ae0558850833f 0x21bc05488eb0899) (w 0x209a0d0c4e50d5a 0x18bc5f2865b0cf2 0x6a63ae83de834f 0x180411383ed0afd)) (q (w 0x6ce1e1845a835b 0x214a0dec5ff1809 0xaec15c80f701f2 0xd840c98312838b) (w 0x6f467d41c986ce 0x2f43b741bd8d1a 0x4f20f0c31b03af 0x120f2c4df0de6))) (q (q (w 0x2fc23d41e78636 0x7c1ff839283db 0x7be26189d6803f 0x7f60dd81bf1195) (w 0x2e7c07380470fa9 0x80647086b4808f 0xf7a106c8e11299 0xc2c0a1421789e6)) (q (w 0x86e2478c2e8287 0x2405e82590549 0x70406c421d8562 0x5c63f5817081b3) (w 0x252a10fc2df0d7d 0x3dc15d422389b2 0x53e168814e845b 0xc4a117c5fb1089))))) (q (q (q (q (w 0xd8c1b382338506 0x3c625080f0846f 0x8e637c8cb7137d 0x280a11dc25d0ca5) (w 0x5cc2a3423f8a1e 0x91e0e5860e8483 0x22f2126c6070cd5 0x16541d142518b8a)) (q (w 0x9662ca865284ab 0x22f212ec5950749 0x169c45e42618c8e 0xa162d288bc84fb) (w 0x193a147c5ab1179 0x16540ef42918b2a 0xa762e488bc83bf 0x173214fc5c71179))) (q (q (w 0x190445e42bd8b2a 0xb0e32688bc8583 0x22f2164c6491179 0x76c45e42dd873e) (w 0xb862d088bc83b7 0x22f20eec1dd1179 0x265c45e42e3929e 0xb9e4c788bc85cb)) (q (w 0x22f2179cadf1179 0x18c445e42f795c2 0xc0e58488bc85f3 0x22f2182cb351179) (w 0x5f445e43079502 0xc265d288bc82fb 0x22f2185cb611179 0x292445e431594d2)))) (q (q (q (w 0x94e2ca82528643 0x22f2196ccb91179 0x333445e432f8fee 0xcde64d88bc866b) (w 0x22f219cc5951959 0x327445e433b9666 0xdde5de88bc868b 0x29c21c0c9891179)) (q (w 0x323c45e438b8b2a 0x8762ca821c871b 0x27aa11dc5950475 0x126423b438f8d12) (w 0x71616781c48723 0x26421c9c2b51265 0xe661b1824f0292 0xe763d388dd15d5))) (q (q (w 0x76c1798a1d0545 0xe8e15989c4873f 0x33221d2ca1306c9 0xeae1d18361062e) (w 0xeb6180815f0681 0x33ca1dfc3a104f9 0xac403f43c18936 0x7b616e81ec80ff)) (q (w 0xeac0c0c18112fd 0xf0e0e088748757 0x3a1e5c4e5185d 0xf4e34784e512d2) (w 0x16fc1ebcc050afd 0x33ea1f3c68f06de 0x2621f4c77d103a 0xabc14c409983a2))))))) (q (q (q (q (q (q (w 0x26f418b81de87d7 0xfbe05e895c87db 0xa5a1f8c1490549 0x151a1fdc2af05d2) (w 0x162a1ffc40b09b6 0x100e09c83150bba 0x151c2a0807d1701 0x103e16e827c80fb)) (q (w 0x259a20dc61d05f1 0x128c45944218c1a 0x10de38688b28847 0x22ca0c8c1911165) (w 0x129445944418e0e 0x11162a988b28887 0x22ca223c70f1165 0x62c459418f831e))) (q (q (w 0x112627e88b28317 0x22ca228c7031165 0x1404459445589fe 0x118e27c88b288af) (w 0x22ca213c4271165 0x14a445944658a5a 0x11d629588b288cf 0x22ca23cc5311165)) (q (w 0x1524459447b8a5e 0x10ae21588b288ff 0x22ca216c42d1165 0x10c445944a38a9e) (w 0x12962ac88b28863 0x22ca255c5571165 0x12a445944ad8a96 0x127624e88b28953)))) (q (q (q (w 0x22ca24fc49f1165 0x15344594497892e 0x65e0cb88b28967 0x22ca25bc5551165) (w 0x13c445944b989da 0x133629388b28993 0x22ca0c2c1851165 0x5fc45941838306)) (q (w 0x6660cc88b282ff 0x22ca0cac1951165 0x157445944cf8ace 0x138e2b088b289a3) (w 0x22ca274c55f1165 0x14ec29a44eb8aca 0x13be29d853689db 0x12c2219c53b0865))) (q (q (w 0x14ec0ce44b18a76 0x32603380c8833b 0x152278c6e713bd 0x12840f64055884a) (w 0x52e0a583f083db 0xeb20d2c2d70349 0xacc1d543ad8596 0x1c616b80708757)) (q (w 0x80203bc3d900ed 0x16ec04242018d1a 0x69e37381a6810b 0xf662548197099d) (w 0x25fc1f8c2c90ce5 0x5340cc84f980d6 0x1b0227dc4d1099e 0xb741c8445588aa))))) (q (q (q (q (w 0x13fe14f896689fb 0x1342280c4231811 0xf12281c42708c6 0x133416e8309020e) (w 0x1352184c42b0846 0x10b41e644d58372 0x128423d806b196a 0xb7424e83c48a13)) (q (w 0x10b40cc84ea878b 0x10b621683c68a3f 0x20da1d1c3ab0745 0x2f419a43ab80d2) (w 0xd7414b45218ede 0x149e0cc8a128a47 0x133a21bc43708a9 0x6c40ef4455884e))) (q (q (w 0x2282294c3170363 0x85a0a3c6fd028e 0x93210bc3830842 0x28408f424d8582) (w 0xa74184442181f2 0x231a184c2dd0722 0x61427c43918972 0x6a27cc4470332)) (q (w 0xf1426783cd142a 0xa7424e82dd09f2 0x644568401b8856 0x130c27743c585d6) (w 0xad464982988a57 0x14be15a80ec8a5b 0x14c601c8a131355 0xb7423e81dd0a11)))) (q (q (q (w 0xb9625480c305ca 0x11f60c884c9121d 0xe9621884a50749 0x14260c2819900d5) (w 0x286229ac49d09a1 0xc045a1453785ba 0xb2413083288a77 0x3e407d88ca8653)) (q (w 0x134c36384ba8a83 0x2de402681c50a82 0x1cc54580150232 0x15fc5f286870d0a) (w 0x31f45798aaf035a 0x16f45858b210f1e 0x1b9c2fb81c104d6 0x136485879905a2))) (q (q (w 0x71627183f709d5 0x13aa1fbc2d10d5d 0xa822a4c18508f6 0x25fa150c319018a) (w 0xb7c5688bcd0296 0x23640cf414b855e 0x162c1fa866a8a97 0x30c06489408a9b)) (q (w 0x111c58d40c981e2 0x15462ff86b28a9f 0x293a1d2c4470749 0x332407941c38386) (w 0xde42298a568aa7 0x1bcc5064453815a 0x111c0cb83648aab 0x15661048a968aaf)))))) (q (q (q (q (q (w 0x226a2adc5d30c75 0xb7c0b0455d9116 0x10ac33541618aba 0x157e27c890e8abb) (w 0x133a2b0c4470856 0x159621185638856 0x243c271842b095d 0x9b41318722895f)) (q (w 0x6540c1806a84c7 0x231437388c28307 0x159e2728b9a84db 0x22a22bcc447117d) (w 0x110c079457b925a 0x10c40474585832e 0x165e34382ba8b2b 0x166607d80f71245))) (q (q (w 0x166e15889510369 0x33ca2d0c2b119e1 0x117a2d1c2b1093e 0xe8414745a58276) (w 0xe34130829d051f 0x121c2ff8be8871b 0x111425b83648b4f 0x111c2848364888b)) (q (w 0x16a635184ec896f 0xafc11281170d69 0x207c3cc879110d6 0x1a342be881b104a) (w 0x207c02645ab85a2 0x2194438886b0f22 0x136168868d09e2 0x10d42418517060d)))) (q (q (q (w 0x11dc0ab84ee89e3 0x103a171c2dd05c6 0xb8a277c1db053a 0x290c67f42e38932) (w 0x16ee0c2897e8b5f 0xd820a4c14900d5 0x16ec1b043998732 0x23a2ddc44706c6)) (q (w 0x14aa2e2c1930506 0x108c1c8452b82a6 0x171e24b84588723 0x154e15a80390aa5) (w 0x3ca2e4c4df1295 0x232a2e6c4a9032e 0xbdc14745cf8d76 0x302c07745d383b6))) (q (q (w 0x32fc21940ef81da 0x2ec402285408867 0x5dc39d45d5859e 0x125c23b417782c6) (w 0x135c0e080ea88ef 0x112a075c6e9091e 0x5bc48b45d78906 0x10d462e45d989be)) (q (w 0xfa411845e9890a 0x9fe13f889687d3 0x9940ea854b1541 0x152e2d486e283ab) (w 0x4e22d4c4d7182d 0x2c7a2f7c3150bba 0x60c27545f99216 0x50628c81408307))))) (q (q (q (q (w 0x183628c81370a89 0x8e22b7c56f0bb5 0x1254156817504e6 0x8bc48886b28473) (w 0x9ac199422f8bf6 0x176e0c881248667 0x19d4487847512fd 0x1ad2307c44709f2)) (q (w 0xf7a308c68d0bfe 0x122c5dc46178582 0x186637481690a2e 0x23fa1ecc42b07b1) (w 0x10d437485170906 0x5860b082968c37 0x13e41ec84bd09d5 0x14b230ec42b0952))) (q (q (w 0xddc005452d893e 0x3c406181ed006e 0x60a0f6c8a9115e 0xe41e741838856) (w 0xb6c1064621885e 0x185630a88968c53 0x266a123c247112d 0x225a318c1cd053e)) (q (w 0x10a444b41cb8396 0x1536309854c8853 0xa7427c463784a2 0x17dc42244f98856) (w 0x18ee1358b508c73 0xc5217ac2f5112d 0x172c33a463d85ba 0x153c44b46418856)))) (q (q (q (w 0x3be5ac80ee8a9f 0x10f404d87fb08e1 0x10f614680f90142 0x2aca238caf90d69) (w 0xb7c1cc40298052 0x19161888bff12aa 0x225a174c2e9112d 0x8a444b42ef85de)) (q (w 0x8ae11588968453 0xbea305c60b112d 0x8d444b42fb8432 0x187e30f8896846b) (w 0x85202cc059112d 0x86414342158432 0x73e10c81ce850f 0x188a312c2190c49))) (q (q (w 0x86402f46238432 0xa06140889680bf 0x225a13cc279112d 0x278444b427784ee) (w 0x192651988968c8f 0x225a326c761112d 0x251c44b464f9842 0xc610c80308ca7)) (q (w 0x236a02ec21900b9 0x864046465d8432 0xfee1fd8896811b 0x225a10cc2190755) (w 0xdb41f240d581aa 0x1a342c040b7816e 0x1a3413980248757 0x5c60b88a22804b)))))))) (q (q (q (q (q (q (q (w 0xf9621c80a5089d 0x72221cc5b916a5 0x7220c0c3630302 0x60616f81810466) (w 0x274a0e4c2db0b4d 0x48c039841f01ba 0x8ce16d861881bb 0x6661898199046d)) (q (w 0x1daa03cc42700f1 0xbfc39d804b0412 0x8de11382210602 0xc4e2ff82db0401) (w 0x17cc4ef882118fd 0xb5c10645818d1a 0xf6622383d88cbf 0x8d2330c2b11441))) (q (q (w 0x109c06a405b80b6 0x23842ff86ac846b 0x12de17e84b6884f 0x1542331c2df18a5) (w 0x19c2a9455185ae 0xe0c253845a8aa7 0x111c0cc85ba8cd3 0x19de24b80fe8333)) (q (w 0x155233cc5c10aa9 0x64444745559682 0x108c27c85628323 0xda424483ae8d07) (w 0x1a2e20a822e875f 0x19e613585fb0cf1 0x13aa34fc449111d 0x223a35cc4cf1822)))) (q (q (q (w 0x14c4064418b8316 0x126460440c983ce 0xb241418bc683cf 0xe761cb839c8a63) (w 0x22822a9c5530609 0xc45046bb8002 0x80c2cc46bd910e 0x10da15cc2b91762)) (q (w 0x10de30483df05da 0x12ae28484ab15e1 0x52221bc69b086d 0x52615182a503ba) (w 0x1a6446284370d75 0x14d62668534886f 0x19d433882bd0591 0x10de34e84368b33))) (q (q (w 0x195422386bb1879 0x24065830a8c13 0x68e2b881a28013 0x662142c1dd0509) (w 0x16455a419985be 0x129c2a940598a0e 0x1e2430e83de8617 0x154e223842b049a)) (q (w 0x133c01d85371949 0xb7424e82e5079a 0xee21584f9088e 0x27c05e80c71109) (w 0x19345094537898a 0xbbe177827f18c2 0x9322b8c0c7013d 0x22a2219c2c10866))))) (q (q (q (q (w 0x229a30ec8bf0b82 0x22e234cc5b90b6e 0x117234ec8a90b7e 0xfac2c486c1897e) (w 0x12c2ac46c5998e 0x22822acc2270442 0x1b1634e81b50d8a 0x15c2364c2d11139)) (q (w 0xd340eb46cf898a 0x11620ebc4b11766 0x240436781d7097e 0xd3452141d78b1a) (w 0xe041d082af0d7e 0x1634480858b1316 0x1b140da88a103ae 0x75e34e8d0f0b5a))) (q (q (w 0x116405e80c70961 0x240426284bf013e 0x1a742d686c50b1a 0x1b3c219898a8d9f) (w 0x1b142c5838903ae 0x75e34e85ad1a1e 0x25fc1d0847b0ced 0x262c160866d0272)) (q (w 0x27a219c4470b16 0xb240358109018a 0x183c1d084310272 0x75c21984b90b8e) (w 0x16340da88a11202 0x1a742d68d0f0d8a 0x122c18340c58c3a 0x10043fc41098a2e)))) (q (q (q (w 0x1c2c176893a83af 0x2ac2183c1b51142 0x22e41c184ff09e6 0x31418388bf0b7a) (w 0x177c36081a8860f 0x16f445c838309fe 0x331a0d4c0c5117e 0x10ce1c184ff0d82)) (q (w 0xb4c30c89f7115d 0x11ee4438bcf111e 0x22bc44782d30c31 0x221c23d80a309ea) (w 0x228415786528147 0x28c44e447b836a 0x10cc45c868d08f6 0x230c46280c50352))) (q (q (w 0x28e0da88a1060e 0xc1c0d48433011a 0x2f3c447447b818a 0x1a34168861909e7) (w 0xd741ac83f089eb 0x10145ea8125024e 0x75c2ef8625084a 0x8cc44784f5113a)) (q (w 0x230c45c868d183a 0x10cc23d82e3115e 0x6d445081a9110e 0xc1c2d688c5018a) (w 0x1a3411984f2824b 0x22840d484331172 0xc1c46180c5036a 0x248a093c8af118a)))))) (q (q (q (q (q (w 0x5cc26584db0ba2 0x151429f860d07be 0x189c3378409084a 0x21e43668c33163e) (w 0x1ba43d388fd101a 0x13ca0b9c48b0a2e 0x189c2fc880d16e2 0xe041ef84250cde)) (q (w 0x145c374846b072a 0x5ce13f81730916 0x117a02cc37d00b1 0xedc204853f098e) (w 0xb041c0866f077a 0x2dc4447805907be 0x16624585170dd2 0x10ec66b85fd1951))) (q (q (w 0x22e4346865502e6 0xf7c2e885170866 0x2c7c313866f084a 0x242c470827f0dd2) (w 0x9fc02c880d101e 0xb8c54d88af024e 0x228406288c50b5a 0x6a418388c3036a)) (q (w 0x28a02cc125110e 0x28e02c8887024e 0xd418184ef0015 0xb24035842f079a) (w 0x126427e83210a66 0x16b402c80a305ba 0xa5a01ac1a9018a 0xc2c01a405985d2)))) (q (q (q (w 0xd606281b51142 0x22fc2de8c091171 0x55c15782a48147 0x1ae427581258632) (w 0x6a4184844709f2 0xd421181b51142 0x111c3414127818a 0x49c21580a282e7)) (q (w 0xd606280350846 0x25aa051c1c71291 0x19ec40682fd055e 0x5a41198b711252) (w 0x49e374848b0a2e 0x49c0d4cbe3111d 0x22bc280845d098e 0x192444388c303ce))) (q (q (w 0x260c3498669028e 0x16dc45c88bf0706 0x31445080350b66 0xd60da88c50b5a) (w 0x16ea062c42f199d 0xabc2238ad10a4e 0x12a40078886824f 0x11d443584eb0fd6)) (q (w 0x1a3c2f28cc70d6a 0x25a0ebc4e50856 0x181c11d82c184b6 0x14244bf86410ce6) (w 0x6162158447030a 0x8ee24e84cd09d5 0x75c44384a90d71 0x1fac11d88af001e))))) (q (q (q (q (w 0x179466386b510d6 0x75e272842b0d1e 0x243c0ab81590551 0x25fc13d81b10a16) (w 0x75c320858d04a6 0x111c0a388c3021e 0x75e45681850856 0x25fc13f810500b9)) (q (w 0x40432080c5000e 0x4aa02ec2eb088e 0x331c264847d0986 0x111c44782eb00ba) (w 0x9fc320405d8856 0x1740eb82db0c2a 0x51c4618447030a 0x72c174805a80bb))) (q (q (w 0xd9202dc27f0c92 0x189c36582fd055e 0xd445f641058cda 0x25fc13d81df15a2) (w 0x27fc432890b020a 0x1a4c087805b05b6 0x51c46186e90d1e 0x31446284f3058a)) (q (w 0xbf4157836080b7 0x151c406890b0d96 0x10245d988870922 0x306452188ae820b) (w 0xb1c1a9834b0257 0x19d43368627020a 0x4160ad86e909ae 0x41413d8359178d)))) (q (q (q (w 0x22b434980c500b6 0x51c461803500ba 0x16dc45f81b51142 0x16e2d68101118a) (w 0x3161ab835b052d 0xa5a082c2af06bd 0x148c0824185869e 0x4aa062c0c5030a)) (q (w 0x314163834d06aa 0x174456810100b6 0x51c46185ad006a 0x16dc45f81b51142) (w 0x14ac04f405b918a 0x2fe2bd80bf144a 0x1a140398bfb14f9 0x2f4c11181231002))) (q (q (w 0x223c44e81690152 0x219426b82eb05be 0x21ac3f588710eda 0x1ba42d4886f102a) (w 0x14a415340c58922 0xabc0638a43052a 0x22bc05f8887018a 0x2fe46284b51832)) (q (w 0x41616886a91139 0xa5445040bf817e 0xad4064412b836a 0x22bc09580c5110e) (w 0x2fc48081051832 0x179430a8cc7096a 0x51c461805d00b6 0xd42d688ad117e))))))) (q (q (q (q (q (q (w 0x22844628693074e 0x16a202dc1b50b6e 0x2034432853f0cb2 0x16b4241851709e2) (w 0x334a02ec4d70dda 0x100c2c5858f0cca 0x2fe19082dd070e 0x13042f08ca70c79)) (q (w 0xcb405f800b17ee 0x158205fc2dd0642 0x1bf425f88c30c36 0x20c426087b90736) (w 0x1e241c085c307be 0x189c1d385730caa 0xc52062c5ad0272 0x231409c80c50bc2))) (q (q (w 0xd445681b51142 0x16b402d80bf115e 0x32615985cc818b 0x221c2438b1d09e5) (w 0xda41dd88ad0192 0x9b444e858b00ba 0x1bf435385df1186 0x6d445088c507be)) (q (w 0x2fc4578035115a 0x22fc06285ad00b6 0x65c25480e28193 0x176c44783d3110e) (w 0x9b42f2805d055e 0xbe420284011186 0x228446280c90836 0x22bc01a88ad036a)))) (q (q (q (w 0x22fc2d6805b017e 0x121c4f484f280bb 0x10d404f80bd110e 0x227437e88c304da) (w 0x22fc02e84c50d52 0xd445681b51142 0x16b402d80bf115e 0x130425f855e80bb)) (q (w 0x111c215824d07be 0x156c35640c98f12 0x135c37489f50496 0x1bf4461868f0c36) (w 0x23f443c87f511c2 0x1efc06480e39496 0x17432a85c31062 0x15cc46280c5072a))) (q (q (w 0x22b40da88a1074e 0x16c05f88af006a 0x1954071405d8b5a 0x163a062c8ad0192) (w 0x31445740c99202 0x20c43dc87bf0736 0xd446286550b86 0x6d445083a70ae6)) (q (w 0x3162d6805b017e 0x1a403383050011 0xc5c04b4009862e 0x228417085dd0ca2) (w 0x16c06285ef036a 0x18c400540e38b5a 0x16b402d80e305e6 0x178432840e380ba))))) (q (q (q (q (w 0x162c09d82f30012 0x31407180bf0b1a 0x6d445085ad00ba 0x6d442e400980b6) (w 0x331c262809e80b7 0x2243b7834d0cea 0xa0c4808661017a 0x1fc18288390326)) (q (w 0x13142b888ae80bb 0x2fe2f28cc717d2 0xfd431b85310ce9 0xda458e86e50b16) (w 0x240405f858b002e 0x22a424982af07d6 0x227402e8887115a 0xb1c17582df111e))) (q (q (w 0x18740da88a10b5a 0x16c0048d0f006a 0x5e0a388c28013 0x10c433a40098012) (w 0x25da02dca130692 0x1a6c38582f109ee 0xb1c2d3888e80bb 0xabc56883c50a9e)) (q (w 0x6c46188af088e 0x1a7422384f9086e 0xd445681b51142 0x22e42de88bf0b66) (w 0x17446140bf8012 0x17626c84d7111e 0x372062c6fd1185 0x242c3b68bdf0a36)))) (q (q (q (w 0x15d41ba89130f32 0x219443886890d02 0x2c740b482d30152 0x1ba42488c1513d2) (w 0x2fc02e80c509e6 0x1a741d388c5113a 0x33a445681b51142 0x22e42de88bf006a)) (q (w 0x43c0b040bf8012 0x37645082af056e 0x32cc2178cd30525 0x5c445782dd0ffe) (w 0x37444781690152 0x17437481dd03b6 0x314188895517fe 0xb7c45682af024e))) (q (q (w 0x111c00d40dd9142 0x22fc06e80be8037 0x33a445c85b30b7a 0x6d401a80090d3a) (w 0x2f5205fc5ad118a 0x221c0da88a1056a 0xe8c45f40dd817e 0x228400488b90b7a)) (q (w 0x38e05f8887036a 0x3064457857b19d5 0xe9c46282d1020b 0x182438588c305de) (w 0x6d4450869d01c6 0x16f445f8035115a 0x2fc44380091172 0x228417580dd113a)))))) (q (q (q (q (q (w 0xad40c040dd836a 0x1f7400f83c881c7 0x10bc0c980390506 0x1a7401a85ad060a) (w 0x22fc05f88870b66 0x228400488b90b7a 0x55c076401f836a 0x10ac25484eb0d72)) (q (w 0xb744578c1909f2 0x38c44e82d3003e 0x22b434e88c5018a 0x16f445f85b3006a) (w 0x37444780091172 0x228405f8887056a 0xb4c082401f836a 0x22b434e83a7118a))) (q (q (w 0x223c05f8887006a 0x1c2c461860901ba 0x22fc0da88a1003e 0x2600488b90b7a) (w 0x2400fc6631139 0x6d445080bf110e 0xb4c00f88a08013 0x784005401f85b2)) (q (w 0x306a01ac8b90c62 0xd40e3858f06fe 0x16f445c80090b5a 0x71c14c4035917e) (w 0x72c1f782fa817f 0xa5c05f800b0532 0x18c408786ab0012 0x22fc01a85bd1172)))) (q (q (q (w 0x98417b40358562 0x188205fc009006a 0x315c05e833b0276 0x24c406ec5a10562) (w 0x16b40048035017e 0x4ae158833a820b 0xd42d680bf01b9 0x1bdc63440bf8012)) (q (w 0x152c45082fd02de 0x179409580650506 0x984339833704be 0x90c2ac830e81bb) (w 0x88448688c9028a 0x1edc3c888150686 0x245c438886f03e2 0x1a3c00486c30d66))) (q (q (w 0x22e20b0c16f09ca 0xa040b085ff0b16 0x1b942d6825f0cce 0x1b400487051142) (w 0x1d24125834282c3 0xdec2b6820b04ca 0x1f7c3de871d0e4a 0x146453e841f0fc6)) (q (w 0x243446483e3015a 0x2054225844f07ca 0x21b443787b70fd6 0x1acc433887110d6) (w 0x1b40b0866f0bca 0x1a3c13086550b5a 0x5bc372843509ca 0x4ac00487051142))))) (q (q (q (q (w 0x16b41de83b901ba 0x2401a801f074e 0x24b4240810509ca 0xcbc05f84a90942) (w 0x227200fc009006a 0x11b428886a5150e 0x99c3d38791072a 0x193443288710792)) (q (w 0xdd445f86b3085e 0x16f42ba83790aee 0x120444780090b5a 0x24c426b892d086a) (w 0x1b41b484a90dee 0x32445c40358072 0x198407480b1006a 0xac4072833b0072))) (q (q (w 0x7c44780090b5a 0x2b41bd403586d2 0x40a05fc44b089e 0x1cc0918121014a) (w 0x24342a38519083e 0x1fc43f5876d1022 0x1dac3b187e1017e 0x11c07387bd0fb6)) (q (w 0x10d45d681e5173e 0x1bdc16d84d70d1e 0x1354110404782de 0x98c2f882070bb2) (w 0x1eec3de87d10e2a 0x2b428c83e306f6 0xf9448685471192 0x1fac40a844b089e)))) (q (q (q (w 0x21c4435886f0f22 0x10d437b816f008e 0xb6c15b84d70d1e 0x22840188034808f) (w 0x2c02885c50d4a 0xcec01c842f0cc2 0x7c44782b101ca 0x2445f82610ba6)) (q (w 0x70467d8a7518fe 0x207c2ff86ab0942 0x12a426b87eb0896 0x1a3c49684350902) (w 0xe466040319262 0x78405e833b05f6 0xa5c62b8901043a 0xc460c88b9118a))) (q (q (w 0x24c444e86ab05a2 0x315a018c2b10952 0x19ba01ac8b90396 0x22fc194829d085e) (w 0x8742c082a50676 0x2f446286f70b36 0x8a43278c191142 0xb4c174822b0372)) (q (w 0x227438f8c5318ae 0x12a401880350562 0x87432740319262 0x654079405198ae) (w 0x4c444740398072 0xe62548038814b 0x310c61e826101a9 0xdbc2728b150be6))))))))) (q (q (q (q (q (q (q (q (w 0x1a7445488ad0112 0x65401c84430cc2 0xb1c38f80350ae6 0x230c450859b0456) (w 0x1aec462833b132a 0x12041588c5305d2 0x315c32780bd0b42 0x1b54338408980a2)) (q (w 0x9cc20488bf04c2 0x1edc40a83430a8e 0x305426f887110de 0xbf404486f702de) (w 0x23142d082a50902 0x1aec450889d017a 0x104c114864f0456 0x314c62b82c705d2))) (q (q (w 0xd434680510e3e 0xd64ca88c30562 0xddc0ed80c30719 0x19d415e826080a3) (w 0x30f421880d50113 0x2b645f8065118a 0x7e2d9801f0d39 0x231445f86a31839)) (q (w 0x32625c8458817f 0x311a044c0890ce1 0x8dc19e40dd84ce 0x8043d8816709a6) (w 0x1df43bf888f0f16 0xbc45682310042 0x99c35d88c50006 0x39645082d70bfe)))) (q (q (q (w 0x144005801d0065 0x39444382b1032a 0x193c0dc86a5113a 0x1aec46289011172) (w 0x1014047401d80da 0x190c44383df032a 0xfa43398023005e 0x224046801d057a)) (q (w 0x1aec46288a11152 0x1aac48088b90c9e 0x325c447401d8c12 0x110c45683cb185e) (w 0x1a8c08680f30902 0x7404180870d4a 0x22e434e88a90862 0xb5c35d88c51202))) (q (q (w 0xac403288a10c9e 0x1df4021401d832a 0x197c0428b630067 0x10e13388bf1962) (w 0x1bdc32f803301b9 0x6e41588043003a 0x193c133869d1152 0x7648088b91142)) (q (w 0x221c019c0e500c1 0x22a40dc806d003a 0x1aec46289011172 0x2934019401d8c9e) (w 0x843be888f0f16 0xc01788ad0462 0xb5c2ff86bb118a 0x26419d40219142))))) (q (q (q (q (w 0x8444382b10546 0x22a40dc801d128a 0x22e4450864f04ce 0x7635d88c51202) (w 0x15cc454869d0435 0x2a22019c4d705a2 0x248c38e8209051a 0x7a411040438e46)) (q (w 0x8141458aaf035e 0x2312028c1c10ada 0x1dc1ef406188ca 0xe441c185cb1306) (w 0xf441ea86048107 0x22622888c4810b 0x2ed407080931851 0x82453c408d805e))) (q (q (w 0x2a840bb89230e6a 0x17ac1a381631706 0x37c51b853b1246 0x266137833f05fe) (w 0x188a03bc3db00ed 0x72c3ae82170d42 0x18742db82e709fe 0x37e00485ad117e)) (q (w 0x37c35180770425 0x48a004c0090b5a 0xa9206fc0a902d2 0x39615780970732) (w 0x2312073c4b907bd 0x118c1ef410388ce 0x436180822c820b 0xa3a091c44308bd)))) (q (q (q (w 0x33dc359412b8a02 0x39a098c4c70892 0x420b0c4591672 0x124c05540118d1e) (w 0x5be128824c8157 0x318a0b8c2af0c89 0x1a4460041778dea 0x61614f82e48303)) (q (w 0x18ea0c1c4a90305 0x16f431c41958b7a 0x6d634b8438835f 0x37a00dc3090035) (w 0xb2c08640df89b2 0x75e2438be8821b 0xcca05ac0b50879 0x1a5c1ce41e18b6e))) (q (q (w 0x7c6223855e83d3 0x240a02dc34d00b5 0x1a4c0d3420185aa 0x68634781a0834f) (w 0x1762102c69108a5 0xab40ea420785b2 0x9637a802483ab 0x7b2105c5ff0b55)) (q (w 0xb3c15c41ed8566 0x23624a808c8427 0x231210bc6a11189 0x1c04462421b8d46) (w 0x8a636a88c48447 0x2312115c7051189 0x1b74462422d8646 0x8de37088c48463)))))) (q (q (q (q (q (w 0x231211dc2611189 0x192c462424b8c86 0x94e36c88c4849b 0x2312130c31b1189) (w 0xc9c46242638586 0xa0619288c484db 0x2312145c31d1189 0x1104462428f863e)) (q (w 0xa9e23c88c4852b 0x14e2154c6e31189 0x1b0c32842b78d86 0x96636182588573) (w 0x223a161c507111d 0x62444742cb85d6 0x61e0c3888e8313 0x223a0bdc17b111d))) (q (q (w 0x115c44742d18992 0x63e0c7888e85c3 0x223a0bfc17f111d 0x4a44474095812a) (w 0x4b6096888e8253 0x17a085c10f0215 0x43c0cd405f821e 0x676087819c8337)) (q (w 0x8ea087c10f05f5 0x12b43388675057a 0x182c06a42bd8846 0xb9601b80f285c7) (w 0x117a175c4350bad 0x12341d842ef8d3e 0xa742ae42f1872e 0x30c077845a85f3)))) (q (q (q (w 0xfca061c8af0936 0x180426e804b06da 0xb4134816c81df 0x9a636488c282db) (w 0x86c17dc21707bd 0x22bc0eb888685ff 0xb4c184c8c3060f 0xa4a187c8c3113a)) (q (w 0x5660ac8183127e 0x60e215829d079d 0xf7a149c2cb024d 0xc5625f84010bbe) (w 0xd9c13d815912fd 0x5660cb82cb0b76 0x65c27581570a5d 0xa3c145806a82af))) (q (q (w 0x287c0d985848517 0x55c25e897f0a1a 0x65c254815909d6 0x10ac2238437056a) (w 0x6ce030847682af 0x8da18bc0031159 0x13ac33884bd056e 0x1c5f042b7862a)) (q (w 0xc6e4ed80a4800f 0x160a18ec69f08b1 0xc6c177431f8ad6 0x14dc085809e85df) (w 0x98414a83648647 0xc9e262810a864b 0xca6141822b06c9 0x9be13785551921))))) (q (q (q (q (w 0x7ea077c40b01dd 0x1c741cb81d30346 0x111c27540bb8176 0x9e42cc41a3832e) (w 0x2a8c04641d380d6 0x32d414080d083f7 0x34617280f3039e 0x61c03582810291)) (q (w 0x19840ee8cb4865b 0xa92197c2b118aa 0x9840724333845a 0x1174211831a866f) (w 0x25fa18dc31d0d3e 0x6241b18367051e 0x62611582b50596 0x195a15bc2b7099d))) (q (q (w 0x1774190431d810e 0x276c0f781288677 0x1a7c22182ee8253 0xbe418a84fa83df) (w 0xbfa177c42b053a 0xcfe115829d07f2 0x196c09b824900e9 0x21341a3808b03fe)) (q (w 0x83406e87af0efa 0x17fc45f8cb10b7a 0x1d613381c105ae 0x8c330801d18ad) (w 0x62c454836f013a 0x7645c80351142 0x22e16882e105f5 0x62c254842b099e)))) (q (q (q (w 0x27606680750c12 0x1c271811b0251 0x1a7c22181ef0246 0x182404e801d115a) (w 0x22e401a88a100ea 0x1e0b2818b019a 0x9cc2bf8b4b1151 0x108c0dc83690b7a)) (q (w 0x117444388bf1886 0x228404a84590536 0x22e435e88ad0d3e 0x63c08a81d2803b) (w 0xc6c21184a502fe 0x182434f809508b2 0x26ec35e801d115a 0x44444e401d800e))) (q (q (w 0x276211845880eb 0x22e40e080211151 0x22b434f809d01bb 0x7400386bd110e) (w 0x7ca003c9bb1186 0x1c00ec8a1006a 0x2f41408334822b 0x207c076806b19f6)) (q (w 0x21ac25482e50072 0x62c2f485511152 0x7e2076ccb1117e 0x13a4011825315d2) (w 0x22a425480f3099e 0x70407684c703d6 0x1df40c582d704ce 0x197c42681af0812))))))) (q (q (q (q (q (q (w 0x3b665888bf0b7a 0x22b434f844308b1 0x168c45788a101da 0xb403983b481db) (w 0x4c270889d150e 0x60422580110236 0x1e443e588eb014a 0x1e3441288230082)) (q (w 0x22a41b784850afe 0x17fc34681c10d3a 0x158a008c4351172 0x31ac62b40138952) (w 0x22b4221812308aa 0x182404580130022 0x166c2d188af01da 0x99c15588b90316))) (q (q (w 0x45445082d7000e 0x594450800703e6 0x3540d583de800f 0x9e460e82bc8023) (w 0x42009c2a70206 0xaa410d821704da 0xb8c21483de8023 0x22e10d83de805b)) (q (w 0x18424b850305fd 0x41c0d58406814b 0x204016824b07be 0x10ac0a6819b0206) (w 0xf0c55d40818aca 0x1e4440f81f7035a 0x21c4435877d109a 0x4f4213816b02be)))) (q (q (q (w 0x1a442de86f5004a 0x99c0e084e505b2 0x121461740d58bfe 0xbe41fe862481db) (w 0x8ec14e818302fa 0x3b445484a9037a 0x7dc0ff81d10046 0x139435583130efa)) (q (w 0x3b645c80350382 0x22ba00fc01f1171 0x22fc00f80ed0b46 0x22e401a826701aa) (w 0x22b4450800705b2 0x35446140ed82ca 0x2a4404488bf006a 0x22b4450800701da))) (q (q (w 0x31cc31f40d59172 0xf0c02b8245083a 0x293411081ad15e6 0x21c44358791103e) (w 0x8bc42681790aa2 0x1a4427283130dea 0x16f416a82670382 0x22b445c81650bee)) (q (w 0x15e4508007006a 0xd4088810f052d 0x15c45f84370556 0xc443800701aa) (w 0x39a02bc8a1115a 0x44408740d588c6 0x1c01a8c5301db 0x22fa08ac1650d56))))) (q (q (q (q (w 0x2972091c8c3086e 0x221c0bb87af11c2 0x4a616c85f30dea 0xaa410b801302c1) (w 0x2b4035401380ae 0x4c136828104f2 0x22fc05f823b05f2 0x8d41ef4013987a)) (q (w 0x86c10b82a7183a 0x118c22f40ad8552 0x108c06483df020e 0x2fe45781b51152) (w 0xbc2468331033d 0x40c08280808193 0x204281808a8103 0x32445480818846))) (q (q (w 0x2fc417872d0f06 0x59c05686270496 0x22fc05288af110e 0x40c008408b987a) (w 0x9b40358431005a 0x39c26840118502 0x6d445484230a06 0x44313824b046e)) (q (w 0x1ac3d6843111ba 0xbf41368281067a 0x22bc44381670116 0xb661e88bf014a) (w 0xeca008c0110159 0xe5c17880e1016e 0x1cb43e5802f091a 0x994138882f105a)))) (q (q (q (w 0x16cc454802d036a 0x44313824b0102 0x29445780130ad2 0x59c02b88b9117e) (w 0x1c4508115110e 0xc542d24011987a 0xa6c21182f90cba 0x4442e9810f01ba)) (q (w 0x4444386ab0476 0x30f445f80a505b2 0x228445c81150252 0xbfa009c057000e) (w 0x8c1e3802d86fa 0x1e0c211842b03fe 0x97401088251152 0x29400985b319f6))) (q (q (w 0x440e08267117e 0x4540948887187a 0x228416c80571172 0x228408a81f3000e) (w 0xd4443400782ca 0x4e16583368023 0xc12010c007052a 0x15fc1b788a90072)) (q (w 0x1ad40de886b103e 0x17fc16d82b5003e 0x22e400888870382 0xcda011c4e5000e) (w 0x1c14a805785d2 0x127428f8a3a8103 0x6f445781dd00c2 0xabc13080970392)))))) (q (q (q (q (q (w 0x17fc16d83e71152 0x139401180810382 0x22e467488c3115a 0x8e0108007052a) (w 0x9dc045c0c10edd 0x65c13082b3064a 0x3cc65a831c814b 0x14bc12780c107d6)) (q (w 0x9841598365012e 0xa5444381970886 0x16ba056c023000e 0x8ec15440b7892e) (w 0x2dc0658219054e 0x14241f583650cba 0x25c14a81db03ba 0x1c13082af054a))) (q (q (w 0x1a045978aca816f 0x1f0438e828d0136 0x12408e8117005e 0x15bc11381f90faa) (w 0x26e3c1879104d6 0x89414680490e39 0x21fc3b582090416 0x1e4404d86fb1102)) (q (w 0x134c27388dd0266 0x2c8440d8825103e 0x15a467d85b3037a 0x22740e880b1016e) (w 0xabc0b88097054a 0xb6c05680cd04c2 0x230c04081c10bfe 0xcac45c80210046)))) (q (q (q (w 0x1152003c007052a 0xdbc238402188c6 0x1a3405484e50926 0x20621882b68047) (w 0x1ba003c9bb000d 0x74417581f506ea 0x90c00282a3115e 0x2d8c113822105fa)) (q (w 0x1edc3c887830fd6 0x21c443582b102c6 0x1544443820714c2 0x135c37b85ff05ae) (w 0x440e082670d22 0x22b400388b91186 0x65445f406f9142 0x2ca04dc6270476))) (q (q (w 0x17d439380fd0a2a 0x210c42088490e3a 0x31144bc81950c7e 0x21b43cb886f0b7a) (w 0x219434880510a26 0x80c104886b103e 0x154443887910442 0x17fc13386f709ae)) (q (w 0x4e2056c1c105ae 0x1204018867f1422 0x3c407980b1115e 0xbdc005803701d2) (w 0xcbc05688bf053a 0x166c088889d0066 0x144c04d88650f4e 0x17fc348886b103e))))) (q (q (q (q (w 0x135c2a8886d0f2e 0x221c45c80070dee 0x228400e82ab115a 0x232200ec8c300de) (w 0xc0445780430906 0x2274024804b00a2 0x1e640028111030e 0x89c437881510ca)) (q (w 0x88412182fd0d22 0xd0c0e085ff0f22 0x56c13388710f6e 0x1544435881f05ae) (w 0x22e400386f709ae 0xbf40a4888700da 0x1edc40f834319f6 0xb5c2a8887110d6))) (q (q (w 0x22b400384d70dee 0x99c155801d02b6 0x22e4450806f0022 0x2fd4543401d9186) (w 0xc64578bab0912 0xc201bc4a701a1 0x5422e88a9098e 0x6b42bf867f06d2)) (q (w 0x205401b869d18b2 0xcb43d38791103e 0x2194438886b10de 0x43c1fb80b90f1e) (w 0x99c2ff8111113a 0x1bdc45c868d0022 0x2c94629859b000e 0x6e415883c11142)))) (q (q (q (w 0x230c443801d18ae 0x15a45d481c2802b 0x207c557857d0e3a 0x21ac18087230f06) (w 0x35c132827110e2 0x5d434687f313e6 0x7616686f7055a 0x5d43db872d03f5)) (q (w 0x1e642cb4031855a 0xc041b487ad0756 0x248c263845d0a76 0x20944388b870d62) (w 0x31c04f80f50062 0x12c4132827108c2 0xe9c0178c93139a 0xab40ba868d019a))) (q (q (w 0x17f42f682cd0dee 0x22e40dc8091003a 0x143c07f88ae806f 0x151c2a184810916) (w 0x1f5c39387e5083e 0x1edc40a8aa31542 0x5d4358887110de 0x1be16686f7055a)) (q (w 0x1bc263802d08b9 0x17f401b88a9005b 0x2440dc868d003a 0x22e40038afd0c9e) (w 0x2461f082fe806f 0x26e3468afd00de 0x11743ed8369063d 0x26c26384db0996)))))))) (q (q (q (q (q (q (w 0x21ac180881f0e4e 0x27cc06b826504e2 0xab40ba868d0fe6 0xb204dc2cd0dee) (w 0x1a742df809b0bfa 0x44444e8afd006e 0x25414d81b90c9e 0x22b445c868d000e)) (q (w 0x1c45c81e30006 0x2aba016c0151142 0x28403e87190bda 0xffc5da808d166e) (w 0x137c34685bf092a 0x3e410740378e76 0x744f7867f0d0a 0x1f5c43284df0afa))) (q (q (w 0x21c43db83ad05b2 0x21ac40f8aaf055a 0x26b434686f7182a 0x1c8c435881f155e) (w 0x1edc55087d7075a 0x21c43b68421055a 0xb6434686f7182a 0x205a00ec17509be)) (q (w 0x248c07d8121168a 0xb6426f85ed0bfa 0x1bdc60a88710eda 0x1f639d87350d1a) (w 0x2c2e484810709 0x205426f806f083e 0xeb439387e510de 0x1edc3eb82ad1542)))) (q (q (q (w 0xb6437b8c1510e2 0x8ec17980911152 0x1f400e85ad0b66 0x1f5c1d68aa1006e) (w 0x1cb440f8815173a 0x21c4435886f0f6e 0x22fc088889d182a 0xb6401286f70d1a)) (q (w 0xab426f81751172 0x7600188ad000e 0x7413385ff040d 0x228415686f7005a) (w 0x5400388b90d1a 0x8ec29e40159186 0x962508cea803b 0x1aca00ac9bb0029))) (q (q (w 0xb637b84df05b2 0xde0c3817b00d5 0x1be1128113057d 0x3324194808b00d5) (w 0x93403ec2b304c2 0xb3c26f81bc8117 0x26e10d84ec8123 0xcda050c2a900d2)) (q (w 0x54056c22305da 0x22c00280a08167 0x1f6115826100fa 0x136405483e50b9d) (w 0x28611580128117 0x284048814b1139 0x1c45c822b1186 0x52048c0b3002a))))) (q (q (q (q (w 0x4fc0f240138026 0x24445f80131186 0x4e45c80070166 0x207c435814f00e9) (w 0x230c45f868d19f6 0x22e404880130dca 0x2ce417f40138166 0x2d6a05bc4a70123)) (q (w 0x80c1ca84831702 0x7415f8139115e 0xcc1ba8541053a 0x1fd44f7823b040a) (w 0x1fac43287990626 0x2bcc4388791149a 0x19fc0e0857f155e 0x1ad4435881f14ea))) (q (q (w 0x1a342ff82db09be 0x22bc0a08042803b 0x143c240849b0976 0xafc154820308b6) (w 0xdcc109854105fa 0x22b405b88a901de 0x19fc3428369003a 0x2bcc5578a750afe)) (q (w 0x1e643c8881f149a 0x2194438886b10da 0xc4c4f787f50d6a 0xb6c26f801f113a) (w 0x8ac11d818901c6 0x7040098015000e 0x22fc45c85ff0d1a 0x5200ec0b31186)))) (q (q (q (w 0x10040964043818a 0x54c4c9866b0596 0x82415484250116 0x1441bc83750082) (w 0x89c110828f05fe 0x1e443f5881f04ae 0x21ac12f897f04f6 0xa7419f886510e2)) (q (w 0x17424880330d6a 0x9a42ff868d0382 0x8ec088889d0d56 0x1d7433540338456) (w 0x16b434e82ff084a 0x4c11d80150456 0x17605080148083 0x51402584bb15cd))) (q (q (w 0x1c8c07b82bb0242 0x29c037871d0406 0x14453a80d90d0a 0x1e4440f8421149a) (w 0x21c443587990eda 0x5a435a89ef10ca 0x22b4020805d09be 0x44444e82690066)) (q (w 0x7040098015000e 0x1a34355801d110e 0x22fc45c80430bfe 0xce05688c2803b) (w 0x10615a82cb052d 0x5202ec2231185 0x1454186406f89e6 0x84407d82bb0976)))))) (q (q (q (q (q (w 0x21243c2876b0f52 0x914342863f1082 0x88463f85e7155e 0x1e643c8881f032a) (w 0x21c4435884d0822 0x18a44f786b710ca 0x1bc16d84df03ca 0x1c021868d0de6)) (q (w 0x70400980150656 0x9ac45c85bd0bee 0xfec00a4007803a 0x1044504007800e) (w 0x1cf2009c0070002 0x7b200ac0070002 0x1c45c80eb1832 0x30c28b83a8803b))) (q (q (w 0x74456830b1152 0x15fc33f86850326 0x7c59081bd060a 0x1e9c40f88150382) (w 0x1ac4432886b10de 0x17fc16d86e909be 0x4c00a88c30d1a 0x445082b51172)) (q (w 0x3144504013800e 0x228200ac0070002 0x76003800109e6 0x29c38c80d30e75) (w 0x1440a1842101b2 0x1e6426f81690d1a 0x207c3b688651216 0x17fc0e08a4d10d6)))) (q (q (q (w 0xb6c4a688710f22 0x10e45c80070dd2 0x10c44e82df052d 0x228400a801d055e) (w 0x4c44380070002 0x1a00ec1230027 0x188418240438d76 0xdbc45484a9053a)) (q (w 0x21ac40f857f06d2 0x17fc2728611037a 0x70435580e304d2 0x56400e801f1172) (w 0x7e00982b5088e 0x202028c15707b1 0x642ab803d02aa 0x1442968299063a))) (q (q (w 0x110c29780f30042 0x65c15a801f115a 0x4c0218447110e 0x4c14980428033) (w 0xc240de801a803f 0x1aac00f82db09ca 0x33400e88b90bfe 0x6e00980430032)) (q (w 0x111c0c8869f0ac9 0x6f4263809c807b 0x22b401e82db1172 0x7400980430036) (w 0x8425c8616807b 0xf427c817305de 0x111c00d88ad0846 0x8a00dc0130086))))) (q (q (q (q (w 0x22e42ff801f05b6 0x6c4548019003a 0x2d431a8bee8043 0x12341cb82f1036a) (w 0x227409985c7115e 0x134c0a588dd0f96 0x6f440d8823098e 0x1a4c2d8802f19f6)) (q (w 0x6400388b90ad2 0x22a40098043088e 0xb6c01088ad0036 0x15fa011c01d003e) (w 0x1ad4435881f123a 0x1a3424b85c7098e 0x7400f82db0bfe 0x22b434e88b90382))) (q (q (w 0xf600d80130042 0x1a34273836d07ad 0x175412f84b680a3 0x21943be879903f2) (w 0x14401786b50626 0x22742ff82db0382 0x73c00684470296 0x197448f81dd03a2)) (q (w 0xabc066834507d6 0x2bcc00c801f007a 0x14c343869d0d1a 0x4c0218023003a) (w 0x3645c801b1152 0xfac32e813b08b9 0xf415780cd068a 0x8c00c8021115a)))) (w 0x208400640138086 0xb6c00984c70d6a 0x22e42ff868d003e 0x6c8bf003a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,5704785945),(2,14429962393),(3,1867902),(4,15369674857),(6,15301738541),(7,12544348967910376710169),(8,360472),(10,1867900),(11,124),(18,14430052505),(20,89464347826476211075489809),(21,70126147119328882098487448),(22,14020088505352818532381),(24,589390329122604656678794952459934054424592),(25,12953043068),(26,1253420),(27,95668317397020),(28,905324690440069216),(29,4888635187877217166837692945449056),(32,12953264156),(34,11584834534455804010531),(35,254551981672777257313484882348557474308125),(38,4686036006804832870445),(39,402911604487639952316673469163917241548804),(42,9445818464106740031689),(43,140750441398316),(44,12953518124),(45,72846488539925427925786720),(46,141300197212284),(47,918811848412078109),(48,122609975935072),(49,222654191878160),(56,309519165554831899202223972377),(58,1032250),(59,1085495068914786509),(60,77380144830940816575168608),(61,871548477969045276132028710937),(62,1085473623337058401),(63,15369183365),(65,1085493418573504608),(66,13429734148748914417708),(68,141303418437728),(70,46524947459151361483200263690802896912),(72,14497259646),(74,12683935772),(75,12953567398),(76,3568527591875144913833308834874443622492078125),(77,1004420375252025441),(78,120960574890080),(81,1044961021927170211),(82,869278849178533932),(85,12544200348022356516869),(87,3099206142165107490820),(90,292180448849430019954954149907),(93,297103373210452632701319473268034109677335057851809796),(98,1581180),(100,49187115389179257743521410011455815705),(103,2596457946921479307745834396000281),(106,128657693253728),(111,85837312243827926678839308),(114,140750441922748),(118,9298023808190374060061),(128,1062977070777835666),(130,1053963823471042656),(132,8377209609176680461621117936353305),(133,981886983952621597),(134,11584848044704326213661),(135,9298023808194400591901),(136,1532030),(140,7748657933629921552881087796363295),(141,12685107228),(146,14966857887),(147,132504104697952),(149,71939535839743624256208992),(151,2761029),(152,940901230867312222064534618177),(153,1860043274912636963),(154,106390194929469984315006999),(156,130857454583910),(158,114852675792884723244965917),(161,7748657933629921458304944926089245),(163,253),(167,114852675792886373921808429),(168,96718788228420168507957265),(174,703177749821822150881258446868),(182,15827743304541844774929),(183,9445818462457472614502),(194,8449577170190046380128),(197,88520954478620),(198,15369461804),(203,106113677860960),(204,1085473625619234912),(206,5940563244048148340765),(208,316950432973813390958164942873),(209,72845971959042016491544672),(210,11806479210458210738201),(211,2576175538829722858174211936452656),(212,128657693253660),(216,95668720148583),(217,968391031161602144),(226,9445732883617581105248),(229,15369281580),(234,316943782590429828802106744857),(235,37782916751536983824900121),(237,11208515686),(238,11745419366),(239,95668720124007),(240,38388006981262589779476525),(242,14020088508101597437981),(243,125908511531209),(244,1022569908321459731210250272790),(248,596757224824436216000735395936),(249,10201079865),(254,3911115109377350344722),(256,96718788444595698662613017),(265,6368939081806831248420678647652368),(266,1053944579064422445),(267,1925246),(268,131953274904621),(269,1794174),(270,10268860519),(271,1581243),(276,17248542846),(277,141303418986622),(278,12819325054),(279,316950433158352893138394644525),(280,16040583294),(281,314474553190431069082333978649),(284,34155733486834876093530137),(285,132507191197798),(286,8032705751522923705994622194294816),(287,115460643593079840716890174),(288,871548476862218111511825686545),(291,129207985799212),(294,132507191599230),(296,132506789388390),(298,13423403111),(300,1076488965479981159),(302,14362927207),(304,12953575550),(305,131403384602726),(311,170159960996667451710088477930576689864729),(314,38690238323562511285583892),(318,127556637737062),(319,132504104607788),(322,130857454395494),(323,1080961229026099245),(324,38690312209628994250457136),(325,106115691053182),(328,1080995317913337959),(330,141300197212256),(335,128108474212454),(336,869295894293635219),(340,1153052361390276734),(348,1080995317913337983),(352,131404593086639),(353,121510330736668),(354,129757943210147),(356,132507191599206),(357,12953559068),(366,118210990497894),(371,1031441426146426982),(376,812120101642940573180854738952),(377,130857454297190),(378,16980090924),(383,1671294),(385,972895730502099046),(386,106113140916326),(387,64683139722590401304428573),(388,76170222526791708387541021),(391,76170222679938286517657629),(394,1941725),(395,14227611673),(400,1071984269093052518),(401,56220880458828312823963672),(402,7121271971551084789856),(403,102265185853469),(407,7416311780443306483814),(409,102816686456958),(410,855785094069125222),(411,140750441906302),(412,14362271847),(413,8744815164408538407014),(448,1085496718383431782),(453,1080995318114664551),(455,309517654213071936775535353876),(457,16980123801),(463,945856314500704154756708221030),(466,72845787460067835063435360),(470,96718788228419618752159773),(471,99139185734528023141212233),(479,1044952774717259878),(492,8892321545959897243744),(498,102762974726248130400198675),(501,1581220),(502,64986884107787464797741159),(508,9445818464106941358256),(509,1581100),(519,1044953324540182630),(528,703177749821822151431014260755),(529,119311307448416),(533,132505178546272),(534,65289410742128094764662880),(536,132505178087520),(546,66801158289935445884534880),(547,141303418986592),(550,12544200349672429617172),(561,121510330736736),(571,999917329072046176),(575,122610378874976),(590,119311441666144),(591,119311441272928),(593,122609573568608),(596,119310501748832),(597,5192893616969057504202394837459040),(599,5192893612737263701714228334493792),(600,977398780306587745),(601,122610110439520),(604,121510733455456),(625,9445732885817342558304),(629,9445732883617782431840),(633,1581084),(639,1062975420436652134),(640,125908377215072),(642,139103926198485),(644,106114550341728),(646,9298154428528259072029),(655,77379443782593027605930080),(656,7121298997546425811046),(666,77379370009135229238321248),(672,32039338390617948640468996),(676,77379222417164391754752096),(678,9445818464106941554893),(681,596757225082605056390727516256),(691,15385161086951250952221),(700,141300197097568),(714,72844274606351017906864224),(715,11585001168741595570202),(717,10671562817),(720,14496768150),(740,871548477895258297637697462297),(753,129203757678755),(772,17248952416),(775,4888645092304410363104644838506592),(778,132507057823788),(780,314474553190431069083340611609),(783,130307497500716),(785,9298240007368015970349),(790,2292187135104995111894308496736260),(792,125907571351654),(800,77380144848955214816215136),(803,125907034898476),(816,87971199082632),(820,125908377215129),(828,13577366650332568428589),(837,2596457948433226923114325007106093),(844,131954817966183),(847,121510329843740),(861,1572991),(863,1581244),(894,2072769),(907,106115422945444),(910,218255339962372),(918,3547417),(927,220455168622608),(936,3252503),(937,10921224649951651594248),(941,3449113),(942,15906545869),(950,3547421),(952,15237506060223909740586),(959,3449129),(961,3547433),(964,132506520756425),(968,3547437),(970,3481929),(971,3481969),(972,3383611),(979,3383639),(987,3547457),(1002,217710416576588),(1013,3449173),(1015,2596457946921479298736985873817625),(1024,12544182333624384331796),(1034,3514721),(1052,8560320691077555454084),(1123,1031445275444158665),(1124,871548476862213607912668135453),(1129,11141324947),(1134,3383655),(1136,3416445),(1152,15369281682),(1157,3383679),(1160,3121521),(1170,61147084234342491280401618561539637278),(1172,2596462901704283071225881262800928),(1182,125902470520893),(1199,14093889002891899494462),(1206,14093889002891697963059),(1213,3172993119559591542788),(1215,132504104607902),(1217,1085496718383685828),(1218,95667780509840),(1221,1053968221517553861),(1234,84628386370167902952431636),(1246,118209849376915),(1254,2596405940442843603616966245613576),(1256,27203635112165480195047428),(1269,309517654213071936777011822612),(1276,21269432945554116374103402128552935432),(1279,114852638899398225428971549),(1289,12953575568),(1290,8560284664479895593158),(1304,38387305910397901178519568),(1309,968380035106193552),(1313,118210252177555),(1315,102762974726248130400165907),(1324,37783211944483109133099037),(1330,886468435086375507653118468134),(1334,102762974748764479068282905),(1342,33853834064321745101848592),(1362,8377477000597060416286307802914836),(1413,316950433269073896574368055341),(1427,115154907193743536816980016),(1428,2596457949340253387774216989278256),(1435,84628054252200188375670789),(1446,2393611563733162676467502080901140),(1464,871548477895258300936769216537),(1468,38387564236874176417480720),(1471,114852638899398226503106620),(1497,12953551001),(1504,10330613570577740537876),(1507,869295894830407824),(1517,13614273655877214765148),(1522,2576175539736601717350269737992240),(1523,309519165960682791220285775897),(1531,122060220711059),(1534,15975497418159247638564),(1546,114852675792886372848066589),(1548,4686035998007800537148),(1558,15385161086952794718293),(1579,1343641),(1583,3346914528687052334258378611359752),(1595,747653619948109896),(1608,792315780876008606474164346905),(1610,101159297933335),(1623,131950053400673),(1624,131950053400641),(1625,968378385838653572),(1626,905319193217540233),(1635,132507057823962),(1655,89070710743172),(1664,15369469996),(1671,13422633063)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2465525 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xcec207825b0571 0x87c44e40138642 0x3445c8015009a 0x600380011142) (w 0x290c5fb82fd047d 0x1aec00083fa801b 0x76404b4001800e 0x2ba003ca131476)) (q (w 0x9c1d840158126 0x6e2b980008033 0x762fd82db0d5d 0x40e580950535) (w 0x94403b82fe803f 0x26403a40218002 0x136c26587b70f22 0x105433c822f10aa))) (q (q (w 0x27c18c83268047 0x7344808cb3018e 0xabc35f83eb05be 0x852013c00109e6) (w 0x6dc2f187170592 0x9c0e381db05e6 0x9441578647115e 0x10c40f8403d8002)) (q (w 0xb2425c84c1178e 0x4e4480804387be 0x14041d083eb0702 0x221c01e84610466) (w 0x1dc27982af0c8e 0x2026c00104a2 0xdfc00040518706 0x1be30a800080a7)))) (q (q (q (w 0x203ac5930001 0x161c00040818b22 0x2562c480008117 0x204cc3890001) (w 0x184c00040a18c3e 0x2b600d837a814f 0x2057c5cb0001 0x73400040b3838e)) (q (w 0x2e63c48000816f 0x31da05fc18d0001 0x262c00040c38036 0x33641c80008197) (w 0x2068c2c50001 0x24f400040d39202 0x366080800081af 0x2015c02b0001))) (q (q (w 0x331c000405580aa 0x38e128800081bb 0x2073c8c70001 0xa7c00040e985ce) (w 0x1fe03f800081d7 0x2077c5010001 0x5bc00040f19306 0x3de0c2800081e7)) (q (w 0x207cc54d0001 0x18c400040fb89fe 0x3fe123800081fb 0x2080c6410001) (w 0x19a400041038396 0x44e0f38000820f 0x203cc0790001 0x28c00041159a02))))) (q (q (q (q (w 0x11e00d80468147 0x208bc5530001 0x24000411d8256 0x6e00d80848013) (w 0x201dc03b0001 0x1dc00040838106 0x424406807a8003 0x1de37484df02d2)) (q (w 0xe841c080430271 0xfac069807701de 0x19ec443803d08c2 0xabc0718001009a) (w 0x19c10a400189e6 0x6dc2f180070e2e 0x28a003c0b303b6 0x22bc454802701d6))) (q (q (w 0x1e5c16d86190cf2 0x1b9c279801d10da 0x9a01ec2af00b2 0x1e1578059000e) (w 0x22a40e8802f03f1 0x189c0778783023a 0x745f2803d10e2 0x17ec00484f305b6)) (q (w 0x1b9c157805904d6 0x3ac454401d800e 0xae2013c07717ce 0x9f409c81dd0bc2) (w 0x1e0c3a9811c807b 0x4f41ef88710bc2 0x117426384b908c6 0xe84017803d0116)))) (q (q (q (w 0x19ec01380ef1152 0x22bc1f581b9003a 0x17ec13586e7000e 0x44438009117e) (w 0xabc02c84f305b6 0x2c05e809e8003 0x7603f84c5000f 0x2cc00e810b000d)) (q (w 0xc141f582df00ca 0x13cc000807f1766 0x1d7410b86228003 0x1172003c02101f6) (w 0x86c10b80cb020a 0x22fc45485fb17ce 0x16427982db110e 0x33ba00ec021055e))) (q (q (w 0x76c003801d00fe 0x41308097054a 0xefa000c2af00b2 0x44614007937a) (w 0x1d742ef86228003 0x7607d80e90206 0x32c1ef80a10101 0x117410b80ca804f)) (q (w 0x10e10d869f007b 0x13602180ed0535 0x9a03bc4df0471 0x216081821b042e) (w 0x10c026816718bd 0x32c401780850046 0x22a406b81f304e6 0x22844438009117e)))))) (q (q (q (q (q (w 0x7635d8021003a 0x85c08782c307bd 0x315c081803d0222 0x86c00e82b1052e) (w 0x600088c30d76 0x9a00ec2f50229 0x51c00040218436 0x8e15985208003)) (q (w 0xbfa009c0eb0025 0x9e11d822b00aa 0xf633c85fb17b5 0x8ac021c0f905fd) (w 0x22fa026c23b01c6 0x16b407180558d16 0x21600088ad09ae 0x10e11d80890085))) (q (q (w 0x10ac13f806f0ce9 0xdc400c406f888e 0x10e07180428033 0x2b2044c2630509) (w 0x1682050c41f025e 0x12a401c8089130a 0x22b201cc2b101d6 0xe7c00540ad8002)) (q (w 0x139435888651216 0x1fc075832f015a 0xb6c182819300ca 0x43a032c2b100b2) (w 0xac405e82970666 0x32e26081f0815b 0x2c53686810019 0x9416e81db110e)))) (q (q (q (w 0x22bc061890b0fd6 0x27fc60c886510d6 0xe9c00088ad0d1e 0x16427982db01fa) (w 0x33c457400b855e 0x290c37985fb0922 0x8c19a88bf110e 0xb6c0058261004e)) (q (w 0x22b4157805909e6 0x34a005c0fd0002 0x3601b8c57065e 0x120c0068047021d) (w 0x9414b859b115e 0xc44380110562 0x2c35d88a10112 0x445683a701d6))) (q (q (w 0x25ec06d400b9186 0x2a40b4802f0156 0x50c0228323091e 0xbf41888319113a) (w 0x2dc0698cb3018e 0x1fac1f282990166 0x22bc3cc890b0e5a 0x3064432887110d6)) (q (w 0x135c34786e913fe 0xb6c00088ad091e 0x36157805909e6 0x22fc0f289110cf1) (w 0x13cc02c800d009a 0x22fa006c8a9055e 0xbfc118822907f2 0xa943308087007a))))) (q (q (q (q (w 0x34c05680bd006e 0x166c04480cd00d6 0x4404282b100fe 0xc06b86f7110e) (w 0x22a400686bb1142 0x230c34784d70016 0x183a005c001115a 0xf7c18784bf0bca)) (q (w 0x10ac05c80f30076 0x445688bf0af2 0x87c27980eb0016 0xc0c06c400d81fa) (w 0x75c457849d0026 0x221c00686550bf6 0x3ac0058001115a 0xabc02c84f305b6))) (q (q (w 0x1b9c032400d9186 0x22bc08b8695117e 0x230c347800d01ee 0x3ac0058001115a) (w 0x75c457400d89e6 0x22fc4438a430bf6 0x9840218023066a 0x13cc02c82db001a)) (q (w 0x230c00088ad055e 0x221a006c0fd0016 0x1aec45080030072 0x2c00088ad001a) (w 0x23c03c805e801b 0x14245e384310506 0x34c01f800703ba 0x38c30483eb016e)))) (q (q (q (w 0x164279800d0016 0x1e6408c4007855e 0xdac43b841916f2 0x2ca413a88650d02) (w 0x684616838f1616 0x17043738b7f0fde 0x1c45f85fb04d6 0x1a3c44380a90926)) (q (w 0x22b4272800d1152 0x16427982db0002 0x230c10f889d055e 0xc5406580dc800f) (w 0xc14071843100b6 0x1fc01182af052e 0x13ac24f88ae8027 0x84c4b6850f1462))) (q (q (w 0x18cc31587991216 0x2ca44328409081a 0x17043738b7f1616 0x4c45f85fb04d6) (w 0x8c03682fd069a 0x1fc1828197052e 0x4456868f000e 0xb6c00688a90016)) (q (w 0x230c157805909e6 0x1dc2003c21f113a 0x1a140dd81fd0c5a 0x291c55281f913a2) (w 0xbc0ae80ab13d6 0x170413580a90926 0x21c43c1876d10ca 0x17ec35a886b0fd6))))))) (q (q (q (q (q (q (w 0x4e16d868f09ca 0x4c443807f0045 0xf84192828700da 0x7440ee83df0a12) (w 0x86c04b8217117e 0x227400382610086 0xabc2798059043e 0x2c4618001115a)) (q (w 0x2ff2003c00d1152 0x234c330887103a2 0x22740dc80d3029e 0x1a3c0c5811b18ae) (w 0x4413588c31962 0x1aec02188bf0b82 0xa5c00688a90016 0x228400188870562))) (q (q (w 0x2e00088ad000e 0x2b4087822d0669 0xac403f82970016 0x228400188870022) (w 0x445680070d76 0x2bc0374001828e 0x108c34f80e68007 0x12403980a0800f)) (q (w 0x172406f844d1002 0x21ac407876d0fd6 0x7844ff856710e2 0x1a3c16d84df0dd2) (w 0x2e00080a90922 0x290c006c0d307d5 0x164456800b04c2 0xe9c0898887055e)))) (q (q (q (w 0xa92005c8c309e6 0x1e9c17e846f0162 0x145c33d880d1252 0x5a426f861900f6) (w 0x6741b240138916 0x77c0338069049e 0x4057822b0146 0x2dc428c89248047)) (q (w 0x21bc3cb88151192 0x7942fd826b10da 0x9841518023117e 0x122c0b480090026) (w 0x221c1fd82db055e 0x8c15140138002 0x1bcc37488bf04c2 0x13cc45782af0026))) (q (q (w 0x4e000800b0672 0x4cc2a085f103ad 0x1240258111113a 0xb6c11980df023e) (w 0x1fc43b682af00b2 0x1a3c054800f0fce 0x221c45688af02d2 0x2c27984df0026)) (q (w 0x315a005c8c30002 0x2c009c21d01a6 0x1b9c45f400b8002 0x4f41358b268047) (w 0x9e005809c804b 0x18bc1fd85fb0049 0x8c01384c7117e 0xac2d6808309e6))))) (q (q (q (q (w 0x44c12e800b0846 0x118c17f40258002 0x2c012809d004f 0xc5429a80dc804b) (w 0x12742a4897f0cea 0x12ba015c0af0856 0xf6c1ee850d024a 0x9ec4bf850904b2)) (q (w 0xc242f281010cd6 0x10ac05782db0056 0x13cc45f85790006 0x401288ad0016) (w 0x416d81e08007 0x1a3c00183fb006f 0xe01284f3115a 0x404068827b03bd))) (q (q (w 0x25c06e8001015e 0x22fc14a82610436 0xa4201cc00b0006 0xa2c15482170582) (w 0xa5424e80610a3e 0xe432a80030016 0xb7c19b403b8002 0x17ec02b403d852a)) (q (w 0xb4c01d88af03ae 0x221c01c803d113a 0x940018295115a 0x1432001c00b09e6) (w 0x2bc50a81a3097a 0x12a427983d90856 0xac12e40258016 0x2c45f8579004a)))) (q (q (q (w 0x86c286402b8002 0x13cc03084e3038a 0x2c14a81970952 0xac34780368073) (w 0x41c2798035115a 0x14c17f402b8006 0x93c65a806b085a 0x98419280970432)) (q (w 0x29401c825d004a 0x65c08382b50056 0x400580030952 0x32ca001c6fd1186) (w 0x902005c00107da 0x29c3384025882e 0x11cc64a895e8057 0x1e9c46e890b14ca))) (q (q (w 0xd600083970a2e 0x22c201cc09b0551 0xd4406403b8726 0x34a01ac8af00f6) (w 0xabc05980b70016 0x137c01a800b87d6 0x125434982af0dd2 0x221c0b480031152)) (q (w 0xd600b800109e6 0x22b445f868f03c1 0xf600082af00b2 0xd600080130069) (w 0x10e00183931155 0x3c1b4845b1159 0x7a43e287e705e2 0xbc00584b1115e)))))) (q (q (q (q (q (w 0x221c4548d0f092a 0x25c0e8800309e6 0xabc13082a50162 0xd40198001006a) (w 0x11600188a88067 0x1a640228caf00a9 0x137c01a807d0006 0x164019804105b6)) (q (w 0x174020c001055e 0xebc0404047806a 0x96c46081b10716 0x11c19b803905da) (w 0xec24481e90f8a 0x30434c80410086 0x2c4019807d000a 0x98404b82a503a2))) (q (q (w 0x41578003006a 0xce23b88ae800b 0x1a3c1cb850f115a 0x17ec01b81a70512) (w 0xb6c45f869904d6 0x954372844709e6 0x1415780590006 0x165201ac001008a)) (q (w 0x49c50983490696 0x27c0064037800a 0x11ac363859701ea 0x16742cf80b10d0a) (w 0x1e643d388dd03d2 0x66444e85b90d26 0x41cb8005055e 0x111402f8036801b)))) (q (q (q (w 0x7e412f845d08c6 0x1641f5845b0372 0xbc41b48005055e 0x16e4006877b0f8a) (w 0xfc4578887005e 0x19d2006c0010006 0x11741d2808b012a 0xfac00282af08b2)) (q (w 0xdc25583648073 0x118c25c805f07be 0xa844bf8039062a 0xabc02c83eb01a6) (w 0xfc00681d1000a 0x2dc1f5400d8006 0x6438e400d801a 0x14743ea81330f2a))) (q (q (w 0x180c2f887e70fda 0x2a4272800f169a 0x34456868f0612 0x2c4578397016a) (w 0x1aac0028199113a 0x13cc16d80350d26 0x16e444382af00b2 0xca006c001008a)) (q (w 0x69c14483970a1e 0xf445f85fb04d6 0x16400182550046 0x42dc8005055e) (w 0x123400588ae8007 0xb6c4438003001a 0xabc02c804509e6 0x128c01583de8007))))) (q (q (q (q (w 0x93419282a9042e 0x1410d829504f6 0xfaa005c2af04c2 0xabc151800b0362) (w 0x1162005c00104c2 0xc94154847f0966 0xfac0d8824f04b6 0x9841518005052a)) (q (w 0x360018001055e 0xaa410b825b0521 0xc1a007c00100c2 0x3445f88ad0bf6) (w 0x39416582c700b2 0xabc151800b001e 0x140018261052a 0xc00980008007))) (q (q (w 0x1635d8003818a 0x29f403a81b90051 0x2e1d380af00a2 0x2282006c0050041) (w 0x6a422e40038006 0x663a880ba801f 0x1e0c19e82fd0191 0x8600087b70e5a)) (q (w 0x40c02880ff0019 0x360018011062e 0x8f423480190001 0x2cdc070808d0842) (w 0x5441a38341075a 0x1cb43b68783102a 0x21c443788dd0f6e 0x59c60a8a5910ca)))) (q (q (q (w 0x1bdc0ea802f09be 0x6c29240198002 0x201c41e8b710d66 0x1cfc031881910e2) (w 0x140a883ad0062 0x7c03b84df03e6 0x35c05f889d03aa 0x230c37b800d1152)) (q (w 0x40018011003a 0x434012808c8037 0x1ed43cc875b102a 0x59c00d87ad0f62) (w 0x19f437b81d509be 0x227400688a90032 0x7c00481f3017e 0xc5c00e88c301ae))) (q (q (w 0x6600080030022 0xc5a00dc09905fd 0x1400180110122 0x3400c84610962) (w 0x22a408988ae801b 0x3400cc4950916 0x360018011062e 0x44001801b062d)) (q (w 0x35422e401d800a 0x4418b801d01fe 0x3a006c00d0006 0x3e02880af01e2) (w 0x6ec0df80151781 0x1ec44e689f90eb6 0x99c0f981a5005e 0x3400788a90b72)))))))) (q (q (q (q (w 0x1bdc06b8175087e 0x400181471186 0x1c4263845c801f 0x3c45f805103e6) (w 0xc0a388c3001a 0x5615680028023 0x35c2fd85b504dd 0x4446188bf1152)) (q (w 0xc0068147001e 0x2a007c001002a 0x23242f285f10c06 0x1dfc40a802d0b92) (w 0x1ebc3d887b511c2 0x141446186f7034a 0x44c457800908ba 0x3432a80af01e2))) (q (q (w 0x3c00a800302ea 0x79400b400b80a2 0x22fc64887af11c2 0x3c16a80150016) (w 0x25ea005c003001a 0x269409a804f0126 0x1d6c3bf881502da 0x1ec43da81bb037e)) (q (w 0x137c0d289f9139a 0x99c16a81750dee 0x40178003001a 0x2c45485b9002e) (w 0x640008015001e 0xc5c443400b910e 0x2e001800b001f 0x1ebc470813108b1)))) (q (q (w 0x22fc65882010bf6 0x2c04180070846 0x1172003c003001a 0x2c34f80050036) (w 0xda4013845c8023 0x59c01087cf05e2 0x2400a82d70022 0xbc001800d04ce)) (q (w 0x2c12a81b3115e 0x400280071152 0xc0078017110e 0x10026) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h60 h74 h84 h90 h91 h122 h123 h124 h125
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2465525 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1023,(R u101 Z1939 101),Z2772⟩,⟨⟨(R u71 Z362 71),Z3889,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1224,Z2223,(R u57 Z2921 57)⟩,⟨(R Z621 u5 5),Z1556,Z2370,Z3294⟩,⟨Z790,Z1751,Z2565,Z3514⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1098,(R Z2035 u39 39),Z2799⟩,⟨⟨Z441,(R (R Z4076 u60 60) u124 124),Z441,Z441⟩,(R u91 (R Z1388 u89 89) 91),Z2258,(R u125 (R u121 Z3142 121) 125)⟩,⟨Z676,(R u91 Z1590 91),(R Z2404 u39 39),Z3324⟩,⟨Z811,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2639,Z3596⟩⟩,⟨⟨⟨Z247,Z3820,Z247,Z247⟩,(R u7 Z1141 7),Z2126,Z2833⟩,⟨⟨(R u91 Z525 91),Z4163,(R u91 Z525 91),(R u91 Z525 91)⟩,(R Z1473 u61 61),(R u125 (R u101 Z2316 101) 125),(R Z3210 u122 122)⟩,⟨(R u7 Z722 7),Z1629,Z2458,Z3388⟩,⟨(R u20 Z877 20),Z1854,(R u20 Z2666 20),Z3645⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3866,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u20 Z1183 20),Z2170,Z2885⟩,⟨Z571,(R u90 Z1531 90),Z2346,Z3257⟩,⟨Z764,Z1654,Z2484,Z3445⟩,⟨(R u20 Z971 20),Z1905,(R u125 (R u101 Z2740 101) 125),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z2011,Z2781⟩,⟨⟨(R u71 Z367 71),Z3958,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1233 u84 84),Z2228,(R u57 Z2928 57)⟩,⟨Z638,Z1568,Z2374,Z3304⟩,⟨Z796,Z1755,Z2586,Z3524⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3786,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1113,Z2053,Z2807⟩,⟨⟨Z453,(R (R Z4111 u60 60) u124 124),Z453,Z453⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2267,(R u125 (R u121 Z3150 121) 125)⟩,⟨(R Z700 u74 74),Z1603,Z2411,Z3333⟩,⟨(R u1 Z823 1),Z1819,(R Z2645 u123 123),Z3612⟩⟩,⟨⟨⟨Z264,Z3825,Z264,Z264⟩,(R u7 Z1148 7),Z2136,Z2839⟩,⟨(R u91 Z538 91),Z1502,Z2330,(R Z3232 u61 61)⟩,⟨(R u71 Z736 71),Z1634,Z2465,Z3408⟩,⟨(R u90 Z907 90),Z1867,Z2679,Z3654⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u20 Z1194 20),Z2189,Z2902⟩,⟨(R Z593 u74 74),(R u90 Z1537 90),Z2351,Z3267⟩,⟨Z771,Z1712,(R u57 Z2490 57),Z3454⟩,⟨(R u20 Z977 20),(R u37 Z1909 37),Z2755,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1049 u5 5),Z2025,Z2790⟩,⟨⟨Z387,Z4001,Z387,Z387⟩,(R u90 Z1325 90),Z2236,(R u57 Z2954 57)⟩,⟨Z654,(R u91 Z1580 91),Z2383,(R Z3313 u124 124)⟩,⟨Z800,(R Z1761 u97 97),(R (R Z2592 u113 113) u122 122),Z3534⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3793,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1126,Z2057,Z2813⟩,⟨⟨Z493,Z4145,Z493,Z493⟩,(R u91 (R u90 Z1423 90) 91),(R Z2274 u124 124),(R Z3181 u61 61)⟩,⟨(R Z704 u74 74),Z1609,Z2418,Z3359⟩,⟨(R u65 Z840 65),Z1842,Z2650,Z3616⟩⟩,⟨⟨⟨Z284,Z3829,Z284,Z284⟩,(R u71 Z1163 71),Z2141,(R Z2856 u103 103)⟩,⟨Z548,Z1509,Z2336,(R Z3237 u61 61)⟩,⟨(R u71 Z745 71),Z1643,Z2471,Z3425⟩,⟨Z917,(R u37 Z1875 37),Z2700,Z3661⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3879,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u20 Z1199 20),Z2194,Z2909⟩,⟨Z597,Z1542,Z2359,Z3274⟩,⟨Z775,Z1727,(R u57 Z2503 57),Z3477⟩,⟨(R u20 Z985 20),(R u37 Z1915 37),Z2762,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,Z2030,Z2794⟩,⟨⟨(R u1 Z401 1),Z4015,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),Z2251,(R u125 (R u121 Z3132 121) 125)⟩,⟨Z663,(R u91 Z1585 91),Z2389,Z3319⟩,⟨Z804,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2616,Z3589⟩⟩,⟨⟨⟨Z185,Z3806,Z185,Z185⟩,(R u7 Z1132 7),(R u57 Z2074 57),Z2824⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R Z4155 u60 60) u124 124),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R Z1469 u61 61),(R u37 Z2291 37),(R u125 Z3186 125)⟩,⟨(R u7 Z714 7),Z1615,(R Z2434 u103 103),Z3382⟩,⟨Z864,Z1846,(R u20 Z2657 20),Z3620⟩⟩,⟨⟨⟨Z293,Z3835,Z293,Z293⟩,(R u71 Z1172 71),(R (R (R Z2166 u74 74) u105 105) u122 122),Z2871⟩,⟨Z567,Z1516,Z2342,Z3247⟩,⟨(R u71 Z751 71),Z1649,Z2479,Z3433⟩,⟨(R u91 Z954 91),(R u101 Z1891 101),(R u37 Z2716 37),Z3668⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3883,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1212,(R (R Z2219 u105 105) u123 123),(R u57 Z2916 57)⟩,⟨Z605,Z1546,Z2366,Z3284⟩,⟨Z780,Z1732,Z2560,Z3506⟩,⟨(R u20 Z993 20),(R u101 Z1934 101),Z2767,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1025,(R u101 Z1940 101),Z2773⟩,⟨⟨(R u71 Z363 71),Z3944,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1228,Z2224,(R u57 Z2922 57)⟩,⟨(R Z625 u5 5),Z1557,Z2371,Z3298⟩,⟨Z791,Z1752,Z2566,Z3515⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,Z1100,Z2048,Z2803⟩,⟨⟨Z444,Z4077,Z444,Z444⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2260,(R u125 (R u121 Z3143 121) 125)⟩,⟨Z678,(R u91 Z1592 91),(R Z2407 u39 39),Z3325⟩,⟨(R u1 Z814 1),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2641 u113 113) u123 123),Z3599⟩⟩,⟨⟨⟨Z259,Z3821,Z259,Z259⟩,(R u7 Z1143 7),Z2128,Z2834⟩,⟨⟨(R u91 Z529 91),(R (R Z4165 u60 60) u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,(R u125 Z1477 125),(R u101 Z2317 101),Z3211⟩,⟨(R u7 Z723 7),Z1630,Z2459,Z3390⟩,⟨(R u20 Z880 20),Z1860,(R Z2668 u60 60),Z3651⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3868,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1184,Z2183,Z2887⟩,⟨Z572,(R u90 Z1532 90),Z2347,(R Z3262 u123 123)⟩,⟨Z768,Z1655,Z2485,Z3449⟩,⟨(R u20 Z972 20),(R u37 Z1906 37),(R u125 (R u101 Z2746 101) 125),Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3757,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1036,Z2022,Z2783⟩,⟨⟨(R u71 Z368 71),Z3964,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1253 57),Z2230,(R (R u57 Z2929 57) u61 61)⟩,⟨(R Z649 u69 69),Z1569,Z2375,Z3305⟩,⟨Z797,Z1756,(R (R Z2588 u113 113) u122 122),Z3528⟩⟩,⟨⟨⟨Z159,Z3787,Z159,Z159⟩,Z1120,Z2054,Z2808⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,Z1394,(R Z2270 u124 124),Z3158⟩,⟨(R Z701 u74 74),Z1606,Z2412,Z3337⟩,⟨(R u1 Z825 1),Z1831,(R (R Z2646 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨Z267,Z3826,Z267,Z267⟩,(R u7 Z1149 7),Z2138,Z2841⟩,⟨(R Z541 u67 67),Z1503,Z2332,(R Z3233 u61 61)⟩,⟨(R u71 Z739 71),Z1635,Z2466,Z3410⟩,⟨(R u90 Z908 90),Z1868,Z2685,Z3656⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3876,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u20 Z1195 20),Z2191,Z2906⟩,⟨(R Z594 u74 74),(R u90 Z1538 90),Z2353,Z3268⟩,⟨Z772,Z1723,(R u57 Z2493 57),Z3456⟩,⟨(R u20 Z978 20),(R u37 Z1910 37),Z2757,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1051,Z2026,Z2791⟩,⟨⟨(R u1 Z389 1),Z4002,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u90 (R (R Z1335 u74 74) u89 89) 90),Z2238,(R u57 Z3010 57)⟩,⟨Z657,Z1581,Z2385,(R Z3315 u124 124)⟩,⟨Z801,(R Z1763 u97 97),(R Z2593 u122 122),Z3536⟩⟩,⟨⟨⟨Z178,Z3801,Z178,Z178⟩,Z1127,(R Z2059 u103 103),Z2815⟩,⟨⟨Z494,(R (R Z4150 u60 60) u124 124),Z494,Z494⟩,(R u91 Z1426 91),(R Z2275 u124 124),(R Z3182 u61 61)⟩,⟨Z705,Z1611,Z2421,Z3372⟩,⟨(R u65 Z843 65),Z1843,(R u20 Z2651 20),Z3617⟩⟩,⟨⟨⟨Z287,Z3830,Z287,Z287⟩,(R u71 Z1165 71),Z2142,(R Z2858 u103 103)⟩,⟨Z551,Z1510,Z2339,(R u125 Z3239 125)⟩,⟨(R u71 Z746 71),Z1644,Z2473,Z3427⟩,⟨(R u20 Z921 20),(R u37 Z1876 37),(R u37 Z2703 37),Z3663⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3880,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u20 Z1200 20),Z2195,Z2910⟩,⟨(R Z598 u74 74),(R u90 Z1543 90),Z2361,Z3278⟩,⟨Z776,Z1728,Z2541,Z3500⟩,⟨(R u20 Z989 20),Z1931,Z2764,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1083,Z2031,Z2795⟩,⟨⟨Z410,Z4050,Z410,Z410⟩,(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122),Z2253,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z665,(R u91 Z1586 91),Z2392,Z3321⟩,⟨Z805,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2617,Z3591⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3809,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R Z2829 u39 39)⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4158,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,(R Z1470 u61 61),(R Z2299 u61 61),(R u125 Z3193 125)⟩,⟨(R u7 Z716 7),Z1616,Z2435,Z3384⟩,⟨(R u20 Z865 20),Z1848,Z2659,Z3632⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3837,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1174 71),(R (R (R Z2167 u74 74) u105 105) u122 122),Z2881⟩,⟨Z568,Z1520,Z2343,(R u125 Z3251 125)⟩,⟨Z758,Z1650,Z2480,Z3434⟩,⟨(R u91 Z958 91),(R u101 Z1892 101),(R Z2722 u61 61),Z3670⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3885,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1217,(R (R Z2220 u105 105) u123 123),(R u57 Z2917 57)⟩,⟨Z609,Z1550,Z2367,(R Z3289 u60 60)⟩,⟨Z785,(R Z1735 u33 33),Z2562,Z3508⟩,⟨(R u20 Z994 20),(R u101 Z1936 101),Z2768,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3753,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1028,(R u101 Z1941 101),Z2776⟩,⟨⟨(R u71 Z365 71),Z3952,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1229 u84 84),Z2225,(R u57 Z2926 57)⟩,⟨Z626,Z1562,Z2372,Z3299⟩,⟨Z794,Z1753,Z2567,Z3519⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3783,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1101,Z2049,Z2804⟩,⟨⟨Z447,Z4106,Z447,Z447⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2262,(R u125 (R u121 Z3144 121) 125)⟩,⟨Z682,(R u91 Z1597 91),(R Z2408 u39 39),Z3327⟩,⟨(R u1 Z817 1),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2642 u113 113) u123 123),Z3602⟩⟩,⟨⟨⟨Z261,Z3823,Z261,Z261⟩,(R u7 Z1145 7),Z2130,Z2836⟩,⟨⟨(R u91 Z531 91),(R (R Z4166 u60 60) u124 124),(R u91 Z531 91),(R u91 Z531 91)⟩,(R Z1494 u89 89),(R u125 (R u101 Z2322 101) 125),Z3230⟩,⟨(R u7 Z725 7),Z1631,Z2460,Z3394⟩,⟨(R u90 Z895 90),Z1865,Z2674,Z3652⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3873,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u20 Z1187 20),Z2185,Z2888⟩,⟨Z579,(R u90 Z1533 90),Z2348,Z3264⟩,⟨Z769,Z1657,Z2486,Z3451⟩,⟨(R u20 Z973 20),(R u37 Z1907 37),Z2753,Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,Z1038,Z2023,Z2784⟩,⟨⟨(R u71 Z370 71),Z3965,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1254 57),Z2232,(R u57 Z2951 57)⟩,⟨(R Z651 u69 69),(R Z1578 u27 27),Z2380,Z3306⟩,⟨Z798,Z1758,(R (R Z2589 u113 113) u122 122),Z3530⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3791,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1124,Z2055,Z2810⟩,⟨⟨Z458,(R (R Z4137 u60 60) u124 124),Z458,Z458⟩,(R u20 Z1411 20),(R Z2272 u124 124),(R Z3179 u61 61)⟩,⟨Z702,Z1607,Z2414,Z3339⟩,⟨(R u1 Z828 1),Z1836,Z2647,Z3614⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3827,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1151,Z2139,Z2850⟩,⟨Z546,Z1504,Z2333,(R Z3234 u61 61)⟩,⟨(R u71 Z740 71),Z1636,Z2468,Z3417⟩,⟨(R u90 Z910 90),Z1869,(R (R Z2697 u84 84) u124 124),Z3658⟩⟩,⟨⟨⟨Z334,Z3877,Z334,Z334⟩,Z1196,Z2192,Z2907⟩,⟨(R Z595 u74 74),(R u90 Z1539 90),Z2356,Z3272⟩,⟨Z773,Z1724,(R u57 Z2497 57),Z3458⟩,⟨(R u20 Z981 20),(R u37 Z1912 37),Z2758,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1073 u69 69),Z2028,Z2792⟩,⟨⟨(R u1 Z392 1),Z4005,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2241,(R u57 Z3011 57)⟩,⟨Z659,Z1582,Z2386,Z3317⟩,⟨Z802,Z1765,Z2594,Z3555⟩⟩,⟨⟨⟨Z180,Z3803,Z180,Z180⟩,Z1128,(R u57 Z2067 57),Z2817⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,(R u90 Z1432 90),Z2276,(R Z3183 u61 61)⟩,⟨(R u7 Z710 7),Z1613,(R Z2430 u103 103),Z3373⟩,⟨(R u65 Z849 65),Z1844,Z2653,Z3618⟩⟩,⟨⟨⟨Z288,Z3832,Z288,Z288⟩,(R u71 Z1167 71),Z2143,Z2859⟩,⟨Z557,Z1514,Z2340,(R u125 Z3241 125)⟩,⟨(R u71 Z748 71),Z1645,Z2474,Z3430⟩,⟨(R u20 Z924 20),(R u37 Z1885 37),(R u37 Z2710 37),Z3665⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1202,Z2196,Z2911⟩,⟨Z599,(R u90 Z1544 90),Z2362,Z3279⟩,⟨Z777,Z1729,Z2553,Z3501⟩,⟨(R u20 Z991 20),(R u101 Z1932 101),Z2765,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1092,(R Z2033 u39 39),Z2796⟩,⟨⟨(R u65 Z424 65),(R (R Z4062 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u91 Z1373 91),Z2254,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z670,Z1588,Z2394,Z3322⟩,⟨Z806,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2618,Z3593⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3816,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R Z2831 u39 39)⟩,⟨⟨(R u91 Z522 91),(R (R Z4159 u60 60) u124 124),(R u91 Z522 91),(R u91 Z522 91)⟩,(R Z1471 u61 61),(R u101 Z2304 101),(R u125 Z3194 125)⟩,⟨(R u7 Z719 7),Z1627,Z2437,Z3385⟩,⟨(R u20 Z868 20),Z1849,(R u20 Z2660 20),Z3635⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1175 71),(R (R (R Z2168 u74 74) u105 105) u122 122),Z2883⟩,⟨Z569,(R Z1525 u26 26),Z2344,(R u125 Z3252 125)⟩,⟨Z759,Z1651,Z2482,Z3439⟩,⟨(R u91 Z961 91),(R u101 Z1901 101),(R u101 Z2729 101),Z3675⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3886,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1222,(R Z2221 u123 123),(R u57 Z2918 57)⟩,⟨Z618,Z1553,Z2368,Z3292⟩,⟨Z787,Z1749,Z2563,Z3509⟩,⟨(R u20 Z995 20),(R u101 Z1937 101),Z2770,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1030,Z1957,Z2780⟩,⟨⟨(R u71 Z366 71),(R (R Z3957 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1231 u84 84),Z2227,(R u57 Z2927 57)⟩,⟨Z631,Z1563,Z2373,Z3300⟩,⟨Z795,Z1754,Z2583,Z3521⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3784,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1102,Z2051,Z2806⟩,⟨⟨Z451,Z4110,Z451,Z451⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2264,(R u125 (R u121 Z3149 121) 125)⟩,⟨(R Z699 u74 74),(R u91 Z1598 91),Z2409,Z3328⟩,⟨(R u1 Z819 1),Z1818,(R (R Z2644 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨Z262,Z3824,Z262,Z262⟩,(R u7 Z1146 7),Z2135,Z2837⟩,⟨(R u91 Z535 91),Z1500,Z2329,Z3231⟩,⟨(R u71 Z733 71),Z1632,Z2461,Z3397⟩,⟨(R u90 Z899 90),Z1866,Z2676,Z3653⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3874,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u20 Z1193 20),Z2188,Z2900⟩,⟨Z591,Z1534,Z2349,Z3266⟩,⟨Z770,Z1658,Z2487,Z3452⟩,⟨(R u20 Z976 20),(R u37 Z1908 37),Z2754,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1046 u5 5),Z2024,Z2786⟩,⟨⟨Z386,(R (R Z3977 u60 60) u124 124),Z386,Z386⟩,(R (R Z1256 u26 26) u27 27),Z2234,(R u57 Z2952 57)⟩,⟨Z652,(R Z1579 u27 27),Z2382,Z3310⟩,⟨Z799,(R Z1760 u97 97),(R (R Z2591 u113 113) u122 122),Z3531⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3792,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1125,Z2056,Z2811⟩,⟨⟨(R Z465 u26 26),(R (R Z4144 u60 60) u124 124),(R Z465 u26 26),(R Z465 u26 26)⟩,(R u91 (R u90 Z1421 90) 91),(R Z2273 u124 124),(R Z3180 u61 61)⟩,⟨(R Z703 u74 74),Z1608,Z2415,Z3353⟩,⟨Z833,Z1839,Z2648,Z3615⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3828,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1161 71),Z2140,(R Z2855 u103 103)⟩,⟨Z547,Z1508,Z2335,(R Z3235 u61 61)⟩,⟨(R u71 Z742 71),Z1639,Z2470,Z3424⟩,⟨(R Z913 u84 84),Z1870,(R (R Z2699 u84 84) u124 124),Z3660⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3878,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1197,Z2193,Z2908⟩,⟨(R Z596 u74 74),Z1540,Z2358,Z3273⟩,⟨Z774,Z1726,(R u57 Z2499 57),Z3469⟩,⟨(R u20 Z982 20),(R u37 Z1913 37),Z2760,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1075 u69 69),Z2029,Z2793⟩,⟨⟨(R u1 Z398 1),(R (R Z4014 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122),Z2250,(R u57 Z3013 57)⟩,⟨Z661,(R u91 Z1584 91),Z2388,Z3318⟩,⟨Z803,Z1773,Z2615,Z3557⟩⟩,⟨⟨⟨Z182,Z3805,Z182,Z182⟩,Z1129,(R u57 Z2070 57),Z2821⟩,⟨⟨Z500,Z4154,Z500,Z500⟩,Z1447,(R u37 Z2278 37),Z3184⟩,⟨(R u7 Z713 7),Z1614,(R Z2432 u103 103),Z3375⟩,⟨(R (R Z859 u89 89) u113 113),Z1845,(R u20 Z2654 20),Z3619⟩⟩,⟨⟨⟨Z290,Z3833,Z290,Z290⟩,(R u71 Z1169 71),(R (R Z2164 u105 105) u122 122),Z2862⟩,⟨Z564,Z1515,Z2341,Z3246⟩,⟨(R u71 Z749 71),Z1647,Z2476,Z3432⟩,⟨(R (R Z943 u3 3) u27 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2712 37),Z3666⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3882,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1210,(R (R Z2217 u105 105) u123 123),(R u57 Z2914 57)⟩,⟨Z602,(R u90 Z1545 90),Z2365,Z3280⟩,⟨Z778,Z1730,Z2557,Z3505⟩,⟨(R u20 Z992 20),(R u101 Z1933 101),Z2766,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1097,(R Z2034 u39 39),Z2798⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z4063,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,(R u91 Z1375 91),Z2256,(R u125 (R u121 Z3138 121) 125)⟩,⟨Z675,Z1589,Z2401,Z3323⟩,⟨Z809,Z1799,Z2619,Z3595⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z3818,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,(R u7 Z1139 7),Z2117,(R Z2832 u39 39)⟩,⟨⟨Z523,(R (R Z4162 u60 60) u124 124),Z523,Z523⟩,(R Z1472 u61 61),(R u125 (R u101 Z2310 101) 125),Z3199⟩,⟨(R u7 Z720 7),Z1628,Z2456,Z3386⟩,⟨(R u20 Z876 20),Z1852,(R u20 Z2663 20),Z3642⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1182,(R (R Z2169 u74 74) u122 122),Z2884⟩,⟨Z570,(R u90 Z1527 90),Z2345,(R u125 Z3253 125)⟩,⟨Z761,Z1653,Z2483,Z3443⟩,⟨(R (R Z966 u67 67) u84 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u125 (R u101 Z2734 101) 125),Z3689⟩⟩,⟨⟨⟨Z360,Z3888,Z360,Z360⟩,Z1223,(R (R Z2222 u105 105) u123 123),(R u57 Z2920 57)⟩,⟨(R Z620 u5 5),Z1555,Z2369,Z3293⟩,⟨Z788,Z1750,Z2564,Z3510⟩,⟨(R u20 Z996 20),(R u101 Z1938 101),Z2771,Z3739⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
