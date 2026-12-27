import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2486754 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1597519) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2523186) (lf 8255152219) (lf 14093884496544365527102)) (node (lf 927837191354318982) (lf 2621472) (lf 141302345490653) (lf 3391797)) (node (lf 10330573011789929414664) (lf 1794253) (lf 991337) (lf 3457381)) (node (lf 123705863938201) (lf 121510330785989) (lf 16443547861) (lf 15301927012))) (node (node (node (lf 9463472261) (lf 13893173320) (lf 9463472261) (lf 9463472261)) (lf 101717107859607) (lf 53332555767837) (lf 17249009888)) (node (lf 12013707411) (lf 117111747322053) (lf 15369789603) (lf 3473729)) (node (lf 102815008792731) (lf 14832738501) (lf 15906668748) (lf 3539313)) (node (lf 6912532515) (lf 122609976533143) (lf 17114783975) (lf 117657945423896))) (node (node (node (lf 1368199) (lf 15435874383) (lf 1368199) (lf 1368199)) (lf 105015911276699) (lf 53332690034775) (lf 3162383)) (node (lf 83418980732527781374738436) (lf 98531217785703672605851654) (lf 1892455) (lf 3244363)) (node (lf 1302559) (lf 53331750363153) (lf 24696963152) (lf 3473789)) (node (lf 129205167055019) (lf 66526426882073) (lf 141303956185273) (lf 125354795368476))) (node (node (node (lf 9887797112474236461060) (lf 139652339056726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8523341871) (lf 9371954918371161129118) (lf 3277089)) (node (lf 100615582834835) (lf 128106595147973) (lf 1908841) (lf 3539287)) (node (lf 1318945) (lf 14430150867) (lf 2007267) (lf 12482723847)) (node (lf 16040583343) (lf 136904298930391) (lf 8523833403) (lf 139650191573046)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 2523156) (lf 14967070931) (lf 141304358887647)) (node (lf 2214731785) (lf 680003) (lf 8302034753247350751392) (lf 3522869)) (node (lf 101715094462601) (lf 1794243) (lf 128108608659657) (lf 3408231)) (node (lf 1335331) (lf 8117540287063797563540) (lf 8121147479) (lf 16644104312))) (node (node (node (lf 11074117765) (lf 125357748158536) (lf 11074117765) (lf 11074117765)) (lf 9076653869361651925142) (lf 6241820701) (lf 3227907)) (node (lf 14161240211) (lf 117111478853765) (lf 1876069) (lf 3227973)) (node (lf 120409073885339) (lf 663631) (lf 8523735143) (lf 3408249)) (node (lf 88859811120685952352403462) (lf 9076770979996205891734) (lf 16577781943) (lf 136349643374616))) (node (node (node (lf 4899020805) (lf 17046683727) (lf 4899020805) (lf 4899020805)) (lf 9224227824150619963546) (lf 69825364451415) (lf 3326223)) (node (lf 86321931657349) (lf 8486466157489704943750) (lf 108203214782563847118798886) (lf 3178833)) (node (lf 4228112407) (lf 123709085556937) (lf 974947) (lf 3383707)) (node (lf 20133003276) (lf 66526426865737) (lf 9445854497302812360888) (lf 102266795671606))) (node (node (node (lf 385041) (lf 139653010145376) (lf 385041) (lf 385041)) (lf 105015911309471) (lf 53332690051105) (lf 3375401)) (node (lf 118209782161559) (lf 128107132035269) (lf 7047274597) (lf 3277151)) (node (lf 2214830105) (lf 14430134419) (lf 2023651) (lf 1597575)) (node (lf 450611) (lf 123709622493385) (lf 16846250171) (lf 12482895930)))) (node (node (node (node (lf 1597603) (lf 15302418532) (lf 1597603) (lf 1597603)) (lf 11437512784544503578662) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 10805715081) (lf 1728707) (lf 1859683) (lf 3473719)) (node (lf 119309428007061) (lf 5436448837) (lf 1925227) (lf 3539303)) (node (lf 11476983971) (lf 9003002018649834291348) (lf 8523800631) (lf 100065759117336))) (node (node (node (lf 13221798021) (lf 14227767375) (lf 13221798021) (lf 13221798021)) (lf 136901614297241) (lf 123709890977949) (lf 3350935)) (node (lf 5704425491) (lf 125907840311429) (lf 195720049893444) (lf 3375433)) (node (lf 981886983952621714) (lf 1712335) (lf 69826438291503) (lf 3506553)) (node (lf 127005875364007) (lf 53332287348821) (lf 206716307161176) (lf 10469531676))) (node (node (node (lf 79791760533807327459983364) (lf 125358553464916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1564735) (lf 140202833862875) (lf 3277079)) (node (lf 702645114753925252) (lf 44535120453641) (lf 131407277777063) (lf 3473749)) (node (lf 14966595743) (lf 1008921229322191048) (lf 1007699) (lf 3506559)) (node (lf 4228243499) (lf 53332287234073) (lf 9445854496202495295672) (lf 12214460470))) (node (node (node (lf 1302673) (lf 136354877866086) (lf 1302673) (lf 1302673)) (lf 140200551833775) (lf 53332555735073) (lf 3506473)) (node (lf 7895918115861830975622) (lf 7969930299079227113608) (lf 8121032807) (lf 3440993)) (node (lf 53328528744465) (lf 51132995510293) (lf 2056403) (lf 1695879)) (node (lf 3959873587) (lf 119311307448473) (lf 25502367836) (lf 123157785346106)))) (node (node (node (node (lf 1409359877) (lf 16644595832) (lf 1409359877) (lf 1409359877)) (lf 101717107957927) (lf 6241869909) (lf 9408965512754617893054)) (node (lf 1543675923) (lf 55531042054213) (lf 7181492323) (lf 3277119)) (node (lf 7969822190145161576596) (lf 6241755149) (lf 16040943787) (lf 3408241)) (node (lf 8338730055520019054755) (lf 103367511405016791359471638) (lf 17114800375) (lf 109961363914776))) (node (node (node (lf 319495) (lf 15033172047) (lf 319495) (lf 319495)) (lf 1531963) (lf 123709890863261) (lf 3547567)) (node (lf 5704458261) (lf 8412670172895966150788) (lf 9003074085041039229124) (lf 3490121)) (node (lf 121508719730829) (lf 1712209) (lf 140203773452463) (lf 3375485)) (node (lf 19865075750) (lf 53332287348809) (lf 141303956283609) (lf 13892812828))) (node (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 8523341883) (lf 140202699612375) (lf 3473689)) (node (lf 30238650343447) (lf 99135754491495030974873608) (lf 8781695141208057757862) (lf 3408215)) (node (lf 12819095703) (lf 5839167571) (lf 679987) (lf 10469212167)) (node (lf 12819226795) (lf 119311441764553) (lf 1007707) (lf 123157516910646))) (node (node (lf 1433735) (lf 2621502) (lf 12986944728738332016672) (lf 3440941)) (node (lf 13745439023113) (lf 630851) (lf 860261) (lf 3539297)) (node (lf 88521357631641) (lf 12544200348022960848916) (lf 1728691) (lf 14362402902)) (node (lf 12282388643) (lf 136904298930329) (lf 69826438225983) (lf 139650460008506))))) (node (node (node (node (node (lf 1106053) (lf 14227767363) (lf 1106053) (lf 1106053)) (lf 20669939732) (lf 14967087323) (lf 14093884494345342271550)) (node (lf 1187857) (lf 1597507) (lf 141302345490649) (lf 3424565)) (node (lf 10330573015638421454856) (lf 1925325) (lf 860233) (lf 3506533)) (node (lf 123705863938193) (lf 117112149942421) (lf 2023543) (lf 15435874311))) (node (node (node (lf 10000343173) (lf 116561655005256) (lf 10000343173) (lf 10000343173)) (lf 105015642841239) (lf 6510321741) (lf 3162371)) (node (lf 14161191059) (lf 125907840344261) (lf 15772475619) (lf 3506497)) (node (lf 120407194837147) (lf 15906480325) (lf 1957999) (lf 3359091)) (node (lf 3691372583) (lf 9076798002144061571270) (lf 17114783959) (lf 123155503644696))) (node (node (node (lf 1630343) (lf 15436734566) (lf 1630343) (lf 1630343)) (lf 7010609527555859234970) (lf 69825498701911) (lf 3211535)) (node (lf 86321931657363) (lf 127008023060679) (lf 61029808365607) (lf 3260747)) (node (lf 2214846491) (lf 5436416017) (lf 202317522337872) (lf 3506557)) (node (lf 129205167022243) (lf 53332287332425) (lf 141303956054201) (lf 126454307012636))) (node (node (node (lf 86321394720901) (lf 125359358771296) (lf 86321394720901) (lf 86321394720901)) (lf 8523341855) (lf 1843297) (lf 3211559)) (node (lf 118207768879251) (lf 110514274869385) (lf 7047274597) (lf 3244381)) (node (lf 2214846493) (lf 14698586323) (lf 2007251) (lf 12483354682)) (node (lf 1450158) (lf 136903762043081) (lf 17114816747) (lf 12482797626)))) (node (node (node (node (lf 1335431) (lf 15033172035) (lf 1335431) (lf 1335431)) (lf 1499191) (lf 16846151899) (lf 141304358887615)) (node (lf 5435957257) (lf 811075) (lf 9445746397716005191840) (lf 3359031)) (node (lf 119309428007063) (lf 1925315) (lf 136904835915977) (lf 3424615)) (node (lf 11208532131) (lf 9003002018649834406036) (lf 8121147447) (lf 17046683655))) (node (node (node (lf 13221601413) (lf 126457259802696) (lf 13221601413) (lf 13221601413)) (lf 9076626847213796245654) (lf 6241755165) (lf 3252619)) (node (lf 7748434236364146507923) (lf 125907571875973) (lf 1603338648727339076) (lf 3211591)) (node (lf 102815008776339) (lf 647239) (lf 7449927727) (lf 3424633)) (node (lf 100617059360931) (lf 9076798002144061472918) (lf 16577650871) (lf 139648178307096))) (node (node (node (lf 1677860873) (lf 17047347326) (lf 1677860873) (lf 1677860873)) (lf 9224218816401005428890) (lf 69825364418591) (lf 3178773)) (node (lf 117108525703317) (lf 1646665) (lf 108203214755541699262988326) (lf 3375445)) (node (lf 6375596055) (lf 114912724066449) (lf 974931) (lf 3408255)) (node (lf 2457612) (lf 48933972287513) (lf 9445854497302812229816) (lf 12214362166))) (node (node (node (lf 647215) (lf 126459138850916) (lf 647215) (lf 647215)) (lf 140200551866551) (lf 53332690018337) (lf 3408169)) (node (lf 118209782145171) (lf 114912455598217) (lf 8121032807) (lf 3318163)) (node (lf 2214830097) (lf 8043744303020015894674) (lf 2023635) (lf 13422878792)) (node (lf 483379) (lf 136904298930389) (lf 16846119099) (lf 13893058618)))) (node (node (node (node (lf 873787397950718084) (lf 15435874371) (lf 873787397950718084) (lf 873787397950718084)) (lf 11437512784544503578646) (lf 1810525) (lf 9445881521099733975230)) (node (lf 14026940553) (lf 1859779) (lf 6913040483) (lf 3506487)) (node (lf 101715631349897) (lf 6241787981) (lf 16040960235) (lf 3285391)) (node (lf 12013854883) (lf 1761367) (lf 7986798679) (lf 102264782405656))) (node (node (node (lf 1105927) (lf 14228774996) (lf 1105927) (lf 1105927)) (lf 12416630936) (lf 121510733455517) (lf 3449251)) (node (lf 1946361877) (lf 125908377182341) (lf 128108474425541) (lf 3408201)) (node (lf 1286173) (lf 1695943) (lf 110621361574202983892762670) (lf 3539321)) (node (lf 819750800901554310) (lf 48934106603593) (lf 1693419988264484952) (lf 13087506460))) (node (node (node (lf 84122371432581) (lf 126458065109076) (lf 84122371432581) (lf 84122371432581)) (lf 4228341815) (lf 140202833862871) (lf 3375385)) (node (lf 954848892909928580) (lf 48933703852101) (lf 128108608413863) (lf 3490133)) (node (lf 10671579287) (lf 941365585509941392) (lf 1007667) (lf 3539327)) (node (lf 4228243495) (lf 66526963769369) (lf 2056315) (lf 13893025846))) (node (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 140200551833759) (lf 12986944728738600517712) (lf 3522857)) (node (lf 7896026205551422750854) (lf 8560262138234951729288) (lf 7047274569) (lf 3473761)) (node (lf 6509830169) (lf 12544200349672429731908) (lf 2056371) (lf 14227767303)) (node (lf 3691405347) (lf 136903762026649) (lf 25502367836) (lf 125356808634426)))) (node (node (node (node (lf 4630585349) (lf 17046683715) (lf 4630585349) (lf 4630585349)) (lf 105015777091751) (lf 6241869853) (lf 141304358969569)) (node (lf 3422724115) (lf 46734143692805) (lf 6913024035) (lf 3375425)) (node (lf 7969822186296669536392) (lf 14027432133) (lf 9224444023324234498218) (lf 3441009)) (node (lf 11074289796) (lf 103367511432038939215052822) (lf 16712130791) (lf 10201194520))) (node (node (node (lf 581639) (lf 15034081376) (lf 581639) (lf 581639)) (lf 11585104751532957909018) (lf 121510330736797) (lf 3178761)) (node (lf 1946329093) (lf 1630279) (lf 9003074085041039229092) (lf 3539273)) (node (lf 6936696433977169445004) (lf 5436448841) (lf 1076488969238724782) (lf 3391869)) (node (lf 162734700544008) (lf 66526963769431) (lf 141303956283577) (lf 116558702215196))) (node (node (node (lf 684626317392527492) (lf 125358687682646) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228309039) (lf 140202699612319) (lf 3490073)) (node (lf 47832447000599) (lf 99135754527523827993837576) (lf 9076843046387410583718) (lf 3424599)) (node (lf 14966579351) (lf 6107603027) (lf 13651140118577370775602) (lf 10470088732)) (node (lf 16040452267) (lf 136903762043093) (lf 1007675) (lf 125356540198966))) (node (node (lf 1433759) (lf 21475344416) (lf 12986944727638820388896) (lf 3457325)) (node (lf 48930482233365) (lf 12175328519692063703106) (lf 8121032805) (lf 3375461)) (node (lf 123705863954589) (lf 12544200349672429617172) (lf 9224480056518695862450) (lf 15033171975)) (node (lf 12282388627) (lf 136903761928345) (lf 14093884496544902529118) (lf 13422362691))))) (node (node (node (node (node (lf 1335429) (lf 14228676692) (lf 1335429) (lf 1335429)) (lf 20669939732) (lf 14832853203) (lf 141304358985967)) (node (lf 1140957193) (lf 565315) (lf 141302345474257) (lf 3473717)) (node (lf 10330573015638421438472) (lf 1794255) (lf 8121032777) (lf 3539301)) (node (lf 123705863905425) (lf 134704470204565) (lf 8523817079) (lf 15436144742))) (node (node (node (lf 11074084997) (lf 117661166649416) (lf 11074084997) (lf 11074084997)) (lf 7010591510958326464662) (lf 6510321693) (lf 3187075)) (node (lf 10403111059) (lf 112713432342661) (lf 15504007331) (lf 3522881)) (node (lf 102814874558611) (lf 15906611405) (lf 7449960551) (lf 3252619)) (node (lf 6912598055) (lf 8191327264458147414166) (lf 17114783927) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 16643981391) (lf 1122313) (lf 1122313)) (lf 9224227824150620029098) (lf 53332690001951) (lf 3244303)) (node (lf 117108257235091) (lf 7896134315035445444742) (lf 61029808136231) (lf 3293515)) (node (lf 2214846487) (lf 6510223377) (lf 24696914000) (lf 3539325)) (node (lf 128654538793122) (lf 66526963769429) (lf 136904835801273) (lf 136349911810076))) (node (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (lf 96114251522628260181950494) (lf 53332690051161) (lf 3227943)) (node (lf 100615985504407) (lf 128107132035271) (lf 66527500755045) (lf 3277149)) (node (lf 2214846489) (lf 14295916691) (lf 2007219) (lf 1597447)) (node (lf 1450128) (lf 119311441666201) (lf 17114816731) (lf 13087752250)))) (node (node (node (node (lf 1335443) (lf 15033983072) (lf 1335443) (lf 1335443)) (lf 34638307581975) (lf 14967070875) (lf 141304358756543)) (node (lf 5436088337) (lf 1614019) (lf 9445746397715736690848) (lf 3408183)) (node (lf 88520954912905) (lf 1925339) (lf 136904835899593) (lf 3457383)) (node (lf 11476967587) (lf 9002984002601856041108) (lf 8523800679) (lf 17046757502))) (node (node (node (lf 11074183301) (lf 136352864600136) (lf 11074183301) (lf 11074183301)) (lf 9076653869361651826838) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 1220629) (lf 125908377247941) (lf 195720049893474) (lf 3227975)) (node (lf 120409073901723) (lf 778319) (lf 8523735087) (lf 3449251)) (node (lf 127005338427555) (lf 9076798001593970114710) (lf 2039929) (lf 100066027552796))) (node (node (node (lf 4899086345) (lf 117661971955796) (lf 4899086345) (lf 4899086345)) (lf 9224227823600260169882) (lf 105785658228184424664121374) (lf 3211543)) (node (lf 117108257235077) (lf 44535120453701) (lf 108203214782563847118569510) (lf 3391829)) (node (lf 6375858207) (lf 123709085556881) (lf 974899) (lf 3441023)) (node (lf 1433647) (lf 66526426865689) (lf 9187586568371679461560) (lf 13087719478))) (node (node (node (lf 9961593105864873607174) (lf 136354743648356) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 140200551866543) (lf 53332555800657) (lf 3424553)) (node (lf 118209782210711) (lf 128106595131529) (lf 7047274569) (lf 3375457)) (node (lf 6509830173) (lf 1744981) (lf 2023603) (lf 1695751)) (node (lf 417827) (lf 123709622493337) (lf 25502367836) (lf 116560715481146)))) (node (node (node (node (lf 1089541) (lf 15436636262) (lf 1089541) (lf 1089541)) (lf 11437512780695877238806) (lf 53332555817045) (lf 9445881521099197104318)) (node (lf 14027071633) (lf 1613893) (lf 7181475939) (lf 3522871)) (node (lf 6789122479188201341064) (lf 5436448781) (lf 15906726059) (lf 3309935)) (node (lf 15235080355) (lf 103367511432038939215151174) (lf 7986798647) (lf 10201096216))) (node (node (node (lf 73735) (lf 14362001487) (lf 73735) (lf 73735)) (lf 16644513974) (lf 123709890928845) (lf 3482023)) (node (lf 1677893637) (lf 7822338331541218279556) (lf 130307766132933) (lf 3424585)) (node (lf 103914654638235) (lf 1827023) (lf 140203773485287) (lf 3187075)) (node (lf 1035923583015338118) (lf 66526426882133) (lf 206716307046488) (lf 109961632350236))) (node (node (node (lf 110510650499205) (lf 136353669906516) (lf 110510650499205) (lf 110510650499205)) (lf 4228341807) (lf 123710025162911) (lf 3408153)) (node (lf 1237015) (lf 57729796874309) (lf 9076870068535266394310) (lf 3539285)) (node (lf 12819095707) (lf 1008921229322190992) (lf 811091) (lf 10200743943)) (node (lf 7449600047) (lf 66526426767385) (lf 1040507) (lf 116560447045686))) (node (node (node (lf 1695889) (lf 139654620758136) (lf 1695889) (lf 1695889)) (lf 860289795624386718) (lf 12986944728738600517664) (lf 3375405)) (node (lf 1253401) (lf 8560262142083443769480) (lf 8121032805) (lf 3490145)) (node (lf 6509830161) (lf 12544200349672429731860) (lf 1859795) (lf 14228185172)) (node (lf 3691405331) (lf 136904298930377) (lf 3113052) (lf 126456320278586)))) (node (node (node (node (lf 1409392645) (lf 17047249022) (lf 1409392645) (lf 1409392645)) (lf 105015777091735) (lf 53332555767885) (lf 17249059064)) (node (lf 3422740499) (lf 55531042086981) (lf 15504023779) (lf 3408193)) (node (lf 7969822190145161576584) (lf 14832771277) (lf 15906717924) (lf 3457393)) (node (lf 1368103) (lf 103367511432038389123694614) (lf 16712130775) (lf 13892780056))) (node (node (node (lf 1122439) (lf 15301640271) (lf 1122439) (lf 1122439)) (lf 105016045559987) (lf 1008927827197329612) (lf 3227913)) (node (lf 5704491029) (lf 56630687899719) (lf 9003056068993060733092) (lf 3162443)) (node (lf 8117288054694580748428) (lf 6510223437) (lf 1144045712696787118) (lf 3416479)) (node (lf 19865075720) (lf 53332287348761) (lf 136905641107641) (lf 117658213859356))) (node (node (node (lf 900799099506311300) (lf 126458199326806) (lf 900799099506311300) (lf 900799099506311300)) (lf 4228309023) (lf 140202699579551) (lf 3522841)) (node (lf 47832447049751) (lf 99135754527527676485877768) (lf 9076870068535266164902) (lf 3473751)) (node (lf 14966841503) (lf 5704933395) (lf 2023669) (lf 12214255623)) (node (lf 12819226791) (lf 119311441764505) (lf 8523833451) (lf 126456051843126))) (node (node (lf 1695903) (lf 21475344416) (lf 123710025212121) (lf 3522861)) (node (lf 10330320810210796666888) (lf 1695949) (lf 7047258185) (lf 3391845)) (node (lf 123705863954585) (lf 119311307530437) (lf 16712114405) (lf 15033491552)) (node (lf 12550824099) (lf 8265118743802991411352) (lf 14093884496544902529086) (lf 13423370312))))) (node (node (node (node (node (lf 1597573) (lf 14362001475) (lf 1597573) (lf 1597573)) (lf 20669939732) (lf 16846135515) (lf 141304358985951)) (node (lf 2214731789) (lf 581699) (lf 9445746397716005191888) (lf 3506485)) (node (lf 84122774184073) (lf 1925327) (lf 136904835916005) (lf 3359079)) (node (lf 1008894837821505680) (lf 9003002018649834406084) (lf 8121147495) (lf 16643981319))) (node (node (node (lf 13221568645) (lf 123158724870216) (lf 13221568645) (lf 13221568645)) (lf 9076653869361651925158) (lf 6241820749) (lf 3195139)) (node (lf 12013723795) (lf 125908377215173) (lf 15772442787) (lf 3547567)) (node (lf 120407060603027) (lf 1695823) (lf 8523735147) (lf 3375481)) (node (lf 6912663591) (lf 9076798002144061571222) (lf 16577781975) (lf 126454038577176))) (node (node (node (lf 1677795333) (lf 16644694136) (lf 1677795333) (lf 1677795333)) (lf 9224227824150620029082) (lf 69825498701855) (lf 3260687)) (node (lf 117108525670547) (lf 8486430125394151096454) (lf 108203214782563847118798918) (lf 3342667)) (node (lf 4228128799) (lf 101553310987325458780586000) (lf 1007735) (lf 3359103)) (node (lf 2457642) (lf 53332287332377) (lf 9445854497302812360920) (lf 139648446742556))) (node (node (node (lf 112710479093893) (lf 136354475212896) (lf 112710479093893) (lf 112710479093893)) (lf 105015911309487) (lf 53332690051153) (lf 3309863)) (node (lf 118208171548823) (lf 128106595147913) (lf 57731273498697) (lf 3211615)) (node (lf 6509830175) (lf 14698602707) (lf 2056439) (lf 1105987)) (node (lf 1466419) (lf 136903762043033) (lf 17114816699) (lf 109963645616186)))) (node (node (node (node (lf 1597587) (lf 15301640259) (lf 1597587) (lf 1597587)) (lf 65425170161687) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 14026940557) (lf 1630403) (lf 9445746396616225063072) (lf 3424567)) (node (lf 101715631349909) (lf 1053962173398220994) (lf 128108541542600) (lf 3506535)) (node (lf 12013838499) (lf 9003002017000365523092) (lf 8523800663) (lf 85772107743256))) (node (node (node (lf 13221666949) (lf 139651399532616) (lf 13221666949) (lf 13221666949)) (lf 9076653868811560468630) (lf 123709890978005) (lf 3293443)) (node (lf 46730922074131) (lf 117111747289221) (lf 1603338648727339076) (lf 3342663)) (node (lf 981871590655615122) (lf 909391) (lf 69826438324327) (lf 3473785)) (node (lf 127005875298467) (lf 1777753) (lf 206716307161192) (lf 102265050841116))) (node (node (node (lf 4899151881) (lf 123159530176596) (lf 4899151881) (lf 4899151881)) (lf 1548444) (lf 123710025195735) (lf 3227927)) (node (lf 117108525670533) (lf 57729796874311) (lf 131407277777095) (lf 3424597)) (node (lf 12819112095) (lf 123709085524113) (lf 1007715) (lf 3473791)) (node (lf 3154468903) (lf 66526963769417) (lf 9445854497302006923448) (lf 109963377180726))) (node (node (node (lf 1187975) (lf 139653278580836) (lf 1187975) (lf 1187975)) (lf 140200551866527) (lf 53332555800609) (lf 3457321)) (node (lf 6715326495144419672198) (lf 8560262142083443769540) (lf 860263) (lf 3408225)) (node (lf 2214797329) (lf 48933972369477) (lf 2056419) (lf 1105999)) (node (lf 417811) (lf 136903762026697) (lf 3113082) (lf 117660227125306)))) (node (node (node (node (lf 872488965) (lf 16643981379) (lf 872488965) (lf 872488965)) (lf 11437512784544503480342) (lf 6510321755) (lf 9445881518900173848766)) (node (lf 7674638256168252833928) (lf 46734412161093) (lf 6778806307) (lf 3359035)) (node (lf 7969714099905612644488) (lf 6241755205) (lf 16040943843) (lf 3375473)) (node (lf 12013887651) (lf 103367511432038939215151126) (lf 7986667575) (lf 13087473688))) (node (node (node (lf 188423) (lf 14362992726) (lf 188423) (lf 188423)) (lf 16644513944) (lf 123709890928797) (lf 3514795)) (node (lf 46730922074117) (lf 8412634141899923931268) (lf 128108474179749) (lf 3457353)) (node (lf 121508719730843) (lf 1958095) (lf 140203773485231) (lf 3219847)) (node (lf 19864535048) (lf 48934106603545) (lf 141303956283625) (lf 10469629980))) (node (node (node (lf 110511187370117) (lf 139652204838996) (lf 110511187370117) (lf 110511187370117)) (lf 4228341791) (lf 140202833862815) (lf 3424537)) (node (lf 30238247673875) (lf 99135754527527676485877828) (lf 9076870068535266394278) (lf 3359063)) (node (lf 14966579355) (lf 1728595) (lf 811059) (lf 10201653272)) (node (lf 11745452199) (lf 123709622509781) (lf 1007723) (lf 117659958689846))) (node (node (lf 1302663) (lf 1144019321196232862) (lf 12986944728738600452128) (lf 3391789)) (node (lf 18143619768341) (lf 8560262142083443753096) (lf 7047258185) (lf 3514795)) (node (lf 87046200935750735069642768) (lf 12544182333624451366932) (lf 1859763) (lf 14362001415)) (node (lf 12550856883) (lf 123709622395033) (lf 2089087) (lf 136351925076026)))) (node (node (node (node (lf 4630683653) (lf 13422420040) (lf 4630683653) (lf 4630683653)) (lf 135802505339063) (lf 6510321749) (lf 17249059040)) (node (lf 10134659219) (lf 97926681115943859833552900) (lf 15772459235) (lf 3440961)) (node (lf 7969822190145161560200) (lf 15906513101) (lf 15906717900) (lf 3482023)) (node (lf 3691307043) (lf 122610110881943) (lf 16712130743) (lf 116558433779736))) (node (node (node (lf 1237127) (lf 15302516836) (lf 1237127) (lf 1237127)) (lf 103916399648923) (lf 1826911) (lf 3178765)) (node (lf 5704425477) (lf 98530627489893313900199942) (lf 9003074083391570215076) (lf 3195211)) (node (lf 8117414157133615890572) (lf 6510223433) (lf 24696963176) (lf 3441021)) (node (lf 102816082649251) (lf 48934106505241) (lf 141303956185305) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 136353804124246) (lf 1155085) (lf 1155085)) (lf 8523341879) (lf 8265145767599913156766) (lf 3178785)) (node (lf 84022336846697872777953286) (lf 99135754527527676485861384) (lf 9076870067985174806694) (lf 3490135)) (node (lf 8191210140627843104918) (lf 6107619411) (lf 2056437) (lf 12214919222)) (node (lf 16040452263) (lf 123709622509769) (lf 8523833435) (lf 136351656640566))) (node (node (lf 1695919) (lf 21475344416) (lf 123710025212113) (lf 3375413)) (node (lf 10330573015638421454868) (lf 1679555) (lf 8121032777) (lf 3424613)) (node (lf 88521223381137) (lf 119311307530389) (lf 16712114389) (lf 15301640199)) (node (lf 12550824083) (lf 1794139) (lf 14093884496544902398014) (lf 1695811))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21de27a84eb10d5 0x21e63eb83bb0fb1 0x213a43dc2a7070d 0xe6243ec84d0776) (w 0x21fe2cb80db077a 0x69c26485570421 0x1fb414c83729103 0x202441c7e70fe6)) (q (w 0xc3a442c18302f6 0x1a02443c5e30bca 0x222e39488898e7a 0x1cec446c73d0e51) (w 0x22462f785af111f 0x1a0a449c5db0bdd 0x1c9436048958c66 0x225e00082fb0c52))) (q (q (w 0x1a9244cc73d0d99 0x7a410146a58c72 0x227638f87009137 0x2286256889f8d0a) (w 0x18a6000862b0c51 0x1b431387370c85 0x1cb434f462b8002 0x9ec452c72b1147)) (q (w 0x1a2e3a4868a914f 0x1d2438348a98d36 0x172a456c6fb1157 0x8c4457c3f30afe) (w 0x22ce39e873a9163 0x22de13d88b58d3a 0x1b4a45cc1eb0405 0x225439f48bb8c6e)))) (q (q (q (w 0x1b43188648917b 0x1926391855a8c63 0x17c245fc1850101 0xd941c548c18852) (w 0x22ec34348c3818a 0x1c8c3a48738918b 0x19522adc55b0be2 0x231e34087238e7a)) (q (w 0x1a22464c3610745 0x1d2434d46898c72 0x23361b1857a9197 0x1d34467c72d0db5) (w 0x1a3e396868e91a3 0xa02469c3810af5 0x1cb439548d582d2 0x1c2c396874c91af))) (q (q (w 0x236e3a4874691b3 0x1c2a34ac6390d29 0x232c3a3470b8e5a 0x1c5a465c5fd0e8f) (w 0x14fc2fd88dd91b6 0x2386459871891bf 0x1bba471c3610751 0x239e39d88e58e7a)) (q (w 0xfcc2e648e988ea 0x1bd637b86f491d7 0x1722476c8b50501 0xe2a477c59b0a0e) (w 0xdf425e48f1886e 0x1a9414048f38aea 0x190c39b86be91eb 0x149447bc06d05f6))))) (q (q (q (q (w 0x1d2438b48f98a56 0x23f60ab812e91f7 0x171a47fc68b0cd1 0x9e2480c59b0a0e) (w 0xf9442f48cb9196 0x186c42a490387f6 0x4a482c84f10ae 0x1bfa483c7e50ec6)) (q (w 0xd9405546ff8e5a 0x242e06280129213 0x24363ba88330101 0x2152487c4eb0b5d) (w 0x4a488c3fb07e2 0x22643944805900a 0x2456444869c9227 0x16ba48bc50d0b99))) (q (q (w 0x239436649198e52 0x1a0c396867891cb 0x19de39e86769237 0xdda48ec5a3074d) (w 0x242c1c6491f86b2 0x242e2c085750942 0xae2490c6330de1 0x248e17a82f30636)) (q (w 0x1bf2492c3630715 0x24a638c89278e7a 0x1c6237ec88d0df9 0x19ea495c1cb0cee) (w 0x24b63a0867b8e3e 0x24be198833305e9 0x202498c6350d09 0x15b41164933829e)))) (q (q (q (w 0x24d638c8544845b 0x24de146828f05e5 0xbd417982a106a9 0x160415384bc9273) (w 0x24f638f87409277 0x24b60e5892d0bdd 0xb2249cc9391245 0x17c249fc59b0b3a)) (q (w 0x17c21bcc3790aa2 0x17542f749418bb6 0x229645282809287 0x251616185a70751) (w 0x1cba4a3c5e70499 0xa8c1aa49498c6a 0x252e49782f305ea 0x8224a6c57d0b99))) (q (q (w 0x2546140894f922a 0x16ba4a9c49d0971 0x245414049559116 0x173c2ae85d092af) (w 0x1746065811a8b9f 0x17424acc8c506ed 0x23ec38345d187e6 0x23ee20f847a8e0f)) (q (w 0x123a4adc3bb0b61 0x94413e495d8692 0x2586135822892bf 0x17fa4b1c4e10b5d) (w 0x60408b49658886 0x114c2d1861292cf 0x9b4137808092d3 0x25ae45285b084df)))))) (q (q (q (q (q (w 0x242235fc6bf05f5 0xa9c25c4125824a 0x25b62a985f09213 0xde24b3c3f712cd) (w 0x18cc31b873f0da6 0x1b3a1bcc6830d0e 0x18de39f86338e5a 0x1b3e257889f0401)) (q (w 0x1802369c54f0aa6 0xdda300c6030a8e 0x2e41e582030ab2 0x227e1ac83968c07) (w 0x25be0ab840d08c1 0x97c29484ef1101 0x15d426d48818b22 0x1cfa4b8c2c3128a))) (q (q (w 0x22f42f749738e5a 0x1862103c1eb040e 0x12b24bac247081a 0x7ac10049778926) (w 0x14a4221860092f3 0x3a416183a892f7 0x1eec3da836112fb 0xf3c3e187bd0f5a)) (q (w 0x16242c583af078a 0x16bc2da85830b0e 0x16d41e9878e92ff 0x1af417d497f92fe) (w 0x16142d746bd8c4a 0x1eec16188c89303 0xebc1ea83cd0f6a 0x1eec1e487b49307)))) (q (q (q (w 0xe9c1d583610586 0xebc4c1878f01d2 0x1ef43d684530b6a 0x161c2c4858b0f86) (w 0x16bc4c087c70b06 0x260c4bf87be9307 0x260e066838c92ff 0x9e24bfc50112fd)) (q (w 0xd9c1d1498584be 0x16142d8444f889e 0xa9c28484bc930f 0x1cd43254989893a) (w 0x30600080c10c46 0x99432387130d31 0x13c1a3464b80da 0x189432f86c902ee))) (q (q (w 0x6f40e9806d0c82 0x1b5a312c08d0372 0x2e410446d78e92 0x263644582009317) (w 0x263e0b988ed0bdd 0x26462a9854d1195 0x13a44c9c1a70371 0x12b42a785ee932b)) (q (w 0xdc01c8214932f 0x17bc45a82789333 0x80a4cdc5db04a6 0x69c108499d9116) (w 0x142426d499f8b2a 0x268624e85a70586 0xb724d1c0e90455 0x16d24d2c503067e))))) (q (q (q (q (w 0x5f445f49a7879e 0x15f41f38900917f 0x26ae45186569353 0x1b0a32dc6f70cb5) (w 0x1b94316c2fb0c5a 0x1b9607489448d87 0xdda4cec99d0b61 0xfe42e549ad8172)) (q (w 0x13c08249af8462 0x14342e349b18796 0xf1c0b980fe9367 0x26de0ce81b8936b) (w 0x26e614c84f70961 0x17324ddc46901fd 0x3a41d449bd87f6 0x2706493866a937f))) (q (q (w 0x1c8e08287230d99 0x414337871f0cb1 0x270e0b9804f037a 0x11ea360c6c105f5) (w 0x228c35a49c5867e 0xcfc0b982df04fe 0x228e451866c938f 0x6f2336c72d0cd9)) (q (w 0x244c1ba48a39146 0x244e2c483590b66 0x22960b688a50b69 0x19ba31ac6350cdd) (w 0x142c2e349499292 0x1a7c347899e9393 0x4c60ab81309397 0x157c1c38111071d)))) (q (q (q (w 0x26342d941118ae2 0x273e24984c6939b 0x1b24e8c8c70209 0x18e432e46438c86) (w 0x195e39686568c73 0x132a32ec93d0e01 0x165c1094701857a 0x23842a2493d81b6)) (q (w 0xdd24eac5ef13a7 0x19ba4ebc5f30c6e 0x24c64c5866f9262 0xdd24ecc6d70cd1) (w 0x277610289db8ab2 0x35e06c80d70c55 0xdd206cc1e90401 0xfd42e749df8aa2))) (q (q (w 0x278e20f837493c3 0x126624c849b112d 0x12b24f2c525112d 0x17ce2f989e78cba) (w 0xe424f4c5530aae 0x137a1c4c3890ac6 0x18dc2f843918aea 0x22342d8463793c6)) (q (w 0x774499473b8e76 0xb72446c22b0452 0xfa41c449338682 0x7a410a49eb886e) (w 0x414463820293db 0x26544e084ac93df 0x173a4f8c49309d2 0x67411749f38466))))))) (q (q (q (q (q (q (w 0x26ce2be89b293eb 0x172a4fbc4f90379 0xd841c649f98c3e 0x1b1e36382fa93f7) (w 0x176c4fec4250be1 0x2f44ed899c93ff 0x16c4394873d0d9a 0x276e30f85ce8d9b)) (q (w 0x80c462c8c506e9 0x280e1f083a69403 0x281643085970fc1 0x244011810d00b5) (w 0xeac1b38460821b 0x248436d4a078752 0xe5436b86b08db7 0x248627682bd05ae))) (q (q (w 0x1c6a31ec7250c79 0x150c395c72b0e5a 0x1aa639286a89413 0x188e39a86230001) (w 0xe52505c5d50bfd 0x2672506c35f0882 0x14640e24a0f92da 0x35421f83a69423)) (q (w 0x153439d896c9427 0x1a0c4b985f0942b 0x285e101854712e7 0x1f962f387e5110d) (w 0x17c2443c7630101 0x17542c2873b8e76 0x16c44478a0e9433 0x286e4b98202941f)))) (q (q (q (w 0x283e507854d142d 0x16ba50bc49d09a9 0x151c2f84a1d8a02 0x1cb4394873f0b62) (w 0x80434086830e7a 0xcfc2a24681942a 0x1cf61ac83988d07 0x159e30b85670c29)) (q (w 0x185613882730101 0x185e28284f11055 0xe8a50ac579074d 0x25ca202c4050806) (w 0x9c25e49738baa 0x28861ac8374943f 0xf43ad89670ead 0xa3415c4967807e))) (q (q (w 0x1fe422187ee8573 0xed442c4a238fe2 0x7a44cf4a25878a 0x9242b98242944f) (w 0x92638986468487 0xeaa323c045022d 0x17c2389c5a70586 0x15ac1d54a298baa)) (q (w 0xcc424643a5874a 0x2f450d43ab866a 0x28ae29a86109437 0x197e32087350cbd) (w 0x28b61e483c5104d 0x28be23982cd0729 0x23da32fc65f00d9 0x221a224c44b0892))))) (q (q (q (q (w 0x3a41d2444b8fd6 0x28c62298618910f 0x1043c685a5045d 0x100c3094a33807e) (w 0x140694407880e 0x16ac0768228946b 0x28e639f85f0946f 0x122251dc8db0e4d)) (q (w 0x17a41224a3d869e 0x19263a48648947f 0x12b2520c0eb0451 0x1d2434b4a438aae) (w 0x1d2621f86188d2f 0x1fba313c6270001 0x36c10a4a458586 0x16942f38618948f))) (q (q (w 0x286e2148a1a9493 0xe5a124c24900d9 0x1352525c35901b6 0x17c2526c5a70586) (w 0x124c26449df93be 0x202528c529149f 0xcd44b74a53869e 0x43601e810c92df)) (q (w 0x23ba508c1db1421 0xa3c16348ef8afa 0xb1614782c4858f 0x117a164c28f0591) (w 0xcdc29e445f866a 0xade14682b68a7b 0x11821b5c29106d5 0x289443e4461866a)))) (q (q (q (w 0x6ce02081b290fb 0x6d229dc3370a75 0xfc07741b58082 0x3ce01f80f281df) (w 0xd42078c03f01e1 0xcc41aa43518662 0xd4e198835286ab 0x17202dc03d00b5)) (q (w 0xa3415a405d807a 0x24062be8900856b 0x262249fc28f127d 0x9ac52449898b02) (w 0xd1e19483469493 0xb0215fc03b057d 0xd402842c18076 0xa7e142829e80a3))) (q (q (w 0x14ca226c32d0899 0xdc06f4533865e 0x6a601c81a881bf 0x243a501c59d1405) (w 0x169c4b8490f8b0e 0x292e1db8a4a92e3 0x242a491c9371245 0x17ac4ba490b8526)) (q (w 0x244e1da891292eb 0x35a24cc28b0931 0x164c49040d7806e 0x270e28189c29243) (w 0x28ba49bc9371271 0xca431249398772 0x182c289853c8c4b 0x631780008c17)))))) (q (q (q (q (q (w 0x1b2317c64500d9 0x1b1417d406d8c82 0x190638f86b685f7 0x1c72322c71f0e19) (w 0x1bdc35c46b78e3e 0x1b1637b86de8d73 0x19f235ac72d0d69 0x1a9c339467d8d4e)) (q (w 0x1b639a806c8ce7 0x1afa313c7370c4d 0x1c9435646a78e6e 0x193e392864e8d5b) (w 0x2332c7250cc9 0x1bac17d40018dd6 0xa4e149801285f7 0x4a146c28d0025))) (q (q (w 0xa4400942ff85fe 0xc2e18580128523 0x4a141c2830025 0xc24009428f851e) (w 0x1afe3b280128613 0x4a36fc8010025 0x207400946eb8ffa 0x1c3640880128def)) (q (w 0x4a38ec7b30025 0x2024009471f902a 0x1cb63e680128e4b 0x4a39ac8190025) (w 0x203400947378f2e 0x3e007830e8027 0xc3a003c007061d 0x1da418740118022)))) (q (q (q (w 0xafe14382be861f 0xafa160c2870581 0xcac16042bf8656 0xb1e19982c68583) (w 0xb22162c3330589 0xccc49f42c98666 0x182e0f0860a8ecb 0xa3a141c7670505)) (q (w 0xcc35f428f8086 0x1b7e3b786de8d7f 0x1baa187c771061d 0x1e3437b46eb8ed6) (w 0x1c363c0870c8def 0x1c7a38ec75b0e39 0x1de4392471f8f0a 0x1d6e3ba88048e4b))) (q (q (w 0x1cd2396c75f0e59 0x1d5c39b47358f12 0x4e3be80128e6f 0x81a3b4c5971495) (w 0x252c49b42078bb6 0x18960a386248ee3 0x13723bac28d071d 0x84226cc4d90ad2)) (q (w 0x7a4109456983d2 0x15942bc838e8f2f 0x157c2b8838c8f67 0x7b40f786288f9b) (w 0x20062c0887a8ffb 0x20160fb826b128d 0x1604404c49f0af5 0x21a41dd8860901b))))) (q (q (q (q (w 0x20562f584109023 0x206600983d30e6d 0xf0639b83c10e49 0x207629a84a30a35) (w 0x202c41c877b0c55 0x157c2b8838a90f7 0x54c05280f2926f 0x251e27d8862927f)) (q (w 0x252e2d0853509a9 0x12ec517c3230569 0x292e283849d097a 0x35a52ac66d0e35) (w 0xce417b4a57833e 0x1bb41bd847b052a 0x3c39a46cb8d96 0x68c52b4a598022))) (q (q (w 0x13c1e889a494af 0x44007871c94b7 0x44007890694bb 0xb7c1b8847a94bf) (w 0x13c281833f1362 0x2722530c173078e 0x15d426a4a638b36 0x13c28189c694cb)) (q (w 0xea43048a64938f 0x2e41014a65874a 0x29a6444820094cf 0x12c06b4a6b8d3a) (w 0xeb206bc10501fe 0x140c0de43918722 0x1c52c4a6d809e 0x297e0038a5e94b3)))) (q (q (q (w 0xdd2537c3e31365 0x1c6a3b4c7691376 0x22ec3b449bb8d6a 0x19fc34386d70cb6) (w 0x1da606d8359078e 0x29c62c685290bf9 0x2592539c50b13b5 0x1adc2a249658b1e)) (q (w 0x29de29386a694eb 0x29e613c874714e1 0x29ee20a841d0d8d 0x23462fd88d10729) (w 0x14f253ec0bf112d 0x29fe26a84db03be 0x1a7c35a865714c1 0x12ea530c6a30dea))) (q (q (w 0x6d2540c49d0a0e 0x11841d14a8383ba 0x24a429f4a8581da 0x194e36b86529253) (w 0x2a1e1f1850b13e5 0x29860b98a6104fd 0x2592544c09f01e1 0x12b2545c5e104b2)) (q (w 0x13a42564a8d913a 0x98c3174a8f8926 0x19143424a9184c2 0x2a5629184d49527) (w 0x22e2542ca850751 0x19bc0de4a9792ae 0xdc01a81009533 0x16642cf87e09537)))))))) (q (q (q (q (q (q (q (w 0x29760038a5c953b 0x2a7e0ce80d5045d 0x2a8628584930fe9 0x22ec10285591359) (w 0x12bc38287030d12 0x2a8e46e853e8e07 0x6e4248819d09ad 0x14a446f4aa5895a)) (q (w 0x125425648df89de 0x14a42c685fa954f 0x14fc35b86849553 0x2ab633281a89557) (w 0x2abe28683e31299 0x26ca558c50b0b99 0xfd45584ab387ea 0x14fc19e8a769563))) (q (q (w 0xa2c3244a778a8a 0xcb42fd4ab58512 0x2e445c4ab7865e 0x2aee0b7827e9573) (w 0x9ea55ec25504f1 0xdda55fc16504ae 0xdda560c289050a 0x6f218bc375062e)) (q (w 0xcb423c4377808e 0xa4c2bd4ac38652 0xcbc2a14ac58522 0x126c2654ac78652) (w 0x2b2e12c82789593 0x190a566c16d04f5 0x29de2a28a77068a 0x27d2567c6291521)))) (q (q (q (w 0x1ff436049f584a2 0x2b4e2c4889e95a3 0x6ea56ac17304f5 0x5bc3174a9f953e) (w 0x2b66229856695af 0x295e1088a570425 0x2b0654d8ac111ed 0x1d7224bc4970959)) (q (w 0xcb423949999332 0x109c2f64adb8652 0x1b0e361842c95bb 0x23da56fc16f0501) (w 0x23da570c77b1016 0x267a571c78b1036 0x14d430c41f183e2 0x1a241004ae58bc6))) (q (q (w 0x1ccc574c1eb15cf 0x5940ea88f695d7 0x9e42eb85d9084e 0x2b7c2f785f50502) (w 0x12940d784d695db 0x98413c4aef8b52 0x2bce10681ba95e3 0x1ccc57ac6890411)) (q (w 0x2be62aa84ca95ef 0x8ea24ac4950955 0x176c46041438286 0x95c0a1827a8477) (w 0x5140a584748287 0x52e51d85fe828b 0x85251dcaed0a7d 0x2b8207cc19f01f2))))) (q (q (q (q (w 0x107c39d4ae19072 0x18cc1bd473b878a 0xf1c4f1437b8e7e 0xd1419e88f895db) (w 0x23ea47cc5450a7e 0x5c61e3834502e2 0x1b421a2c3b71441 0xdec2f646418c82)) (q (w 0x2aca1bdc3c7083e 0x247a510c5990c36 0xda44a2491f876e 0x16745574afb81d6) (w 0x2a0451784bc955f 0x14e40d980050316 0x12742be84db09aa 0x1b143494a2f8b36))) (q (q (w 0x278628689e095fb 0x13f4255855506e5 0xf842e34aff8532 0x77c0d94b018b3a) (w 0x166c26d84d51607 0x2ae445e8940960b 0x1bfc3198afe960f 0xf0c20f85f10e7e)) (q (w 0x2c2e45e82009613 0x110c2fd4b0d8bde 0x1d042f74b0f8b1e 0x2c4e2568b11913a) (w 0x1a7458ac8b30be9 0x2c6620f8b178502 0x69c0dd4b1b82e6 0x1a7439f8a3a963b)))) (q (q (q (w 0x1a1444488950d6e 0x238429f4a3b9316 0x29b2590c943163f 0x1bfc2564b238ce6) (w 0x1fd424985f2964b 0x1384286850b0fe6 0x14dc30845f38baa 0x175c2ec86c6964f)) (q (w 0x15d41c64b298bda 0x114c4644b2b8ac2 0xa9c59584bc965b 0x15641ca4b2b8b02) (w 0x1c3c34a86c5133e 0x16540d384cb0e22 0x267c57e8394965f 0x13cc59785570aaa))) (q (q (w 0x7d43134afd8b2a 0x7ec14641f583e6 0x70c0cc4b2f83f2 0x16ac07488e28333) (w 0x123c22b8a528387 0x29c0794a538916 0x1a4632286909663 0x2cce21b80cb0715)) (q (w 0x11d24aac9550405 0x196c37a80ff1426 0x131c0d089e4966b 0x256410249e58996) (w 0x81638185570aaa 0x180a381c49913c9 0x12aa301c8891132 0x97c10949299252)))))) (q (q (q (q (q (w 0x6440e2495983d2 0x23362bf88cc93cb 0x25424f2c1d713c9 0x77c3084b37816a) (w 0xf6c4644b3983ba 0x22d42f74b3b8b3a 0x2cfe35b86a0967b 0x5fc0694b418a8a)) (q (w 0x2d0e08e811b01a7 0x9745a2c16704f5 0x2d261e788a4968f 0xa025a5c5790715) (w 0x127426d4b4d9146 0x271e1e889c6969f 0x2bf25a8c6c50e1d 0x194c07f4afd857a))) (q (q (w 0xfac2e54b53872e 0x97c4e5898496ab 0x81605c82049397 0x1f9a4dbc635136d) (w 0x13844dc84ad1542 0x291e0d38a469543 0xe545abc8990db1 0xe542a88b0e96b3)) (q (w 0x1c3c38586c50e9a 0x1c1c263470b898e 0x1c3e19f8a748e0f 0x27262cd83ef1391) (w 0x29d619f85030a85 0x150a5adc3fb1365 0x1da453347078e0e 0xad23b4c1e90172)))) (q (q (q (w 0x152c52b42b58062 0x7443254a578ab2 0x2d7e154898296bb 0x3a43f683c70f25) (w 0x2d861d783a51676 0x3341c680270235 0x2d960b6895096c7 0x2d9e1ca8555098d)) (q (w 0x1d443a786c50c8a 0x1fbc511897b057a 0x1d3e3fc85290fe2 0xe1a5b4c5df11ed) (w 0x22ac3584b6b86c2 0xe525b6c2d7098e 0x17745b44b6f86b2 0x239647283728bbb))) (q (q (w 0x186036863f00c1 0x2a04036c2b50971 0x15e40ae8a36856b 0x18fe1d283a9140e) (w 0x59c29685df14ed 0x1d3413f860112ca 0x29d22efc69f0e36 0x1364291860111ba)) (q (w 0x1a3c3fa8569033a 0x1fa412f85df0e9e 0x1d8c16287610fc6 0xee4281858f0596) (w 0x1fc43fc87ef1446 0x180647a86f88bbf 0x8c43c9817308f2 0x288c1dc85df0f92))))) (q (q (q (q (w 0x177e3f8833f0fde 0xe8c0ad809f01dd 0xcfc23c474f8752 0x16a40d7822e946f) (w 0x7c3814a7783f2 0x278c1b98099052e 0x22ac44c873d141a 0x1fa435886b30dae)) (q (w 0x164c27087610fc6 0x107c1ac87e7057a 0x107c2fa47038fda 0x2dc62bf87ed16d3) (w 0xe5c47c814904f9 0x100423684710aa2 0x1cfc2fa85ef08ce 0x1d843f187e90d3e))) (q (q (w 0x1bfc36b85450b26 0x9f624984ad0df6 0x123c308816112bd 0x17d42f784130ba6) (w 0x14a419c87f90c36 0x1c6c29f85450a46 0x119e2cf869f0e7e 0x119a236c5291641)) (q (w 0xfd424984e1164a 0x1bee459894288cf 0x58408e48f98d3a 0x283437287ee92bf) (w 0x1ce42e686d70ac6 0x17b43fa83fb0582 0xa743f386ab0d82 0x8c42a4854f0926)))) (q (q (q (w 0x26e455386270c52 0x1e4c25684b11542 0x1fa405c80bf0162 0x125c20f87610fc6) (w 0x1d1214ec59f09f2 0x1b962f8849795ea 0x1ff413d8adf1521 0x82410080b501f6)) (q (w 0x3ee3a286a50d12 0x1f8c3f489b99286 0x2a9e11887930ec2 0x104c10180ad0715) (w 0x22244c78b170aa6 0x1fbc3f6869d06c2 0x5cc1de83c70502 0x2a9c3fc861b0fe2))) (q (q (w 0xebc11885bb0f26 0x6543068226954f 0x241c5b087e50af6 0x31c17082a1165e) (w 0xe2c1c385cd005e 0x1f9c3d783610afe 0xf4421287ef0fda 0x1fc430f83bd078e)) (q (w 0xebc2cf87eb0ec6 0x1fe23f2c413154e 0x1fa43f2861b1372 0x6f23f2c7610fc6) (w 0x1fe42f987e7009e 0x17d43a286730c36 0xa022f9c4e10fca 0x17cc3f889b982e6))))))) (q (q (q (q (q (q (w 0x1f942fa87450d4a 0x15fc4c587ec8be7 0x1d1434485f30b9a 0x2a9c1d787e50bea) (w 0x183448e45f38b3e 0xec43f780e90452 0x15942b1857f0fda 0x1e4c55383af0b3e)) (q (w 0x279c2fa47e58be6 0x142c3f987f50926 0x107c1e187e70a1a 0x7e448349e789c2) (w 0x2d8c306822903f6 0x2bd60748361123a 0x1c645b0c9270959 0x124c5b9c27d16c7))) (q (q (w 0x143428587f30fea 0x2bd43f783b90fce 0x173427089e70fda 0x167c231861f0fca) (w 0x17cc3c98aa7075e 0x1fd423387f28fcb 0x167c558850d13cf 0x275416984b096eb)) (q (w 0x1cfc37f84e10baa 0x11b43fa42d39286 0xb4c3f9850716ef 0x1f9c30d87f909c2) (w 0x167c1d785cd16ea 0xb4e55387e50fe2 0x134c11581e71619 0x2de62cf8763058e)))) (q (q (q (w 0x8a411581dd04ed 0xea41d2857908aa 0x11563f780e916f2 0x29c42fe8a950fe9) (w 0x148c27c8b20952b 0x29425bcc56109aa 0x6745bc87f509c6 0x163c54a8251044e)) (q (w 0x15842ea89bf0fde 0x236c45585630aca 0x273a528c9430e72 0x273e271858d0a52) (w 0x89c0f080e504ed 0x6e254ac4d70456 0x2a540ce8b7989f2 0x294415d89cf0fea))) (q (q (w 0x1d144558673139f 0x16dc3f989430e72 0xb4c2b085650afa 0x1f943f8861b0ff2) (w 0x1e4c55383af0b3e 0x57413b42d38be6 0x17ce1d3822b03ba 0xe2c3f2c0cb0f5d)) (q (w 0x1852528c413084a 0x174411481190122 0x1ac436b839901aa 0xcfc15e82d70c3e) (w 0xb4c2cf87eb0ec6 0x15e42c984e10462 0x32c1c4829506ae 0x104c3f884250f5e))))) (q (q (q (q (w 0x17bc470827c952b 0x9f6270850d0fe6 0x11ec06a804512bd 0x1ad437a839905ba) (w 0x1ce439f87430dae 0x1fb24afc5f111c3 0xd5c4af841f152a 0x164c270823105a6)) (q (w 0x9f43f382bd067e 0xd644af4a958fe2 0x1f941c6495f883e 0xb5c23d829502da) (w 0x1cfc3a186b50dea 0x257c3f68a510be2 0x1f9c19f82bd152a 0x13843f882d304fa))) (q (q (w 0x164c2cf82310b9a 0x1f9647085f484fb 0x186431880830c29 0x10fc22285230a56) (w 0xe2414a892116da 0x109436387af0196 0x1fa43f284130846 0x1fac3b187610fc6)) (q (w 0x8c42e684e105a6 0xcfc3fc85930b3e 0x1b6c1ca46c7857a 0x59c22284770db7) (w 0x134383852b11ee 0x107c16b82dd052e 0xaf436387ed0e06 0x1f8c3f482cb067e)))) (q (q (q (w 0x173427082d30ec2 0xb5e2c9859f0462 0x1f9c2868b730fe5 0x17542eb85d905ae) (w 0x9f42e9854f0aa2 0x8c42e684e10fe2 0x151213ec7ef0b3e 0x275216bc54f16c6)) (q (w 0x11ca23bc7f1067e 0x11da363c5ed11ce 0x1f9c3f9833f05ae 0x9f43fa850b0a0e) (w 0x8c42e684e10fe2 0xb5c4ea427d8b3e 0x141c3f387f3067e 0x8a216bc4e10a16))) (q (q (w 0x26fc1d285790c1a 0x2c643f6447781d2 0xb9c08e81610fe2 0x187c57a8477058e) (w 0x9f416b80e90ec6 0x8c43f8859f0b9a 0x1bd449c837284fb 0x1cfc3a186d70c66)) (q (w 0x17542c785f10e72 0x1fc420f87f91446 0xb7216bc7ef06b2 0x274a306c4ed057a) (w 0x37a381c5f50a06 0x107c38140998132 0x1f963f38703867e 0x1f92470c73f0be9)))))) (q (q (q (q (q (w 0x9f41f987ed07f6 0xb34258427d8fe2 0x98c47b835f072a 0x236c37f84491416) (w 0x149c1a1833b0dae 0x275439c873f0a5a 0x141c3f989431642 0xb4c3b087e30fd2)) (q (w 0x2dd43f384e10baa 0x8c42cf83f90b9a 0x9f430d87f90b1e 0x138430d87f916ee) (w 0x9f42cf83f90b9a 0x17545ba84550462 0x186c1fc87f90b9a 0x9f62cf823104fa))) (q (q (w 0x9441afc8f904f1 0x13e45218b0c88ab 0x17544a1873f0dfe 0x1a742a98a688fcb) (w 0x239e0b98281131e 0x29b2387c5030e1d 0x125c4a149219262 0x2752498c0b9092f)) (q (w 0x190416f495f89ee 0x9ec4d581028c83 0x294646d8a0a9447 0x2c5a534c4630c3d) (w 0x23a42f84a9582e6 0xd6405c89e291d3 0x9f4473879293c7 0xd6420f8636954f)))) (q (q (q (w 0x2bd61f785cc8c6f 0x17ba58cc17312a1 0x13bc0dc4b638bae 0x13bc295854296db) (w 0x98413188f696e7 0x2dee056820896eb 0x1ff25bec2a70712 0x2dfe27c8b0d06ee)) (q (w 0x10dc5bf8b7d0fe5 0x2b7c46a8a910f5e 0x1a94344867304f2 0x1f8c3f489430e8a) (w 0x175413e87930ec2 0x1fc41f5861b0ff2 0x29b43c94b7f954e 0x250a5c0c67304fa))) (q (q (w 0x1f9c5c08b838e8a 0x1fc430d87f916fe 0x1a244c54b7f954e 0x1e4a5c2c7451703) (w 0x186c3fc827d1262 0x2a9c3f88b7f0fda 0x24c44e7879284fb 0x1ce445585650ac2)) (q (w 0x1fe44a187450ce6 0x16ec2cf87f10c36 0x15fc3f685b70b72 0x16de13e857d0fe6) (w 0x1a2437f829d0411 0x16dc5b887450e7e 0x1fcc2bf87ed05a6 0x2c4213ec27d0afa))))) (q (q (q (q (w 0xa6414ec4b10da6 0x2dc22dbc4f705a7 0x2a843f886ff0e7e 0x1fcc2e7850f08ce) (w 0x167c13e85cb0afa 0xb4c3f344678fea 0x15f43f984670a16 0x167c2e785cb09c2)) (q (w 0x24843f3446784fa 0x262a4e7c50b0b73 0x2a8627084931142 0x9e40e981650c95) (w 0x2a9e0dd8adf0502 0x2a843f989b30b71 0x9f42cf89cf0fea 0x273e23382310f26))) (q (q (w 0x1fcc51dc4f91475 0x1e4c4e785c70afa 0x1f8c3f484670462 0x119e13e859f0ec2) (w 0x2312102c2990409 0x25b42f88a670aa2 0x18cc4ee48c58172 0x23143a2873f0d12)) (q (w 0x153c2f648c58172 0x18cc44e873f0956 0xdb420f88830da2 0xa6427b82cb0952) (w 0xfe410287929107 0x1fbc1ac88830fe2 0x13de27b8467075e 0x2e4441855106f5)))) (q (q (q (w 0xf9c1f087930fe2 0x119c1d7829909ee 0x107c31988e086f7 0x1fbc3c987f113c6) (w 0x13de1f183fb07ea 0x119c1d7837b0fce 0x1fc420f88c486f7 0xebc27b48838f26)) (q (w 0x274c2fa44f788ce 0x8c42e484e111c3 0x1fc41fe841f067e 0x119c1b6827d0b3e) (w 0x1f9c1bd87f30afa 0x13dc2dc437b89ee 0x119c1bd83f90f26 0xf9c1f0888286f7))) (q (q (w 0xdee23383af06f6 0x5cc2708b410501 0x1e4c3f387f1067e 0x172445783ef07d6) (w 0x15fc13e859f0b96 0x1a821fec37b0fda 0x119e0b982810e1e 0x1fd43f984e112ed)) (q (w 0xfbc4e489b30b8e 0x1a7449384670fce 0x9f42cf81730502 0x1e4c1bd87ed0afe) (w 0x279a233c3fd0462 0xfac2e389c91366 0x9f42cf84670fe2 0x13de1bd87ed0afe))))))))) (q (q (q (q (q (q (q (q (w 0x22244938a430401 0x1c3e4fb866b0b73 0x220e3528673154d 0x1e4c27b8a6d0fcd) (w 0x2dca457c3fd0462 0x10dc325848f0672 0xa0456f87af02ca 0x19b434f88d504f2)) (q (w 0x1fd44418721115e 0x13c38787f31202 0x171c27084f70fce 0x1e4c23387f107d6) (w 0x1d843f483fd0462 0x15fc13e859f0416 0xff62fb837b0fda 0x82410080b50ff9))) (q (q (w 0x22be2cf88b09107 0x2cc0b489d10411 0x140c02788a292ef 0x13c5a648a384f2) (w 0x13dc3f389cf8a06 0xdec3f688af0f26 0xff61fe816104fa 0x1c3c3f9890116ed)) (q (w 0x1f9c1f58503009e 0x1e4c23384f70fe2 0x9f41bd87ed115e 0x12aa13ec3fd0ff2) (w 0x1b6c239437b8a9e 0x119e45986d887fb 0x3ca255c1610229 0x14a44c844f782b6)))) (q (q (q (w 0x238236dc25f1396 0x5d414049cb867e 0x25324e9c8f713a3 0x26124f1c59b0a0e) (w 0x279e2ea85ef116a 0x1fe4521c27d0f92 0x2a9e34480d89543 0x2d1c12d817511ed)) (q (w 0x2c225a0c2790502 0x1b4e27e82990da6 0x225444e873f132d 0x13f406c89978d0a) (w 0x264a584c27d0f92 0x8044c9c6850c6a 0x9f43e48b7183d2 0x28bc16b87ec96ef))) (q (q (w 0xb141d783f907e6 0x1d8c4d489010a0e 0x2d0216bc2cb04fa 0x105c21185d70d4a) (w 0x151447089d50e42 0x1fd42798b7696ff 0x1e4c58487f305ae 0x2c260f48a6a85af)) (q (w 0x2dfa5bbc27d0f92 0x186c3f8833f0a06 0x2ddc13c825f0ff2 0x1f243b087e30fd2) (w 0x17c216bc2d704fa 0x2e1e20b8b778bb2 0x176450684670be1 0x23ae2bf88ea88cf))))) (q (q (q (q (w 0xe22506c8b30cd5 0x1fb43d782a70196 0x2e26209841f084a 0x2e245c5cb0b0be9) (w 0x7a41fd8a210fe2 0x1f243c982d70fce 0x153c54642d784fa 0x13e406c8b0d0d0a)) (q (w 0x1f240f482d70fe6 0x1a9413c42d784fa 0x2e263a285ee951b 0x1f2416b89e70ff1) (w 0x1d142f842d784fa 0x14a45514b8d951a 0x27c43f94aa394e2 0x2e3e13e87c90a1a))) (q (q (w 0x5cc3f8861b15b1 0x9e256cc2d70502 0x1fbc56c8b9184a2 0x13242658523057a) (w 0x1fe4336869f0b2a 0x19a434588ab1102 0x2e3c3f3804f0376 0x9f43e484e1034e)) (q (w 0xf841d24b9385ae 0x29d43f88b9588a6 0x36c3f78ad90a46 0x267c10a825101aa) (w 0x22043fc8b930aae 0x1a2c455869f0e36 0x13c0dd86690cda 0x1d8c5c787e7058e)))) (q (q (q (w 0x165426084e105ae 0x1c6e13e87c9034e 0x1f9a56cc69f04f1 0x1fd416b850b1146) (w 0x8cc2e548a38e36 0x9f430d83eb171f 0x15fc2cd82d701ea 0x19cc57981029727)) (q (w 0x15143908af38c72 0x13c1e88173067e 0x15144dd82de972f 0x2e6e20c88f69733) (w 0x1b543828aff092a 0x19cc0de44958532 0xcec1a1849515ff 0x1fb41e582991732))) (q (q (w 0x1fe45cb87f11726 0x228c12d825f04ba 0x141c3f387f3009e 0x138438d87f50a16) (w 0x1f243b087e30fd2 0x189a24ac2d704fa 0x29b2057c0af016e 0x2bc08086590c6a)) (q (w 0xb5c027819f041a 0x1f8c3b0827d0f92 0x228e30d89f28e37 0x5cc3f787f107c2) (w 0x3d408089b101b6 0xb5c027827d0f92 0x6ec338865b0172 0x97c3fc84950e36)))))) (q (q (q (q (q (w 0x9f43e482d7009e 0x1c6e1a185448203 0x2bfc39081010c86 0x1d843f4825b04ba) (w 0xb5c027827d0f92 0x6ec47f82168203 0x148c14c892891ff 0x136c26e87f30922)) (q (w 0x6740d387f5145e 0xb142cb80db11fe 0x186c4f983e10fde 0x1f2407a87630b32) (w 0xb5c02782cb04fa 0x8cc2e6429986da 0x1fc414c8aa08923 0xb5c24a810114c2))) (q (q (w 0x10fc50187f08203 0x1fbc5058ad506c2 0x35406d88db0d3e 0x6ec47f86690cda) (w 0xa6616b827d0f92 0x15fc47fc0f50921 0xa640d387f50b36 0x1fb413e87c90ff2)) (q (w 0x125416b804f0202 0x187c2ef85c89253 0x166c49483eb07b6 0x1fe414c81a70fea) (w 0x13c24a827d0f92 0x4043f6857f05ae 0x5cc06d81028533 0x1a7c3f887ef0cae)))) (q (q (q (w 0x173413c83eb07b6 0x15fc16b827d0f92 0x1fb414c85990466 0x3d424a804f0202) (w 0x41214cc27d05ae 0x1a7c1c68657015a 0x5cc4e38ad5052a 0xf6c4f9861b0fe2)) (q (w 0x16443f787f906c2 0x1f2407a82990b2e 0xb5c027849504fa 0xa6608087ed0afe) (w 0x15fc16b849511fd 0x1fe42cc81010fda 0x9f43e4829904be 0xfac5cb87f08bbf))) (q (q (w 0x4043f682990bbe 0x40616b827d0f92 0x1fbc2bf859d0921 0xebc1e583bf0fda) (w 0x125413e80f50202 0x1182080c50305ae 0x56c1c582998806 0x167459d88e30e9e)) (q (w 0x177e1b083db0afe 0xddc0b281f50c85 0x1a943398abb04fe 0x1fcc27c853f0e42) (w 0x136c26e849d0a46 0x6740d381a30fea 0x1f8c3f4893d042e 0x36c2cb84950ec2))))) (q (q (q (q (w 0x166413e87c905ae 0x228a1bbca430ff2 0x2b543f844dd87ea 0xddc345869b09ba) (w 0x9f407a8a430ff2 0x4043f3849505ae 0xf1c20f847486ef 0xf8c2bf84909147)) (q (w 0x9f42ce82d701ea 0xa541ab837291ff 0xce421f82ef0746 0xf1c20f88fb1146) (w 0x226437a88ff0fda 0x5cc13f869d0d46 0x1f9c1f184dd0fe2 0x125416b80f50202))) (q (q (w 0x9f41bb87ef0b3a 0xf8c2b184909147 0xb5c07a81010fce 0xddc3f7859d092a) (w 0x1a543cb48ff84fa 0x10fc06a85ff0ea6 0xf8c47f83a30752 0x1fbc2ce81010fce)) (q (w 0x1fe42c885d506ee 0xdde13e87c91146 0x12462bf83ef0921 0x125416b827d01ea) (w 0xddc3b281010fce 0xd143f747978ec6 0x1a743518899166a 0x5cc1e3841f15aa)))) (q (q (q (w 0x1d8c1bb876505ae 0x2bb23b1c7970fda 0x1e5c3f6876306ae 0xb5c56a869d1132) (w 0x69c27781ba8ec7 0xb0c17b87f5008a 0x21fc1b987ef052a 0xce43b180b714ae)) (q (w 0x19b437a817111f6 0x1a8c34586d71132 0x2b5434d869d0d3e 0x1f8c3f48173083e) (w 0x125416b827d0f92 0xddc15d81010fce 0xb5c1e387970fda 0x291205bc7970fda))) (q (q (w 0x149c29687f50892 0x2aec2fe8a0b14e2 0x22cc34d874d15ba 0x1fa4346868b0d1e) (w 0x1f9c16b87610fc6 0x1e5c3f683770202 0x9f43e485910baa 0x282c29384488d1f)) (q (w 0x1d3455d8add0bfa 0x233c0d186a51166 0x1cf410b86e10db2 0x85e2c885d501b6) (w 0x112653888d91101 0xb0c3f783b7042d 0x175434784490fea 0x1f243b087e30fd2))))))) (q (q (q (q (q (q (w 0x4043f382d704fa 0x1e5c3f683770576 0x1fbc1ac887e842f 0x2dc34d83e30dae) (w 0x1fe426e87f115aa 0x3d413e87c9042e 0x4043f3849505ae 0x1e5c3f683770576)) (q (w 0x11c3918aec816f 0x15640f981f5015e 0xcf459441f3878e 0x1a34459863103eb) (w 0x107c34986f508f6 0x1bd40b88173078e 0x1d843f187e90d26 0x13743f8825d04b6))) (q (q (w 0x1f2405b825f0ff2 0x3d424a81010fce 0x2a1a10bc2d704fa 0x1fbc1f182c314ca) (w 0x13bc06a80db0fea 0x1be431c8af30206 0x5cc2cc804b02e2 0x1fe426e87f1078e)) (q (w 0x1f9c3e480b704be 0x9f407a84950202 0xb0c532417185ae 0x2bcc38884ca867b) (w 0xcf43fa84ef0936 0x41406a820d015e 0x1f243b087e30206 0xf8c2cc82d704fa)))) (q (q (q (w 0x1bc40fa847a820b 0x5cc32a86571166 0x2ba0fac41f078e 0x13bc56440f981f2) (w 0x834455833d0fea 0x26d406b86cb01aa 0x414022804701f2 0xafc1f189f303ea)) (q (w 0x107c1e385990fde 0x5cc32181f3042e 0x97c3fc84dd0fe2 0x3d424a81010fce) (w 0x18c435787e305ae 0x2dc12e825b02e2 0x1d843f4827d0f92 0x1cf45ab8344808f))) (q (q (w 0x69c0cf82c1015e 0xf1c02380db042a 0x190c0f98217083e 0x1fe426e87f102e6) (w 0x125408087e704be 0x1abc3f182d701ea 0x97412d81710c62 0x1fa413e87c9016e)) (q (w 0x239447d40478ec2 0xbd41798339052a 0xb0c0fa8103008a 0x83c3f787f507c6) (w 0x11c2a585970b2a 0xf1c20f81710c62 0x96c3b087e30fd2 0x13743f8817304ba))))) (q (q (q (q (w 0x1f2405b825f0ff2 0x3d424a81010fce 0x1fb2023c2d704fa 0x1fe42cc80470922) (w 0x4043f380b704be 0x3d413e87c9092a 0x155c265404785ae 0x1b7434a8645042a)) (q (w 0x132a057c5950dc2 0x15642aa82150d22 0xefc15e80af0732 0x3ba057c59501b6) (w 0x67c31540b782b6 0x108c35340d78346 0x1b9c22640f9882e 0x41632e89428203))) (q (q (w 0x2d520b8c4e31545 0x186c2e3419f8afe 0xf6c1c541a38b32 0x17320f9c57f06c2) (w 0x48c20841f587b6 0x22c04484788247 0x8562c08908841f 0x29320e1c2c30385)) (q (w 0x85e24e89a11606 0x155c27d898d0b5d 0x168c1d1427d8a92 0x199431742bf88a6) (w 0xcf65b0872885af 0xd161e284210d99 0x16ca1bbc88f1285 0x17ba224c1b91292)))) (q (q (q (w 0x125610084918aa6 0x283a20dc41b16ed 0x126e21280b307a6 0x3a42d583dd11c5) (w 0x155c19e85b289bb 0x26342da433d8a9a 0x1c068433d867a 0x97c0a54527801e)) (q (w 0x23420a5c585130e 0x110c385854f0aaa 0x152e15e858f0772 0xa42112c22d0449) (w 0x12e412680a90062 0x144c28c857b1502 0x29fc26a81af0bd2 0x1274283857d09b6))) (q (q (w 0x2972018c1f70b36 0x17544fe422d8f72 0x18ae21288e88b67 0x8161e584fd0409) (w 0x277a31cc1f9051d 0x1a1c44a88bb0e7e 0x197600281b48c8b 0x199608c80230239)) (q (w 0x1a3e22885e50c25 0x1a4606583f10711 0x13220a9c15301e1 0x183a349c49309c6) (w 0x8ea34ac337066a 0x414547423b9166 0x107c2ea8a38820b 0x5c62ea81708d5f)))))) (q (q (q (q (q (w 0x163413085310bf9 0x22ac0ce86928a63 0x14fc1288717044e 0x163429484e302e2) (w 0x296052815282e3 0xe620a9c5190499 0x145c2bd44e395f2 0x1b2e5888a8e8d27)) (q (w 0x15442658b510731 0x2012366c5930a9e 0x10411546dd814a 0xc8415b46e7807e) (w 0x1a15bc38d0716 0x4ea385c43b0866 0xdac2bd413b80c6 0x179c13586108e47))) (q (q (w 0x1e5e45684c68ec7 0x1c023dcc5d50bf5 0x11ea273c4e70926 0x7d21a0c34102ea) (w 0x3ac1d641f58afe 0x16740fa43ad86d2 0x13b4294854a83eb 0x1f9e2bc83a28e03)) (q (w 0xdca3f4c57f15e9 0x27c14946418c82 0x1fe61c3838b005e 0xad2162c0430589) (w 0x135453f83030a26 0x33c39a42b5893a 0x22060fd873490ff 0x1182451c08d0a81)))) (q (q (q (w 0x2cca204c15d0812 0x1bda456c56b0aba 0x233e4258011001e 0x2a72057c4f3015d) (w 0x42468c88901b2 0x17d246cc42f086a 0x69c05748e5917a 0x23a64d580fe815f)) (q (w 0xe3247dc1e91715 0x6406048ff854e 0x1b3e0f486ce9213 0x362494c6730371) (w 0x19ac0dc49499112 0x13bc54e81a711a2 0x23462cc859b10e6 0x6d24c9c4ef1325))) (q (q (w 0x1c46749ab8322 0x11c3fb48cf9096 0xb1e02182c68fef 0x1d92164c0430591) (w 0x211c52c47658086 0x26d63f58a5e9363 0x20724a5c4a31295 0x1674537481d8bc6)) (q (w 0x277e2be8a80938f 0xeb24e4c57f1391 0xfb445643ad8b56 0x27ce1da8ad2915b) (w 0x6624fec59b1561 0x16ac4df419983fa 0x256e2c4895a937f 0x16ba10bc509042d))))) (q (q (q (q (w 0xf944be4a0f8b16 0x2236373888c92fb 0x2b8a517c5ab1509 0xec431b4a399092) (w 0x1fe62ba87f88c6f 0x294a3b8c92f0ee1 0x163446f43ab8756 0x35e01c80d68b1b)) (q (w 0x79215ac57d0569 0x1482039c1e300e6 0xb020f1c51d0606 0x23431786ad0a52) (w 0xcbc01b847508e6 0x25940ea889f0292 0xdcc3a186f51272 0x110c1ca873f0c66))) (q (q (w 0xec436b83590b1e 0x17c439c88db161e 0x13620f2c41f0baa 0x26d226cc333066e) (w 0x14762f385e30bca 0x25f20ccc4a70331 0x15f452544a78b56 0x1ab62b087f88a43)) (q (w 0xad2387c4f90e1d 0x23442e342b58b36 0x205609488148ff3 0x227e2f485150499) (w 0xada46fc59112b1 0x1fda385c38b0e16 0x94412986130bce 0x197e32f81769273)))) (q (q (q (w 0x17d24acc8b30bdd 0x294434d497d8846 0x28fa522cad51487 0x7542fd45158a2a) (w 0x152450e4a3f8bfe 0x140437f88d7095a 0x198e33181a88a93 0x2002525c0b906e9)) (q (w 0x2ec3fe4a5387de 0x22cc4b682028177 0x1344994a579112 0x1f8430d87d89267) (w 0x29762a385ee94b3 0xb1252fcb0904f1 0x2542530c3e707f6 0x80a532c0b302d2))) (q (q (w 0x18cc344873f0922 0x140c41446d58daa 0x13bc4354a6f89f2 0x4144304a8189f2) (w 0x2592542c85b10ba 0xcfc4af49658baa 0x7a44f487da92bf 0x17d43a286890402)) (q (w 0xbc428582c8950f 0x10dc2444a9d85ee 0x272430584d69543 0xddc4c0460b8a16) (w 0x2a8e0f4898c9303 0x2a343994a0f941e 0x9e42dc869c9563 0x8c44d145b989f2)))))))) (q (q (q (q (q (q (q (w 0x284c2ff49a38b3e 0x237e34588db11be 0x2c92509c3f90911 0x3fa55dc73f0aae) (w 0x175446548c7918e 0x2b2633981ba9197 0x1fe2569c50b1499 0x169c1c84ae387d6)) (q (w 0x94c28e86188723 0x166c50b4aed84a2 0x212a50bc333066e 0x176c2ea89b51492) (w 0xc1c19a82fd066e 0xaf441b4af3860a 0x136425281b295eb 0x1fc19b859b09aa))) (q (q (w 0x235c2d844d98666 0x67406a839095f3 0x267c10882131086 0x8461998335066e) (w 0x20da1c8c1750c61 0xcdc57643ad875a 0x9d2318c33505fa 0xcdc2b386950bce)) (q (w 0x234403f807d066a 0x1fe10589e71096 0x198a34ac507142d 0x264400c86270a5a) (w 0x27dc5bc81ed03de 0x222433682010412 0x1db413c869d0d3e 0x22c54846638ffe)))) (q (q (q (w 0x2754331801b0ffa 0x175414e870f161a 0x210c34a883f09f2 0x1fc3ff876d064e) (w 0x14a42778b208037 0x9e200dc01b0cc7 0x26464c8899f94d6 0x9e434e888912f1)) (q (w 0x292412887eb142f 0x1f4c00d884b0ace 0x6e19a833700fe 0x1fe108893d106d) (w 0x16a108c1910365 0x24be177892f0556 0x265c24a8abb0401 0x232a55dc4f9127b))) (q (q (w 0x212c113852904a2 0x15342cf8a490462 0x6743fb87d303ce 0x2db44bc80d90402) (w 0xcd419b866d112a 0x20fc34a88430b5a 0x8b4532879d1576 0x232e17e8305060e)) (q (w 0x284c42584131451 0x5840b6883b0c36 0x232c34f873f0502 0xcc419a8a650f3a) (w 0xc14183822d0036 0x2bd4410422d85fa 0x67428680e9099a 0x8c4113894d0452))))) (q (q (q (q (w 0x167c34a884307f2 0xcd41f388869197 0x1c044104aed8666 0x2bd634a850d1086) (w 0x210c27085291195 0x2de441f8695129a 0x1fdc0fb8227033a 0x19cc13c8acb04a2)) (q (w 0x1ce43a288ab0d4a 0x60450984131452 0x16b419883350c3e 0x8c42cf822d0036) (w 0x2c32465c58f0bee 0x1fac5798a1383d6 0xcdc465884b1492 0x107c5c648cb866a))) (q (q (w 0x238620f88e09613 0x1c0c41d4b11867e 0xfcc1fc88211066 0x2502465c8cb07f6) (w 0x29243f589b9116a 0x1aba590c335066e 0x20cc1ac8a4b0c66 0x212c380882107de)) (q (w 0xebc465879d1642 0xfac46288328d5f 0x1e741d786af1076 0x24bc41046af9196) (w 0x20842858aa4925f 0xcfc42186730dfe 0x1b1c2c687450e7e 0xcdc27c8af30bda)))) (q (q (q (w 0x212c22183bd0b3e 0x1636465879d1642 0x210c3578701125d 0x163441f869515ea) (w 0x1d41988b211096 0x1d6465879d0666 0x58441983eb1541 0x17b458b80fb118a)) (q (w 0x20ec30d884b15e6 0xc9c198833500ea 0x8b400d87ff0eda 0xa0203ac8cb0f3a) (w 0xcd4244816111f2 0x186c42584130662 0x210a07dc01b1076 0x28ec41f869508da))) (q (q (w 0xfac41088330a06 0x186c42580fb07ea 0x1ffc3b683271076 0x1d4465879d0036) (w 0x5cc3008a3680eb 0x1d4579898e81f7 0x1d641b88cb0f3a 0x8b630d8b1b1075)) (q (w 0x20fc34a86631085 0x1e74116884b1476 0x1d459d8aed1066 0x1db41998327066a) (w 0x2c3203ac01b0ffe 0x186c425822d8baa 0x1d43e981e90036 0x289c45482788663)))))) (q (q (q (q (q (w 0x187c46886310b1b 0x1d43e9801b0db6 0xcfc5bf401b8662 0x138428588210d2b) (w 0xc9c00d884309b2 0x1d43e987ff0eda 0x6a200dc3311076 0x2ec104407585ae)) (q (w 0x3644458a1c8177 0x212c52487d30b16 0x140419a83371302 0x210a16bc01b108e) (w 0x168c2d08837148e 0x1a2c03f82510c32 0x162c0f48a1d0e4e 0xcd419b8a490fa6))) (q (q (w 0xbf428e801b108e 0x2bac50e407f8472 0xc9e1bb8a1c8473 0x26d2198c0450375) (w 0x14044c0433785ae 0x1f4c2c483ac89b3 0x8e419983350b16 0x17d211cc01b108e)) (q (w 0x8e419b43338856 0x8e6182830705fa 0x17bc3f58ae90e89 0x45216bcaf305ae) (w 0x210c07981a70662 0x18c43ce85a10b46 0x2b442589b500fe 0x226c4c2825302c2)))) (q (q (q (w 0x19cc11a82790502 0x287439986a50d12 0x8e416b87d30b16 0xbf400d88470a02) (w 0x6e182807d060e 0xdca03ec25304f1 0x100c356407f852e 0x25144648a2f007e)) (q (w 0x12942ba82c307b2 0xb5e0fb822a8473 0xe2217ec25904f5 0x26844364305854e) (w 0xc1e438885f105a 0xcc62a3854d1619 0x214a19aca6b0501 0x240219bc85d03e6))) (q (q (w 0x153410043ad8c3e 0x15360fb87f68857 0x29b22c4c9c1095d 0x86c01846318cde) (w 0x19be16189e31342 0x1ab644a873f1285 0x18d40de46af96fa 0x10ae356842a8d8f)) (q (w 0x136a356c4f90959 0x88426d46ff8082 0xf64400422191c6 0x1e7658589408edb) (w 0x88611c82c30441 0xe2a11cc9730401 0xe223e9c387005e 0xabc1c447eb8046))))) (q (q (q (q (w 0xbda410c0cf0fff 0x15602a82a50696 0x8021a5c96f074d 0x6c44248339142) (w 0x20600d8080906f 0x281a41dc01b117d 0x6c446483f8036 0x9be00d826e9087)) (q (w 0x4230ac01b0c29 0x6c00740118036 0x1e00d8006801f 0x149a31fc01b0c7d) (w 0x6c46c45278036 0x6e00d870a908f 0x10dc385c3610ed9 0x2de05b83a28edb))) (q (q (w 0x216a425c4530745 0x2172442c7db0b2e 0x2a72445c82b077e 0x62c0d9488d852a) (w 0xfc02082248367 0xfc02183a89143 0x212e1f0884a917f 0x15ea440c1f91101)) (q (w 0xe22465c5e703ee 0x74c03a48d98552 0x265c10048f98072 0x25860fb8960925f) (w 0x15ea21dc43b1041 0x4414648218942 0xab4187896f801e 0x13ec41449738566)))) (q (q (q (w 0xfa44ae49818a0a 0xa3c464495d886a 0xf5c4238007001e 0x7ec31c4847886a) (w 0x17944b984bc8c73 0x9ac0fb822e9383 0x291e2f1880c940f 0x292e29a84a309bd)) (q (w 0x211a43fc0c710fd 0x290439a4847885e 0x116430948819102 0x15602a89b09483) (w 0x268c2e784d30c7d 0x172a269c3e701d2 0x134e1f384d30aca 0x10941c580cb0f89))) (q (q (w 0x27d40db4aa18826 0x163c3eb49f584f2 0x2b622c7ca050b22 0x2c7c2f74591912a) (w 0x16602c8080940b 0x25ca552c053023d 0x3c1b5480d901a 0x1886231862095b3)) (q (w 0x6ea576c5e512e5 0x10d44d84af38112 0x2c7e2838b4e95eb 0x1c32169ca6f05a5) (w 0x2c86003800f0022 0x9e2592c17f0101 0x9c15b4b2984b6 0xce416f42b7871a))))))) (q (q (q (q (q (q (w 0xb9416342df891e 0x28ae2f18a2a85cb 0x260a520c5e51481 0x2ac42da49838566) (w 0x14144d344ff89fe 0x260e2c089829667 0x45a59ac41f0d01 0x2d46064805302fe)) (q (w 0x6e203ac03900e9 0x74c0dd4b558a02 0x3ac1a580aa96af 0x8ba055c1fb06d2) (w 0xd2e2d481b104ce 0x2d864bc89151595 0x190c54884471415 0x7b405f86270c52))) (q (q (w 0x236c10082090136 0x17c43a286890e72 0xd04223c5d5083e 0x1a9437a8af10683) (w 0x17542f887450e86 0x205c42283af083e 0x20b41ee88550f0e 0xf9c43a886707ca)) (q (w 0x286c2ac89d68c53 0x1ff25bbc0bd0baa 0x155c49740498092 0x3840924b139626) (w 0x42c53b412583ee 0x148c4c88251044e 0x16a425281af09be 0x13f4589410b83ee)))) (q (q (q (w 0x2a2c54687529627 0x2b3a5c6c7f704b2 0x9e404d81ed017e 0x19fc34d82010412) (w 0x18aa04dc6a513a2 0x1d1c545462b8baa 0x5b43154747959a 0x79442a462b8f8a)) (q (w 0x18bc3fe822c959f 0x9e4140826302ea 0x2e5e59e8b9395e2 0x42c39a85d5002a) (w 0x1e1c40b8845024a 0xfc41628b8d0196 0x110c315885f159e 0xebc433887510be))) (q (q (w 0x141c15a40158c52 0x2134369885b0217 0x42c4284125904a 0x1d6a15ac8231626) (w 0xad2315c0c30192 0xfec2ea812503ca 0x2b2a15ac3f314c2 0xb4c4314acb8d4a)) (q (w 0xb4e42788270216 0xfcc53083fb056a 0x1b4c085886e856b 0xad4434882f10ae) (w 0x541f98a6107f6 0x175439d40158c52 0x1ca44598b68856b 0x18aa314c3af0b62))))) (q (q (q (q (w 0x25e43f6462b8196 0x2e360e9864a959f 0x96417e84691415 0x2e7e1bb85b0973b) (w 0x1243604ba1875e 0x8040de84170846 0x20bc282868116c6 0x2e843c5881b1092)) (q (w 0x1ca434486731166 0x541d785b10e66 0xd144bc87ae8093 0x2ee05d8200868b) (w 0x1dda340c5051691 0x2d2601b803b0e7a 0x26725d0c44316dd 0x27604c80df013a))) (q (q (w 0x6da4cec2631689 0x74c31d8b4580a2 0x7bc32580bf0c46 0x80413c820903da) (w 0x2da442b462392f2 0x22cc02483f1173e 0x541d785b10e52 0x7b40f78a7c8093)) (q (w 0x18ee1008b630412 0x18ba53ecb9f10d1 0x25ac5b4c16302d6 0x29f25cfc7bf0176) (w 0x5600a83af0092 0x1a24024c5590401 0x28fa53ec5b10e66 0x27432882490baa)))) (q (q (q (w 0x28fe2d8872711b6 0x1eea5d1c3af0b61 0xd143f64ba5868a 0xd165d28acd04b2) (w 0x2640ba864f1521 0x110c48989f308ea 0x2b6c13187270dae 0x16223ac7310dea)) (q (w 0x194404c4059807a 0xc5e2ee8249062e 0x1ccc34489790fdd 0x5b414045dd8b62) (w 0x1c9c46d897a8fdb 0x25ee3f687bc9227 0xee01b803b0735 0x1ed21cdc8a50f79))) (q (q (w 0x1a241a248a5857a 0xd162d887330d4a 0x59c0ba81a50c95 0x25e413c82810372) (w 0x22432f4acd89e2 0x2bc413181bd15b7 0x27325d2c2790502 0x185c1d7873b0aa6)) (q (w 0x274a39dc01507ca 0x2736211841716c6 0x200c5148af1133a 0x1cec42b88310ee6) (w 0x22cc39986a507ba 0x1cee1d785b10e52 0x14bc353864d0139 0x2c3c2118417072e)))))) (q (q (q (q (q (w 0x28a42218a7d133a 0x213441888030baa 0x1c9c46d86d710a6 0x1ca445987330d4a) (w 0x27345144ba78b62 0x201c2218394939b 0x27325d4c2870512 0x1b5c5d487291166)) (q (w 0x1a944ce8af10e4e 0x27361d785b10e66 0x210441a854b103d 0xfc430b89cd065e) (w 0xebc10580f5174e 0x152e00a873b0c52 0x152c3bb84430075 0xebc2d887270dae))) (q (q (w 0x754266454b8e76 0x194412481a504f2 0xe644998445013a 0xfc441782bd072a) (w 0x218442b84f114fa 0x152c3c5884910e6 0x82c07a873b0c52 0x1c9c45586d7002a)) (q (w 0x1cc435c87330d4a 0x2e9204ec3af0b62 0x1dec41c80f50266 0x1a94434886509e2) (w 0xebc2d887330ce6 0x236c3448531173e 0x17542d887270e66 0x219441c880b0ef6)))) (q (q (q (w 0x541d7809d10d2 0x9260eb89aa813b 0x152e0fb8245044e 0x26e3a988db0135) (w 0x18a642f83f31099 0x1946444889913b9 0x1cee3e283f30f75 0x6e406a819d05ad)) (q (w 0x1a7c36b866d0e7a 0x14c41a049338d36 0x1ce43a188db0dea 0x240c514882d0683) (w 0x21c42ea81e5083e 0xebc42288170f0e 0x107c1a08a288e87 0x201c412885d0baa))) (q (q (w 0x7941a0c777106a 0x1d0c1fd83e7075e 0x240e4ec81b88e87 0x2c324e6c9590db1) (w 0x17544e683950ab2 0x217c2acc2bd0886 0x27361d7887107ba 0x20b24eccae90ea5)) (q (w 0x27364888855139a 0x18a442985591045 0xebc4e683e707e6 0x1cf22acc7431222) (w 0x89c06a819d1206 0x24cc13c82510452 0x2a0c114462983ee 0x18a23a1c1f705ae))))) (q (q (q (w 0x1fc24c4629875e 0x1cfc05f80b10c66 0x7ac4a086370ab6 0x119c31487f70bb6) (w 0xd6415e84f3083e 0xfcc430882f10ae 0x8c41f3859f07f6 0x21d43c5884910e6)) (q (w 0x27400a83af0ab2 0x119e2148b7680ff 0x18a42accb610fed 0x209c42782bd09e6) (w 0x167c1fd83f310b2 0x21a4432823107ce 0x27400a807f10ce 0x1fe234827a802b))) (q (q (w 0x2c9204ec0ad0955 0xa443ba446982f2 0x156e2978b0e8957 0x45c117865d00b9) (w 0x1ec03881790812 0x26fc41f83a50af2 0x5e607485ab058e 0x8ba204c5570401)) (q (w 0x17ec128843f142a 0x13342a7819d14e2 0x16ac45588db098e 0xad42ac45fb8a52) (w 0x6ac11782670c53 0x20fc02c8639051e 0x15c07485ab002a 0x4cf)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(3,128657491853445),(7,128657491853459),(8,128657491853475),(9,1008895386771816544),(10,9371954915070277001334),(13,4949487368146134812267670362366100),(24,5152348603291003990407287779287174),(29,12618104422856315822087),(35,16711630906),(36,2523219),(40,9740205143287027277828),(42,5030617007769741114060230769025144),(44,905319193217540233),(45,83572548509828),(46,109960827576452),(48,1582216129874555527191914881269764),(54,4949492321115697447297210518143141),(57,177),(58,252563344060155608334577418256),(62,21475319863),(63,1441205213448609854),(64,95668115996806),(76,10256632915856673923093),(77,115759333137991364038377478),(78,6789090952340601839637),(82,117658147291287),(85,628947897159993720094172807315),(87,463918595274367001),(91,4990007617582793537179848369430674),(93,1788098381286187014),(96,1703885825068828578298268649308164),(105,64079008980299747138084996),(107,193138595433860469253046665220),(108,2523191),(111,10256632915856673923090),(119,819742003801809042),(120,963857191877664914),(121,963870386419851410),(124,14499618276828764553282),(125,436900846807621657),(128,14462814860124271362078),(130,8523669605),(133,76775977064535082183229638),(134,10805747849),(136,9261256434031359631513),(145,75566055071195379098968221),(146,5152348603290450651140969571557462),(152,1004422576154566802),(157,56825417187140972093513861),(161,11807330404531276496927),(162,12986944727638819987479),(165,4686022500403527745591),(169,75566682328031935172329626),(184,74355727132375416226766949),(188,42207654375042346376003707398371090580),(204,1058448727910678691),(207,9445854497301537136824),(209,9408961008055076266200),(212,10847144912193109418018),(217,100067236438181),(218,126455515504802),(225,69823436044575708728975513),(241,1941732),(242,69825498636373),(248,1396172513494917175),(249,1121517267924459668),(250,1121523864994226360),(258,55531042054169),(259,483348),(263,12986944728738331500553),(264,100067236470951),(266,8707908163813708046537),(267,8523427204579471048866),(272,345767763258634889095033637510653490438327),(274,855785096552431766),(278,1040434),(284,8523579442),(285,229253879128093),(289,855787295844155546),(292,15436439719),(307,23203836468766555373748716077095934438516892377173),(311,1148522920890466438),(318,8121000035),(321,89070240825411),(326,887298196832829572),(327,109412279795844),(328,950348591616016516),(329,1022406185653944452),(332,1144037465621504158),(334,6980149316),(335,11953940565911115702276),(346,572023681049174101),(347,604183655912936430039030988937),(348,1026937276964839556),(351,9408852906269715611846),(352,179227241021511),(354,14362935495),(355,15436677319),(356,15436792007),(361,628948804112648875246880342112),(363,9076640358562769715350),(367,446493005260223301098689505201803166777352),(370,128108541386951),(381,14942340130748496445506),(382,175930383753248),(383,923326993851793540),(386,8449599696438547783828),(387,74959525675627517491986504),(388,986377388634980484),(389,1058434982672908420),(391,128657491853447),(395,2084288979496349837478387686703284213875371741839609692166),(403,8523817078),(408,119),(409,25501999133),(410,409632),(411,75264118764157861246976084),(414,66527433629784),(416,4665484107627675325469793832321109),(418,524942797463569491492281786456),(419,12396644407632368042000),(421,8523238035801391882390),(424,123159329734856),(425,114912656949392),(426,123159329734800),(431,1040446),(437,981902380739747986),(443,3088511),(444,1391662868097171476),(445,1603349094289154116),(452,990910679573102740),(456,123616244075252194683895814),(461,64683287278526394253639766),(466,999917878962077846),(469,5192928275965058066074050271379590),(470,9372067512760630247640),(480,64683508779089959310008409),(510,2393564522011669832017055712936006),(514,9076793500193768792262),(515,9445881518899032973502),(516,2523235),(525,25502113821),(533,1040503),(541,972894631258988677),(547,2576158202832620917050523122794502),(548,545000433077911590),(549,837765198806908986),(550,12913288357932669026334),(551,9076811514592278274246),(554,1564799),(559,1008928926708973726),(560,1144037465621479582),(563,69824894640157),(564,783714856385847430),(566,8523677799),(570,34438048591643454226044770732627480235096685084678),(571,5213210691915422711016962789925017),(584,3113011),(586,3113268),(587,1040404),(588,255045572327589054522597621764),(589,66526963277849),(595,8523364151435908800665),(597,604181237950387018668943917188),(617,42540448213725132482639871704999321753),(620,1040505),(622,968391031162069145),(625,59489889687644719326815724927050891286),(627,108203214751036999385817126),(635,1004420376862843026),(639,66526359658558),(650,8744815141316982169778),(654,140204578537530),(656,75264155698213596261810308),(659,8634058123375493185685),(664,1720444884832018479),(665,13503584176538450182190),(669,131407344877742),(670,139654017663150),(676,28253823077),(677,619044377066954498346044555447),(678,100617327411258),(684,12483289208),(685,115457101795689793734844503),(691,1153061708313116862),(692,1396180759832092710),(708,1337626270712479812),(710,6912720951),(711,139652339515511),(712,2531390),(729,208915732897821),(731,6778691657),(732,827454),(743,1153058409375531192),(744,75263491412734719762284680),(750,7896044199606752051286),(751,628948803854353926367921750168),(761,345767762934076717123186942083479788470422),(765,68625776815240201483026743728324534342),(768,2891808),(769,1878047778757181465),(773,5050929129445972568517575618060454),(774,99135717634043377827258376),(778,1148522920622030982),(779,126457259958377),(784,17249009761),(785,29233467464293891579560203040193890251533141016582),(786,6003850763226274190184815050063878),(787,14499438098204019703812),(788,837739357598916693),(789,729669461565677652),(790,14794766178158820032578),(791,14610172612439680614406),(792,20737237017),(793,3449173),(794,3481897),(796,109413689352324),(797,940927520465796117491886866438),(798,3252489),(799,5152341173534668555019712390946966),(800,2109598406346506581414622848909320),(801,14462598659850004201478),(802,1391662868298637332),(803,7969714099905612644361),(804,15237560108916392214578),(805,2555776747748960717202868393869318),(807,3252503),(808,1878051628054650900),(809,2810137),(811,3449113),(813,3514649),(815,1947304454500553425822304321011718),(817,1040487),(818,7969822190145161576581),(822,3449129),(823,42208039758159905353611885828998881414),(825,3547433),(827,3416365),(829,3481901),(830,3547437),(832,66526963638301),(833,202317119627337),(836,3547445),(837,3383607),(839,9445881518899301408958),(840,8117526769666905841817),(841,75566940623008305008754866),(842,31435650329651565734322182),(843,3383611),(850,3547457),(851,14499618272979467206722),(852,3252549),(854,23891583074),(855,8449599696438547783807),(858,3449161),(859,3481969),(860,3514697),(862,14352044320389790793794),(863,89070240825351),(864,14610298737421724516418),(865,2150173130585465956269840052797468),(866,3514711),(867,28522119176),(869,8188125285),(870,304564685535939171768556896278),(871,468429893160960055),(873,55531847458889),(874,2793492),(875,3383639),(877,8523669559),(878,77076917049169904617586839),(879,89070240825423),(882,8188035092),(883,1107986675685277831),(885,900808995714924616),(890,3514721),(891,1144003375592931454),(893,3416191),(894,3088741),(895,9076843046387410583687),(896,572013784035156041),(897,6510256201),(899,35667370430758769427873862),(901,1031445275377049801),(902,1026909785281298532),(903,827400),(905,8523395679932774949014),(909,202317119430673),(910,729668911339962396),(911,1035916984536039526),(913,5071211541165059919798140304507026),(914,963859390498111574),(917,3088753),(918,819744202422255670),(922,1116981777828708472),(923,729666712316706840),(925,8006589573652508475420),(926,103367511405016791560798230),(929,74357424250847898308460694),(931,4685909891718998089757),(932,9408965512754617630815),(935,609131789255712101706524459157),(941,954852191243370580),(945,9445881518900173562039),(946,16712130759),(948,436896998315450393),(950,8449622213886928822429),(952,574471886044213639015920894084),(971,107900983327660189825122374),(974,6174498866),(985,990909029164671124),(988,1720444884563640414),(998,1130522268021588116),(1001,9003002018649834406021),(1010,1040485),(1011,9076798002144061472947),(1012,9187586561773334503608),(1013,8117540287062857556101),(1014,21475631133),(1019,12483231802),(1020,9445854496202495295614),(1022,1787965339372404740),(1023,8117540287063461625989),(1024,8449599696438547857609),(1026,1148520721598988442),(1028,75566940623006105582846130),(1030,619044377030187124733630783666),(1032,9371954913417184092249),(1034,8191345281055680061597),(1036,67705823328126532246773849),(1038,1148547663124029610),(1040,75566940623002805772632227),(1049,57181383442482),(1051,1013405584475791494),(1053,1013405584475758726),(1055,628947897159993720095179522198),(1057,74355727132375418508853392),(1059,74357571995958167096451285),(1061,77078208586990535065616582),(1083,126459139006569),(1084,8265105215405815439414),(1085,554626153516774707917492453380),(1086,1008923978503233625),(1087,9150544416351546679416),(1088,5030646713191716068031444080951416),(1089,1788098381286154246),(1090,1026938374999433316),(1091,8191327264457341984921),(1092,3416373),(1093,8486466154184659640345),(1094,75263602228335191608328261),(1095,3121529),(1096,67078330433640),(1097,3113019),(1098,3449141),(1099,2150158270771006118228631549427716),(1100,3416405),(1101,20669980692),(1102,3481957),(1103,8744815141316914987162),(1104,104465954168967),(1105,202317521756177),(1106,7379400247656378327068),(1107,25300549664),(1108,2629943),(1109,3383655),(1110,1112512817314111641),(1111,1153058408100192409),(1112,9445854497300731584665),(1113,3416445),(1114,3121473),(1115,25568985120),(1116,20670013460),(1117,3514709),(1118,3121461),(1119,1108004270019068039),(1120,208915397255197),(1121,9003002018649833939091),(1122,50583441154073),(1123,11400484171913575448596),(1124,9076798002144061595846),(1125,77078097897519442973647031),(1126,75567051312472798621507762),(1127,1144042962843959422),(1128,16712130686),(1129,619044377583625480140184133810),(1130,21475074073),(1131,3449209),(1132,8117540287063193190533),(1133,3383679),(1134,3137905),(1135,68626385290013864731876430774167650359),(1136,57181114900560),(1137,9076770979996407218326),(1138,2531420),(1139,794649),(1140,11843206029682604687380),(1141,9187586561773334364313),(1142,3121184),(1143,1153058409308528824),(1144,73752777004220180549836948),(1145,73753035317186206864400548),(1146,3547168),(1147,2150158270771006118235229424582662),(1148,252563344392233030458368311312),(1149,753719),(1150,1004422574141300882),(1151,73752924578172770226610324),(1152,1153058409308528856),(1154,9482581286284998475860),(1155,837758600931737658),(1156,1703885825068828578298268649332742),(1157,567045152502920110435027959940),(1158,954858789118541908),(1159,25233924199),(1160,977391630326628436),(1161,13909417045361037074494),(1162,2629941),(1163,75264709168099148881797304),(1164,228706539716712),(1165,2531629),(1166,9408839395470833500310),(1167,12544177830023884120084),(1168,5704851481),(1169,574473094970082794893887996036),(1170,9003002020299303198868),(1171,3416421),(1172,29058990118),(1173,3022860),(1174,999436),(1175,6980149298),(1176,8523522073),(1178,27918139472),(1179,1130524467246309524),(1180,77380661402821421229924407),(1181,8560320698775009566884),(1182,852069),(1183,117659959255191),(1184,25502122043),(1185,3113087),(1186,8523368657784919367830),(1187,1026943868463816800),(1188,3416119),(1189,1148547113166889158),(1190,9187586561774408368312),(1191,2629652),(1192,262164),(1193,9003074085041173471428),(1194,545000433077600276),(1195,2531360),(1196,3416186),(1197,206716306989143),(1198,9445746392767196111008),(1199,67076988084297),(1200,9408947465916891193494),(1201,206723823378550),(1202,1720444883154165822),(1203,8301940138067320078360),(1204,9445881521098324631742),(1205,66528373047328),(1206,25502122035),(1207,8634058123378244501636),(1208,70126220906306276448059542),(1209,1053968221517553861),(1210,631423777755086811763161129138),(1211,48380457984008),(1212,2523195),(1213,1441269538972508246),(1214,25502163021),(1215,206718655995932),(1216,125357748330601),(1217,8449581680390569140357),(1218,21475876919),(1219,206716709838936),(1220,1040457422299799716),(1221,20670226457),(1222,3088434),(1223,8188076057),(1224,8523726910),(1225,20737482807),(1226,162734633951287),(1227,20737491045),(1228,1396215947962236935),(1229,483383),(1230,175930384064543),(1231,507954),(1232,1040457422434017446),(1233,9187446923244502040729),(1234,12101501009900731940872),(1235,1693419987324903497),(1236,9445854489055468380313),(1237,126455515537575),(1238,12544182333624451366937),(1239,77380440041904638390624409),(1240,1117021365079736440),(1241,9445854497301805596873),(1242,1053962173263855674),(1243,28522635368),(1244,21475631129),(1245,3023177),(1246,75264709168100797142466713),(1247,7969961829224420925593),(1248,5172635968584006336684446965211300),(1249,436897547265712148),(1250,12986944727638820331552),(1251,1153058409174196425),(1252,1153058409308397769),(1253,57181114957897),(1255,4899209241),(1256,21475631121),(1257,53171270007002193323556708664052269062),(1258,8188133456),(1259,4501419933535065227284),(1260,3137595),(1261,9372067513310050451640),(1263,1121526065091354788),(1264,9445854487955688202424),(1265,1121523316177961144),(1266,15704875175),(1267,1040439),(1268,57181383393331),(1269,8301994210404001357972),(1270,1396180759362191382),(1271,3246852154548113539080),(1272,6913040439),(1273,12618117933655130808342),(1274,96724987149648095624740872),(1275,19865051144),(1276,76775977132097323736432824),(1277,9002984003701568995476),(1278,9187577554025129255096),(1279,208913719320605),(1280,3394597273064513617940),(1281,9187491980683735875734),(1282,8188182632),(1283,9408947465916823945366),(1284,207265324662864),(1285,1720444884563509310),(1286,3121449),(1287,8121024567),(1288,16040419490),(1289,999483),(1291,507963),(1292,69827109290072),(1293,67075913957405),(1294,25233924214),(1295,73753035317191151377784965),(1296,1148554809546907849),(1297,3246906197743642001416),(1298,1008923972396064853),(1299,170431215026231),(1300,25502408796),(1301,9445881518899972595902),(1302,1008916275814670421),(1303,628941247846624910751009652919),(1304,77078245480485829981429950),(1305,855784546460819582),(1306,954852741670412434),(1307,12986944728738331959328),(1308,628911625031406149845175746576),(1309,3726625151743038791686),(1310,68010268698602296885641361),(1311,1416262036380304005935109726067067908488560646),(1312,9445881518898898723006),(1313,1445725307293909054),(1314,4686004472810878517273),(1315,77078097856988695796269234),(1316,1148548761762881719),(1317,9408947492308324499622),(1318,8781695141208057897161),(1319,108203214782563847118823462),(1320,1860056473011994686),(1321,9187509993982599512265),(1322,3023145),(1323,27985149972),(1324,9482747950257939415094),(1325,1477234008990990361),(1326,3113079),(1327,507959),(1328,136903761911961),(1329,9445854496202428186825),(1330,237593),(1331,169330495340569),(1332,17249058913),(1333,2629682),(1334,19864821785),(1335,15302459497),(1336,1720444884832018494),(1337,76775977064532333672603832),(1338,202317522280521),(1339,1040435979809480854),(1340,69827176489022),(1341,123314344747336099095494722),(1342,66528373047379),(1343,76775866397583089350754502),(1344,15436906601),(1346,1144040764491874390),(1347,125356540231772),(1348,963857191877664917),(1349,1720444883154165819),(1350,3547198),(1351,23891599461),(1352,14610393306415822405638),(1353,2941237),(1354,6510313497),(1355,3959685140),(1356,20737490952),(1357,1261056275853246471),(1358,75263602228335191608819848),(1359,732934859205438427039478767624),(1360,5030641761734639048718487235862621),(1361,3088439),(1362,65288783381669163501232261),(1363,3547191),(1364,1720444884832018526),(1365,20737540200),(1366,14647174191377277050914),(1367,1121522215726686392),(1368,3088446),(1369,9445854497301805670601),(1370,1860053724232704050),(1371,1720444884832141391),(1372,169330495414297),(1373,101),(1374,21475319855),(1375,175925820121113),(1376,31060032041904160473561125012703293039438213578768),(1377,1585320401054588960),(1378,619044377583409274917980520580),(1379,24696913999),(1380,238051247046664),(1381,29059178555),(1382,53175367546453148515481831654774194182),(1383,169339019280468),(1384,262470492037476332792721752068),(1385,9187550532427432255689),(1386,175928370511897),(1387,119686534041107513800335366),(1388,8634058128876809904332),(1389,1947304454500553425822304320954374),(1390,208915397255245),(1391,21475041297),(1392,554629177676250378731163729936),(1393,77380440032890842066362494),(1394,9408947492308324696254),(1395,3547186),(1397,3088443),(1398,9408970009756571443397),(1399,1071984270166646947),(1400,21475876911),(1401,1333122666856718353),(1402,74962034905764931726647416),(1403,3088404),(1404,231455318786136),(1405,8523368657784315240595),(1406,31133308239327159508254775),(1407,29058990088),(1408,9445854496202495369431),(1409,131403854700706),(1410,75264192600716639382978722),(1411,50583239614489),(1412,67076719550526),(1413,3121202),(1414,999474),(1416,57181114900553),(1417,8188108873),(1418,3416156),(1419,753696),(1420,6509764628),(1421,6510256153),(1422,1333122671218974728),(1423,9187586561224652406950),(1424,1053967671761666148),(1425,29058736153),(1427,77380661420849021597499567),(1428,21475287087),(1429,70126147119328882098208916),(1430,77078097811945552831226054),(1431,887309743919513732),(1432,963870387829194903),(1433,206716306989129),(1434,66526963761237),(1435,2147688453),(1436,9445881521099733590183),(1437,1121518367436087494),(1438,2629754),(1439,3023169),(1440,6490633545776634927191981038166022),(1441,4381525416581650894388878852030596),(1442,89470250856633543073857540),(1443,175928370454559),(1444,12618536781614682906631),(1445,9003002018649834152084),(1446,6979584008),(1447,9076843046387611910310),(1448,7969700589106730508421),(1449,2393557092557860895820887300947988),(1450,19865215014),(1451,1333122668534554632),(1452,103065279977135281921474630),(1453,9445854497301805473945),(1454,2555776747748960717201219126427654),(1455,73752444949314405024342149),(1457,3113067),(1458,6509797396),(1459,59489889687646532752506192862141669446),(1460,14610172612439882047494),(1461,9003002018649968648388),(1462,19865067558),(1463,103367511432038939215175750),(1464,6980165687),(1465,202317052379183),(1466,2576128490155799620174094440464390),(1468,19865051174),(1469,2523285),(1470,11364225794680527954121),(1471,31435650338661513768132614),(1472,29058834457),(1473,3539071),(1474,25569173529),(1475,25502163035),(1476,3539066),(1477,753714),(1478,2555776747748960717199020103172102),(1479,77380440041904637786636440),(1480,2621631),(1481,96718751479057105440260100),(1482,9408960997608574730390),(1483,38387896215210510665170948),(1484,3837319128084159954952),(1485,17614157418716658457524364714881187846),(1486,115464222261426290669887547),(1488,846789374619841371450957799494),(1489,206722749636726),(1490,6491103972059023608706115637018630),(1491,313095338716335942204397343984206897135640),(1492,103371053355536372497842243)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2486754,get4 s2486754 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2486754 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18de44488b30929 0x58432ec2810d3a 0x1dd600a80e9022e 0x1dd42d580ab04cd) (w 0x2ae00a84c102f2 0x99e2bc8639137d 0x9342e9809b1551 0x205c3c389ab087e)) (q (w 0xad4117815f108a 0x16ac07482690242 0x99c055807b0226 0x13040bc877500ae) (w 0xd1204dc629002a 0x119c3e240ab86da 0x217a04dc09b056a 0x189a04dc09b056a))) (q (q (w 0x6f2089c64d0342 0x156c47b41a189e2 0x10540d0820f062e 0x98c1308475083a) (w 0x236c1ac891309e2 0x1ca444c87330ce6 0xe4c5d487310dea 0xcac22189f30076)) (q (w 0x16c439386d71742 0x26e0f2809a8343 0x9ea107c7011059 0x236c35285ff08d6) (w 0x111a18bc7270e66 0x1d14352828102ea 0xd162ea841f0be2 0x17c439c88db0a62)))) (q (q (q (w 0x205c42285d5083e 0x26e04d83c50f0e 0x9ea20ac8890411 0x2bc41a2441d929e) (w 0x82444a869f088f 0x1e1c40b8845015a 0x11d65b287c488cf 0x26e15a84670135)) (q (w 0xa040de81610c8d 0x119e39986a50ce6 0x156e00a84f1121e 0x24222ffca510e4d) (w 0x8240f681ef006a 0x2ea4313c201037a 0x1c9c36b84f101ea 0x243c39986730d12))) (q (q (w 0x201c31346298266 0x4cc31486478776 0x19cc34484f101ea 0xe5a314c90f0e66) (w 0x1ef422183bb14fa 0x35407486290fda 0x1c9c36b809b0ab6 0x156e48787330d4a)) (q (w 0x156a314caf7121d 0x243c399868916f6 0x19362c088fe8ab7 0x1ee44ce852f13a5) (w 0x105c46d86a50a62 0x286439387330846 0x175422183bb12b6 0x1ccc3448ace8a5f))))) (q (q (q (q (w 0x11840a881168a63 0xe2c1c6840305c6 0x238c1b082c7074e 0xaec2fd42e38b56) (w 0x1c9c27885ab11c6 0x14bc3f745fb921e 0x2adc5ce87610fc6 0x1c9c46d85d51452)) (q (w 0x1ca445987330d4a 0x1cc407485fa8e63 0x17ee00a890f0a62 0x21b2314c0ad0c51) (w 0x13041718581020a 0x1d862ea8aa88e63 0x215443682a7041d 0x124c27484ae841f))) (q (q (w 0xe2414a820f0eeb 0x249c4598a290826 0x215422187610e96 0x7600e81ca841f) (w 0x217a3b0c8db1551 0x215400a8731041e 0xe72107c09b0ab6 0x2a844168357057a)) (q (w 0x21b2398c581054e 0xe2414a87310eea 0x22cc3628a290826 0x110c3a58751124e) (w 0x110c2ea8aa90e63 0x354074885f0eeb 0x156c42a8015041e 0x23b42d9420f8136)))) (q (q (q (w 0x83c06587c502da 0x26e04d855b10aa 0x210a107c0e905c5 0x3a408d81190122) (w 0x15c31c40918b56 0x18fc048811b05c7 0x5e62d580e902f2 0x2ac0bc81a10bb9)) (q (w 0x5410580f5078a 0x14c448740ab8982 0xad45d340ab8156 0x217a0d0c4c110fa) (w 0x6860d0885503ca 0x82c07a81f70122 0x1f142f08a1a8a63 0x5e442a87f703ce))) (q (q (w 0x3d40d080ab0122 0x26c29884c10416 0x1645a140ab802a 0x9a400680050102) (w 0x8a43a182c70356 0x3a431f86e705ae 0x6840fb84c10b56 0x26c00a820b01ea)) (q (w 0x1ce446d8a7082f3 0x178412c841f1452 0x5e431488550fee 0x3d431340ab8156) (w 0x1a24278836d02f3 0x2ea409987330ce6 0x24448787270dae 0x4cc323801503ee)))))) (q (q (q (q (q (w 0x7dc048836d01ea 0x19cc34484f1002a 0x14ba0d0c90f0e66 0x1ccc35287ed0f6e) (w 0xe6c221803b121e 0x1c9c36b84f11752 0xeec4bd403b921e 0x1ccc35281a10076)) (q (w 0x540fb8091121e 0xe6e2d987bc8343 0x68604d81a10155 0x14be08c80d50ee9) (w 0x58414087610d35 0x24442f84430a5e 0x540d085d503ee 0x258a0d0c0ab0136))) (q (q (w 0x2541c282f70bfe 0x1642f5811d0af6 0x9a421f84610102 0xe9c0ca81ab04a2) (w 0x1b9c1148743058e 0x3a4471836105ae 0x243a0d5c1f70b56 0xea134c39b111e)) (q (w 0x540d582690776 0x684065809b0982 0x1a74140403b8156 0x11d2134ca570357) (w 0x68405680cb0076 0x1594048403b8156 0xdb42fd41a1841e 0x8a2107c03b0156)))) (q (q (q (w 0x3a41b082670be6 0x35439843858b56 0x1a9417e81610232 0x68442f8a8b0ea6) (w 0x4663fb80150982 0x1f141c2874710bd 0x96408c80cb019a 0x2ac01d820f0fee)) (q (w 0xb1a01dc09b002a 0x18fc048811b05c6 0xa02048c5ab01d2 0x26e05d8af116d2) (w 0x1a943448673174a 0x20e407a890f0e66 0x2ae278877b1016 0x219a08ccacb0e65))) (q (q (w 0x25aa01dc03b0156 0x253c13c40ab82ea 0x1d14352844682eb 0x83e2ea8b968343) (w 0x1a2433e801d0411 0x2114107801d9706 0x26a107c787102e 0x1d14171c6a50d12)) (q (w 0x83a1c2c5b305fb 0x103c1b5420f864e 0x1a24459863a864f 0x1ccc3948419084e) (w 0x202c41c89871432 0x295c48c439b8ef6 0x1efc179842909c2 0x45c05680c9005e))))) (q (q (q (q (w 0x54453b829100ae 0x3a441f83a502ba 0x289457d82c3094e 0x16a43be839b145a) (w 0x251c5be8826805f 0x28a42098ba50a0a 0x1a2433988b30136 0x3d439987290d4a)) (q (w 0x28743bd880b1072 0x219400a802f109e 0xbe10788670076 0x167c11880e90c7d) (w 0x6d40068a348077 0x8a442181dd02fe 0x4742e585651346 0x3a42cf82e70c3e))) (q (q (w 0xec16382310122 0x3400280d28137 0x1640da8081023a 0x8a41d381dd02ba) (w 0x17342b285631346 0xec02182c70136 0x167c11880e90122 0x143c2be85ca8077)) (q (w 0xbc2cf82310c3e 0x794542409b802a 0x214c0b8885081a7 0x187c2e5856501a6) (w 0x167c118809b0a1a 0x276c00a802f0076 0x26e00a802f0462 0x26c2cf861f09a5)))) (q (q (q (w 0x492069c02f0462 0x26c53982c503ca 0x34c00a802f0462 0x21444af882281a7) (w 0x34c53985d513c6 0x5401782310136 0x34e19c888c8137 0x26c0b8c61f115d)) (q (w 0x153c419409b805e 0x1d1451441dd8aa6 0x15f43658862841f 0x8c400a886513f2) (w 0x26c2ea802f0b3e 0x1754589882685cf 0xe6e11889e310c6 0x103e14080870cbd))) (q (q (w 0x1d1413182610d4a 0x17544a1892d06be 0xb9c539839a888f 0x26c0178231002a) (w 0x228416b8276805f 0xfc020807700f2 0x9de06687348137 0x47216bc03d0235)) (q (w 0x44c2654187830e 0x6e206fc49901be 0x9e40558167171a 0x20bc28289790502) (w 0x1a94424878b0416 0x16c439986730d12 0x59c3114113878a 0x44c16582810156))))))) (q (q (q (q (q (q (w 0x206c3c5820b01ea 0x19cc34486a51092 0x21d41e285b10e66 0x20ba089c02f10d2) (w 0xaec166833905e2 0x3540b0839908f6 0xb3614a811b023e 0x3240bf82671085)) (q (w 0x8c40748091023a 0x1bb44e240918b3e 0x5fe15e873d0dae 0x143444e84b110dd) (w 0xce41b982f50da2 0x5841ac847b059a 0x13142a14267823e 0xce4286886f16f2))) (q (q (w 0xdcc14a8a9d05e6 0x1bcc33988990d6e 0xe6413386f90dde 0x46c06a886106b2) (w 0xdcc069847a84cf 0x1b6436b88990dda 0x13a44a6886e81a7 0x34c13342cd89c2)) (q (w 0x3540b0817f105e 0xd64166811b023e 0xdd2069c8610762 0xd6406980ad0daa) (w 0xb2420f88610762 0x167c43988690122 0x19440d540918462 0x34e21080bd02da)))) (q (q (q (w 0x34c1d8803b10c1 0x21a400a80910f8e 0x24601788570226 0x21bc43486d3105d) (w 0x215c089823113c6 0x34e539802f002a 0x215c08982310122 0x37a048c015005e)) (q (w 0x22641cc83750162 0x111422086d71156 0x1ac435982970536 0xcfc4d2864107fa) (w 0x3d441782bd083e 0x212440d878b0416 0x8c42cf8873059a 0x2a3a06fc3590762))) (q (q (w 0x21bc4fb866b124e 0x21a406f89db0a1a 0x44c1188873008a 0xec430802f002a) (w 0xbc00a88570226 0x8c4069403b8122 0xbc42b81130076 0x1a94566403b802a)) (q (w 0x243c39986890ce6 0x21d4434878b1092 0xbc439802f0416 0xdb440d81788123) (w 0x7bc06040d38266 0x141406940c183da 0x1ccc3398689105e 0xec43a88110b62))))) (q (q (q (q (w 0x104c2fa40d3805e 0x9f425640df96fa 0x34c06f886f09f6 0x1ca434489271166) (w 0x34e40885b10e66 0x37e0e18681105d 0x5b406f881112d5 0x119c4d340df90d2)) (q (w 0x3a40e1882f0a0a 0x1f1c06980cb10d2 0x5443a809101be 0xea00ac02f0076) (w 0x190a00ac01502e2 0xad43ea402f81f2 0x7943eb403b8fbe 0x140c585208123))) (q (q (w 0x1624e8b0509b6 0x34e546875312c9 0x23432f40df84be 0x13540c58b0281f3) (w 0x1754584411389b6 0x46c52f87d48237 0x97c01d4171802a 0x1f5201dc171002a)) (q (w 0xd02048c3e70122 0x12092c84d024a 0x492002c59b0a0e 0xf9c1d7809101be) (w 0xec00a8a6107f6 0x219c55885b08077 0x543ec825f075e 0xb4c43240918076)))) (q (q (q (w 0x2441fd8a610db6 0xee00a803b0fb2 0x1a941cb899d147d 0x29f405580918dae) (w 0x2e8c22187270e66 0x1f7c3ae87d10fae 0x2e8a092c3af01ea 0xf741f9885f1562)) (q (w 0xf7409280df04be 0x37e01d801507e6 0x219c413825f09fd 0xfcc1f880df0fb2) (w 0xee1d780150076 0x226a06fc1670721 0x69c2734125817a 0x5e62b687e682e3))) (q (q (w 0x293a0bfca8d041d 0xd7450041ab834e 0x1d740d085f083cb 0x107c2ea87d10f96) (w 0x68600a87d5002a 0x2612107c2c50009 0x682133c25f1486 0x55409741a193ce)) (q (w 0x28641e787ce82ab 0xe2c1c68413054e 0x13ec448427d8b02 0x1eb4065827d0fb6) (w 0x1f2c3e885d5070a 0x5fa13ec7df0eba 0x279c13e417f8826 0x1fc0a5429786c2)))))) (q (q (q (q (q (w 0x1ccc18b86a51432 0xa5a03fc5d504be 0x52e00a81a10076 0x256c39380910e65) (w 0x21e405583570886 0x1d743e8827d0fae 0x28a2048c0f50fbe 0x1fc3a285b108ca)) (q (w 0x1fe12f8267151a 0x1fc42f844304cd 0xec00a814b0122 0x143410a403b8342) (w 0x24612f88de80ff 0x2ae12281550495 0x32c01d817f03e5 0x304104414b8342))) (q (q (w 0x1f2c3ae8201003a 0x17542f887450d12 0x7cc209814b04be 0xec1b6801501ea) (w 0xee0d080cb0266 0x5452f80d30fad 0x745c9403b8076 0x2cf43e887cb0eba)) (q (w 0x5401d825f0baa 0x1f441c287ac803b 0x297c01dc75d0f96 0xec12f8015003a) (w 0x27e200ec015003a 0x1ce42f8403b8b36 0xea40ad82988183 0xe3415382c71676)))) (q (q (q (w 0x34e2ce857f03e6 0x7400a89e70fb1 0x52e05881e4803b 0x261c20983af0715) (w 0x1d3445988d71452 0x69c5b641558e96 0x686066890a82ff 0x2e2a0f2caa30b61)) (q (w 0x29ac5a04215883e 0x2d8c2fa8423082e 0x7a4424881b0f16 0x7400a87e110d2) (w 0x743f081e91616 0x26b43ca4015802a 0x7614482851006 0x52a13ec7fd0401))) (q (q (w 0x37c53d414b83de 0x1a74444898a81bf 0x46e08d87a28513 0x5408d828904f1) (w 0x1d541a287a28237 0xa5e00a879b0f2a 0x28a456e8b631735 0x254444a816f0e7e)) (q (w 0xa662ea80b91316 0x80c15ac41915a1 0xa62166c88914ae 0xa5c3bd880b1072) (w 0x98c13082971636 0x17544c7411b8236 0x543cf884f052f 0x74c26442d38236))))) (q (q (q (q (w 0xbd600b806085cf 0xe9a13fc8e904fd 0x27e218bc36901d6 0x2b0a1a0c59d07c6) (w 0x23bc3d343458dea 0x46e2fb811a86bb 0x131a1b9c4190be1 0x278a1c2c2870516)) (q (w 0xae4178439187f2 0xb8c3a288c08733 0x2a04236439b8baa 0x265c1b882088843) (w 0xa7411689e906e3 0x8b6540842110d6 0x82411389b70d09 0x1c7c0fc817504a2))) (q (q (w 0x167c05680c90186 0x250c57f87448187 0x30c08f80450883 0x25343e184e10302) (w 0x210440983f90736 0x46c33187a70f06 0x197a061c22d0b3e 0x2bc413c828104c6)) (q (w 0x1116286894c845b 0x2d8c166446587ea 0x248441542cd9166 0x204c51d886b08ca) (w 0x46c33187831082 0xb32061c0c30b3e 0x109c05c86030536 0x1f7214dc3cb118a)))) (q (q (q (w 0x11d6331846793ce 0x237456340c38186 0x98c14c447b956e 0x24c43d3429984c2) (w 0x30c23a82310cc6 0x12661a385408187 0x195c3368a9f01f9 0x5bc56f804b0d3e)) (q (w 0x2d8c20c8b748097 0x8b434e88b30be2 0xa0207ec39b0baa 0x8b634e866b15e6) (w 0x140c3d284650f31 0x19ac1168b79094f 0x67423180fd0df6 0x96402381f7044e))) (q (q (w 0x129a256c79504a2 0x197c044822d0e1e 0x109c56e8b171166 0x118c3ca839b095a) (w 0x67413182610baa 0x96402381f7044e 0x13e414e422d84a2 0x129e142880f053b)) (q (w 0x3f432f8427162d 0x20404184a70736 0x6c4116839101ca 0x17dc04d8229044e) (w 0x984128859b08c6 0x96402381f704c6 0xa0404481bc8137 0x118c07e869d0cd6)))))))) (q (q (q (q (q (q (q (w 0x1e5420a822d8236 0x17c4459822c882b 0x9f436044ad8baa 0x22244598b6309a7) (w 0x12b420c822d09cf 0x8b63ca8415017e 0x3541ce85f91145 0x1c64140808913ea)) (q (w 0xd6434e86d90cd6 0x17c45b182b4882b 0x105444488b30402 0xc433782bb0f42) (w 0x125c05680bf12ce 0x140c3d2879907ea 0x17dc07e822d09f2 0x9442ea859b08c6))) (q (q (w 0xe6c12c804703ee 0x46c04d82310f2a 0x135c0ce81b6845b 0x148c3d284e1093a) (w 0x1adc451870f13aa 0x197c044808d0ce6 0x2b7458b87450e82 0x1e541cd822d084e)) (q (w 0x46c231809b0462 0x9842ea80c30b36 0xdc4543409b84c6 0x8b63ed829d09f2) (w 0x199c04481a9036d 0x1a9433980010502 0x17c411c874503da 0x6130825f0baa)))) (q (q (q (w 0x67426b85231145 0x1c641408089036e 0x1064273869d0cd6 0x125c05f80b10002) (w 0x127408d846301fa 0x432f40fd8982 0x1b9458b80bf0162 0x8b428380fd084e)) (q (w 0x118c04d87cb0736 0x30c2cd84c10236 0x98c130825f0baa 0x22cc46087588003) (w 0x6ec08f866b0192 0x20441d84f900a6 0x6c40d7877f0d7e 0x89c1c880e501c2))) (q (q (w 0xfe411881f70452 0xe401987550eba 0x97c0238001006a 0x166c08d825104b2) (w 0x61af85d50186 0x8c404dc2670fa1 0x11ec27c883d0722 0x46c000832d0f36)) (q (w 0x649885d50186 0x172a058c16515ad 0x167c4d740c38462 0xfe411885ce81fb) (w 0x1f5c36d885c8353 0x26e196809a845b 0x299a11cc8df0cfd 0x8e444d426783d2))))) (q (q (q (q (w 0xfd4531423984be 0xdc601a8ada856b 0x254420c80bf09cd 0x1a744598a2915ba) (w 0x24b220ac5d50502 0xe6c20a865f010e 0x118c40b8787108a 0x9842ea80010236)) (q (w 0xa6208dc4d904c6 0x136440b8787108a 0x46e1af80010236 0x2020b5c16b0501) (w 0x54a076c03f01da 0x14040dd4153825e 0x21c214cc0350072 0x75c108439b8b52))) (q (q (w 0x8462d08a4a83af 0x258220ac5a11455 0x1694503447b8b4a 0xd2e0fb834a892f) (w 0x287218bc5ab062d 0xcc42b444ad8662 0x139e2d288ca89b3 0x70a27fc58111e5)) (q (w 0xfc45af41c387b2 0x5c62cb81708a0b 0x11da0d5c4e90355 0x166c30544778b56) (w 0x14be2d588808a43 0x3e2042c08505e9 0xf6411040f98652 0x24619880908443)))) (q (q (q (w 0x2120d5c5950355 0xf4407d4085806a 0x8862d4822081f7 0x46a17ac0f90a89) (w 0x4456245318662 0x2a4193455b800e 0xc9e1ef87128153 0x1e621cdc59f0735)) (q (w 0xf6c1f787a10e02 0x15a64f387908ac7 0x1e843cc844315f9 0x97c1d783db07de) (w 0x257a2cac3eb0f46 0xfbc3cc85b38baa 0x1e7c1f587a30f4a 0xd722eec3310002))) (q (q (w 0x1e8c2fb85630c3e 0xcc4000879f07d6 0x1241cb435d8bba 0x18bc32782090132) (w 0x1b144e8899d15e2 0x1d4c3a886a50d12 0x16543d340499416 0x2662cf859b0f22)) (q (w 0x165606380cf0e6d 0x16ce3d185b30f49 0x1274018c6ff0061 0x1e8c2fb85630f4e) (w 0xfbc1ed82c507d6 0x26412882590f26 0xfac1f787990b66 0x12419880010f3e)))))) (q (q (q (q (q (w 0x110c1d7879b0eaa 0xfac3d183db0f42 0x82c19880010f3e 0x1261ae82330b8a) (w 0x2665bc8a0d1285 0x1e944f1846d0f4d 0x7dc113819d0132 0x138412882590f26)) (q (w 0x1e7c024857f0b9a 0xd7c2cf83310002 0xbf43c740998ad2 0x1d5420984370be2) (w 0xd762ea879b0f2a 0x11b22b1c7e50f49 0x17163d3856989e6 0x2122eec2e31705))) (q (q (w 0x2754220892d0676 0x1774042c5030baa 0x98c3cd87950eaa 0x1e62220c35f04c2) (w 0xd742b184410d5e 0xd7619880010f3e 0x11063d381050f49 0x1e642b1c61f1365)) (q (w 0x167c2fb84410b8a 0xd742d9444186ba 0x16ce1ae85f7075a 0x16cc3cc861f14c5) (w 0x264119835d0882 0x43cf857f0bee 0x8e2024c0490662 0xcc41b081f3015a)))) (q (q (q (w 0x104c06040998baa 0x17541b080990122 0xcc400a40918b3a 0x1384236409987f2) (w 0xe444a688530183 0x167c11887e510a2 0xcc400085f7002a 0xd764f387d48473)) (q (w 0x26419880010472 0x245405d42398bee 0x8e611c80488883 0x1eb2210c4c10841) (w 0x104c21b85f105fa 0x1f2c198809b0baa 0x33455245b38eba 0x6c4386883b0102))) (q (q (w 0x89c07280e1035e 0x9643fb81f70452 0x8c41af878104a2 0x166c19885f7002a) (w 0x17144f387da8b8b 0x2643f2842110d6 0x108602482390bee 0x22ac44484090995)) (q (w 0xcc40dc86690cd6 0x17ac4b983868b8b 0x2dea2f0c5710bd2 0x4cc04245f38d12) (w 0x1fdc2f0854b049e 0x94412c826304c2 0x1f0a2a5c35f1082 0x104c21b8a2905fa))))) (q (q (q (q (w 0x1e0c42088130a96 0x8c423283911056 0x542bf80990b3e 0x1f5a17ec3310bee) (w 0x17743d6439193ce 0x7cc3e5875d0196 0xcc404d83910122 0x44c28989de8123)) (q (w 0x141c24e8a7f09aa 0xb14233809b8b36 0x2462fb80910726 0x16cc4c288b51451) (w 0x5404883918826 0x1aba048c3310bee 0x5404c80910722 0x198c17e83310bee))) (q (q (w 0x12621082390092 0xe22048c089036d 0x205c2ee4239819a 0x111c02488450f0e) (w 0x5423188450f0e 0x12419885f70f52 0x8e6159823885fb 0x2caa1c8c0cd11b1)) (q (w 0x9da0d0c93b0342 0x10bc57a4277818a 0x43f288508843 0xefc42c44478662) (w 0x31c146446587a2 0x2b52233c3870fa6 0x2224441454b967a 0x2d340de80b10cd6)))) (q (q (q (w 0x20f44bb80848b67 0xbf41318261009e 0x264429685b28bf3 0x20f4414804f14de) (w 0xefc2fc880f0efe 0x3ea296c82905fa 0x14b442d45f98886 0x5cc1a2452d8fca)) (q (w 0x175455b88390ea2 0x17ee55a867e868b 0x203c3bf8a6f0b65 0x984414804f107a) (w 0x2b40ba45ff85fa 0x17fc2ee87c111e2 0x203c3bf83610afe 0x14b41ed87e5107a))) (q (q (w 0xa5c4314175888e 0x5d617e87e502ea 0x16ca223c4670715 0x200c41887730a06) (w 0x9841988001009e 0x2b7c4418a9088cf 0x208a296c6a50d12 0xd7c198800108ce)) (q (w 0x222405d446785fa 0x2354025869d1522 0x204c3c187c30166 0x9442cf846d1082) (w 0x13bc281882a8b67 0x20ac42080848bbb 0x9842d9813308da 0x17740fb82fd04c6))))))) (q (q (q (q (q (q (w 0x167c018408586be 0x211a018c49d0a0e 0x15ec2f485e10902 0x86c018426186c2) (w 0x240413082c509b6 0x214283849d13c6 0x15f42fb859f03ee 0x278c23a403187d6)) (q (w 0xbf407a80310466 0x156423383eb02ea 0x2162968b828063 0xcc41a2877b1016) (w 0x98e1d78261852e 0x152c2ea8a7910c9 0x220c05842978baa 0x2bc413d877b1016))) (q (q (w 0x1d4c352868915aa 0x127426a85230bfa 0xd1413182970a0e 0xebc2ea859f0662) (w 0x25ca131c3db058a 0xd16289857b0bd6 0x21643ec80af10c9 0x17ac2bd4475904e)) (q (w 0x13fc0fe83448ab3 0x44c58284bb097a 0x166c283849d09aa 0x17e43e743458afa) (w 0xa5c116847504be 0xb141318345045b 0x96414b426387b6 0xcc44ec85fc868b)))) (q (q (q (w 0x141c24e84d50a46 0x96416285d5068a 0x7c442e43458b3e 0x1a6c221868b0fae) (w 0x96423a8ad5148a 0x26c0f8c5f70b1e 0xb1413187f7068a 0x5d417e85f707b6)) (q (w 0x209204dc03108ce 0x11944138465077a 0x98c130829684c7 0xa32130c5f7075a) (w 0x2dac3e9857b0942 0x28bc04f84030bd6 0xb1c06988e31676 0xd8445f81f70afa))) (q (q (w 0x17dc13083ad0b3e 0x17dc1d6822c813f 0x8cc01d40d3813e 0x34c01dc5df058e) (w 0x15f407a85f7013e 0xa345978820813f 0x100c2058b6b0fa6 0x238c59d8a2f01d6)) (q (w 0x167c1b088bf0afa 0x34c1d682c681a7 0x7c2069c5f7068a 0x34c01d85f7075a) (w 0x17dc04d809f0fee 0x5d42be82fd01ea 0x275a018c03108ce 0x21201dc41906b6))))) (q (q (q (q (w 0xbf43c38845102e 0xb4a018c35f0062 0xb1a04dc3310bee 0x14b413c409f93c6) (w 0xbf4069cb830d4a 0x200c418877301d7 0x34a000c3310002 0x129c3f2877f107a)) (q (w 0x17cc4f5417585fa 0xc44a1824f0e8a 0x40188175054e 0x171c2cf823283e3) (w 0xcc416983ef0b9e 0x7c430f82fd01ea 0x5d4286857d0bee 0x142c11041f18062))) (q (q (w 0x1f94236886a8443 0x12143f5422d9502 0xbcc177809300b6 0x14341538ab304c3) (w 0xbf407a82c9045a 0xa5e000803107ea 0x2940c6834b0389 0x7dc28a8247048a)) (q (w 0x10d421b852685a7 0xb4c2f087cd0bd6 0x9643fb81f70a2a 0xa9c17e80f504a2) (w 0xa3a12cc0311312 0x294c1c48365005a 0x148c2098aef09aa 0x236c45985fd0bea)))) (q (q (q (w 0x17542cf869b0d3a 0x142c153849d1312 0xa9c4a9825904f2 0x7c414b850b02ea) (w 0x42bf83f50662 0x27820f8c59f0062 0xfd428682a704c2 0x8cc4fe82c9045a)) (q (w 0x3d4000857f03e2 0x27220f8c2fd0062 0xc42fb822d0c3e 0x2caa116c1f10136) (w 0x24c02d80250046 0x16e15382f305de 0x143402d87650ac5 0x7c404d822d07de))) (q (q (w 0x17dc17e80f50062 0xbdc01180d083e3 0xe342408485062e 0xa9c385876d0466) (w 0xf8c2868aaf138e 0x40ba83610afe 0xc40f882fd01ea 0x8e30f89c68003)) (q (w 0x1dec40588390109 0x2162ea82fd131e 0x152c432810510c5 0x8c2ea82fd010a) (w 0xc40f880010bee 0x15fc1a082330442 0x3d42fb80010136 0x601881f105fa)))))) (q (q (q (q (q (w 0x8e1f7850d00b5 0x21143c3881701d5 0x46c42840018002 0xc600085850fca) (w 0x1cda042c4fb0b5d 0x82204dc0090006 0x2fc10440eb817a 0x1b425d410584fa)) (q (w 0x46e2ec837280db 0x25a20bac4270be9 0x88640381f18c36 0x219c42f85a31461) (w 0x202c110881a845b 0xb541a34221902e 0x1a40ea85410a7e 0x1a40ea849884b3))) (q (q (w 0x1d1433e81c684c3 0xb3c130427d83a2 0x1c641ca85410a7e 0x113433a86770dae) (w 0x18b436486e9038e 0x9860e881d50d7a 0x1694524897511f9 0xb3e20688fc852f)) (q (w 0x5d4169cadf11ed 0xbf608d82d596c6 0xd061958b6f1069 0xb4a1a2c0db118d) (w 0x2e4462803b084e 0x1cfc17e403b96c6 0xbf613388950d3e 0x2cdc14082cd0d39)))) (q (q (q (w 0x109c05c816f059b 0x5245a94347918a 0x2e4166434b828e 0x17ba166c8c5084e) (w 0xd1c560435b970a 0x7405c85d90bae 0xd021b9c0f506da 0xdcc196884503e2)) (q (w 0x175c16943738a8e 0x7c441a42d38bb2 0xedc11082d3108a 0x1cfc4cc817506e6) (w 0x1b5c32d88bb0d3e 0x19fc34388950d16 0x14c412d825d04ce 0x151c2a9846304a2))) (q (q (w 0x1af43648258875b 0x247c0ba834b06e6 0x22ec35b873f076e 0x1f5c21f86d70cb6) (w 0x19fc3438685112a 0x2e453381f10c26 0x1f443e5875d14b2 0x94429883ad0fbe)) (q (w 0x15442a3855308c6 0x179c1ad85d90bae 0xdcc01d42598fee 0x22ec34f873f084e) (w 0x225432286d70cb6 0x9741db867f0d0e 0x217c05c826704b6 0x205c3c388450fbe))))) (q (q (q (q (w 0x94412c85a30b32 0x1f6201dc7f70bce 0x2b7c57042599636 0x1cfc5b181750236) (w 0x2c6c13388950d3e 0xec12c825d04b6 0x225439f88928077 0x1cca01dc03b1572)) (q (w 0xcc412cc5b11702 0x4f201dc03b079a 0x28e054836b0146 0x148c43884ed0a7d) (w 0x1e1c422829b0e32 0x584144828084cf 0x1fda1adc4390912 0x4bc0b48805152e))) (q (q (w 0x2e401d835b0f8a 0x14ec03d81db0602 0xb521adc3030692 0x20216ac69f0e7e) (w 0x4d40908137147a 0x5a42148268826b 0x91440281350f8a 0x94412a87f703ee)) (q (w 0x4d63c480b90076 0x1fdc44a825705a9 0x89c0f381f714ce 0x14ec1ff81cd03be) (w 0xec2d282511362 0x12a134c8450f0e 0x9443fb864b03ee 0x106416a404b8416)))) (q (q (q (w 0xdce55c8b07112a 0xec2d285310096 0x51c4a8404b8172 0x14dc28c81350096) (w 0xf7c18b835b04d2 0x21c413384ef105a 0x21143c380b90076 0x4d607a823708a6)) (q (w 0x140c16681650095 0x154297404b8796 0xb0c0d780ed089e 0xc1c1ef83270a12) (w 0x1304436885f105a 0x12c3358b5680ab 0x15414d8503009e 0x28ec09a85350a72))) (q (q (w 0x217c1168453046e 0x169407a8787108a 0x94423182210076 0x288441240558a62) (w 0x1ddc51d804b10b6 0x2a4273404b906a 0x3b628c8517100a 0x140c027866b0375)) (q (w 0x74c51088250536 0x20d451d804b10b6 0x88402a81f10eee 0x12e23182510a62) (w 0x192c16a88951571 0x5341a540558a62 0x9f45b18260826b 0x1e1c422834700aa))))))))) (q (q (q (q (q (q (q (q (w 0xec1058531102e 0x2314213841908c6 0x12c1ac83b7026a 0x1520a6c3310172) (w 0x1564628419068e 0xe4c5a486531535 0x2e0437041f1876e 0x4d41c980550682)) (q (w 0x2e40f88359076e 0x2d6400e41358662 0x1c8200ec331050e 0x123c19c85431702) (w 0x139c2be85bd1502 0x201405280a908f6 0x3d429d85190a2e 0x886291861b06da))) (q (q (w 0x123c2de80a309cd 0x19630d8065069a 0x7c414d866b14d9 0xedc00e83310172) (w 0x28e07a836d06b2 0x1274273806515b1 0x28ec414857d11de 0x104c1c980a30f6a)) (q (w 0x58430d88c50852 0xcc405c81f1059a 0xdb41ac83b7003a 0xfd41d5406581ea) (w 0x204110841500ca 0x1fdc0b081f71466 0x1ac0e68255059a 0x115c0f8801d026a)))) (q (q (q (w 0x1a3c3098611087e 0x2314209814d0c36 0x12c1c98359076e 0x944298836d01ea) (w 0xcc401d85a50416 0x133c172401d8172 0x2c044258567090e 0x12e30d845307c2)) (q (w 0x46c3c3884505a9 0x20d416a40658e7e 0x1ae39f811b0eee 0x7c409a832d00a9) (w 0x194025806b076e 0x2ad439f85f10826 0x2ae40f5867f112a 0x179c3fb825504ae))) (q (q (w 0x742af85710ba6 0xec2d2820b04a2 0x96200ec0b90662 0x76198801d079a) (w 0x12e0e3891b1315 0x2d7202ac1d1038d 0x2544025816502de 0x12e10580b90a62)) (q (w 0x2c6c01d877b1072 0x95c1b9403b803a 0x1dec01d806584aa 0x7458d88391016) (w 0x96c12e82fc803b 0x206c424878b0fc2 0x1e2c0258531003a 0x194298801d1092))))) (q (q (q (q (w 0x743c588491036 0x3c2ad401d8a62 0x65400687228077 0xee187803a8097) (w 0x19628c81db0a75 0x11e4035c5230e91 0x114c50140a38a86 0x5360548804826b)) (q (w 0x9e20cac26b044d 0xfd45c7401d803a 0xa2400e41cd8c36 0x53e0a78274803b) (w 0x7c60f481eb0f91 0xe9a110c4290be9 0x48a116c36708b2 0xd1444d412388b6))) (q (q (w 0x9862bf8ae284b3 0x17dc468861b033d 0x9a61eb8b2c84cf 0xb4c13ac3190395) (w 0x134a13ec5f50bde 0xa265b185f50846 0xa2214dc3130d85 0x22244598203016a)) (q (w 0x263c34e85530bb2 0x17642f740b59372 0x74405842038d82 0x15bc4e04289838e) (w 0x4ac39a42cd8b02 0xb4e192851e8257 0xb564a088bd1171 0xb96370871116cd)))) (q (q (q (w 0x97406c891b04f9 0x72213ecb2904f2 0x186c22f41c98632 0x139438642fd8c32) (w 0x2bb42bd43138e3e 0x11a218bc38f148e 0x1684089432784e2 0xb5e01f82d68683)) (q (w 0x22421a2c3db16d5 0xcc427a81dd83ba 0xd2e1ed82c4868f 0xfbc01187651365) (w 0x215c00e87aa869b 0x1a2424a435b8002 0xdce39488b30e66 0x2d8c2fa84230d81))) (q (q (w 0xe9e0a383708727 0x261a0cac5a50329 0xeb6000837786ee 0x21321dbc5e90af5) (w 0x19430840af815e 0x25ca1e5c5e7048a 0x1e5c54743cd919a 0xf7e198849309d2)) (q (w 0x1274480837d0af5 0x1334494871086fb 0x146a1f1c1a709de 0x178c29b861103b2) (w 0x7662598973096a 0x3a611880e908f5 0x100e29581a50999 0x3c1468291070d)))))) (q (q (q (q (q (w 0x102e1878011000e 0x10662da872b0a89 0x21c4213c9f110d9 0xa74436444d8fbe) (w 0xa5417081a3089f 0x9a41b083e9071a 0x16e443641a38b46 0x116e4548a2688b3)) (q (w 0x16e43ed858d10d5 0x186c15a825108cb 0xad612884590afe 0x9445108a5f0fbd) (w 0x178c59342b5856a 0xaa4150896e88b3 0x10d42bc803a8553 0xaa41c487cd071a))) (q (q (w 0x27c43c2446787d2 0x234a234c7810ebe 0x11fc08b82f11662 0x145c22b83ab00b2) (w 0x116430886131076 0x1a3c1f484670bc6 0x7340d182c908d2 0x16642bf8a211392)) (q (w 0x73655d886c8347 0x1a3c21082a90711 0x1e241f485a1082a 0x9344cd87f68757) (w 0x184430982cf00ca 0x1f342bc856b06ca 0x1604153838d13d6 0x68c3ef83ab039a)))) (q (q (q (w 0x13845b841a387d2 0xd8424282c905de 0x1604153838d0712 0x1f7c226887107d2) (w 0x73615a81a30c36 0x186c210848115c9 0xa9c22742c98b42 0x7341648389052a)) (q (w 0xfa415a81a30c36 0xccc0b588f68347 0x9e20e6cb630836 0x2ca40e682b584ba) (w 0x225434f873f0593 0x1e1c40b80ad1136 0x9f2177c7df108a 0x9f644a869f0e7e))) (q (q (w 0x1f1406587a91136 0x1e1c42287df05de 0xbbe0d180ad102e 0x7f43868a8f0e3d) (w 0xb3c3088065049a 0x94c49c87f70a3a 0x22742cc846504a2 0xeae30d889b0d0a)) (q (w 0x25741d5893d0fb5 0x32c06680c5021e 0x272451080ad0466 0x211a062c2670c36) (w 0x114c4b48b6b0bc6 0xeae30d857f0b32 0x10862f186930c21 0x186c13084e10189))))) (q (q (q (q (w 0x2552062c1a305de 0x38c1d441a38662 0x103409840e386d2 0x5d408d86c08263) (w 0x154c44842ef96c6 0xda628083310402 0x10b2226c3c51669 0x2c42ec81d10392)) (q (w 0x25ac2f785f50dc6 0x1e0c13c80b51106 0x1a9400e88411026 0x22cc399867d0d12) (w 0x2c619885b10e52 0xdc20e4c34710d5 0x6e40de814703a6 0xd1e33986a504f2))) (q (q (w 0x10b6438800111a1 0x15142ec84710535 0x22cc5b188910bea 0x16bc39786b70e52) (w 0xcc42e988908537 0x4439444f8a02 0x5d408d8b4088cb 0x1a94164446796c6)) (q (w 0xb2639488b30e66 0xa04100846f12d9 0x11b6441862e88d3 0x68223ac0f316a1) (w 0x8220d0c2a707e2 0x2d9223cc0ad11ca 0x125606587c3015a 0x210440987830169)))) (q (q (q (w 0x125424cc7a7016b 0x214c20f8478892b 0x7b447c4495892a 0x11a40b38a0f0892) (w 0xa0413c820113a2 0x1ccc34486a51082 0x14042d787291166 0xcfc20c44498662)) (q (w 0x106630b882b079e 0xfc43d3849b0161 0x12541c48419075e 0x2502058c44d10a6) (w 0xbe12b8255005e 0x214c05882a70831 0x235c25640b1889a 0x109412ac5f50e7e))) (q (q (w 0x21dc19e886a8833 0x249c258433d8162 0x1a4414a80850e52 0xf143d3882b10a6) (w 0x1f0c19e83d3079e 0x2c443588770832 0x2a0449e40b18662 0xee419b433d8952)) (q (w 0x2c443884950786 0x113647d87dc8833 0x107c42e8aaf0462 0x21ac18288530762) (w 0x10644158495067a 0x10660588871075e 0x12541e383bd066d 0x1e9a19bc0b110e2))))))) (q (q (q (q (q (q (w 0x250219bc3370832 0x111443543c7883e 0x1c0c41583fb0e1e 0x21c4118842d008a) (w 0x58458b44198162 0x11a61fd811f088b 0x272a24dc6011389 0x1254234882b0bba)) (q (w 0x106405888710462 0x191444d4419883e 0x1a7c39f846688d3 0x129c44a80d8894f) (w 0x204c3c184190fba 0xa7443544199082 0xc9c05144b18a1a 0x109435b86f50f86))) (q (q (w 0xa0424d86a10d46 0xc9e19f878502c2 0xc9c08f80451731 0x1384258882b067e) (w 0x24dc19b823111d6 0xe2c2b58389052a 0x21c42bf849507e6 0x5420c88530162)) (q (w 0x1a52193c33108c6 0x21ac182882b0bba 0x21044098783053a 0x12541f98389052a) (w 0x106442980b110e2 0x2c624c83270fba 0x2e2a14ec1eb0f39 0x7a405883278826)))) (q (q (q (w 0x5b60b68b16866f 0x177220cc8950401 0x20aa24ac4e1137a 0x104c1fd84999396) (w 0x21ac2be84950162 0x1f741cd8231067a 0x1e9c2248871066e 0x143424c44b3816a)) (q (w 0x15f424a84b30b9a 0xe6c118833d10d6 0x112443883370fba 0x2c420980b50f4e) (w 0x1e9c31882088163 0x1ae441b82de816b 0x143c027867103b2 0x12c44158a6d1116))) (q (q (w 0x16b43c2800110e6 0xe2414a836303e6 0xe2c2b585c709c2 0x2cc3e1843707d6) (w 0x15fc05680b110ca 0x2e63d380b910a6 0x2c4432861b08c9 0x2d441541d98b5a)) (q (w 0x2e419e886b1442 0x21cc058886503b2 0x1b0205ac5ad0002 0x1a241b440b98176) (w 0xb7e25681f38e66 0x1c7a05ac0b510e2 0xfb42c082391186 0x8e605a80b110ca))))) (q (q (q (q (w 0x267a066c0cd0ffd 0x9ac3ee81e904a2 0xcde128835f10e6 0x21c40ec88af0899) (w 0x9562098255016a 0x122c03282970c39 0x230c0df82cf1076 0x160411c8245048e)) (q (w 0x1e140fb81c9089e 0x2d4058886507da 0x6fe2d68255066e 0x204c3c182c90959) (w 0x1f0c0df87dd1082 0x91c0cb8a10837f 0x184430982cf0486 0x15fc43988c30bce))) (q (q (w 0x21c4216800103b2 0xfb419b8255037e 0x65e05a80b110ca 0x340fe82cf048d) (w 0x90c0ff82ce837f 0x184c0df8a11048a 0x4920dfc5e70c22 0x94413587dd0b22)) (q (w 0x21c421681d9037e 0x214c29888730f86 0x1ca425641c9832e 0x10a405e81c914ae) (w 0x65e3e1819710a6 0x2d8c19988890171 0x1d1434e80b98836 0x3f20e4ca8d04f2)))) (q (q (q (w 0x2c443281d90afa 0x93c0cb4239816a 0x51c0ea80f8832f 0x9e4140853f0a8a) (w 0x1ccc39786a50d6e 0x1e0c28083310b5e 0x2d40cb813301ea 0x2aac06c40b58162)) (q (w 0x8e451087dd0bba 0x1844291833d10d6 0x76443985e7066e 0x2d4438842d0002) (w 0xa02058c0b110ca 0x1ccc05ac6a5068e 0x176c50941978b5e 0x2c605887f503b3))) (q (q (w 0x2411cc01d0eb5 0x1c9a12ac00b0006 0x17542d882978ec2 0x2c42c184430776) (w 0x112c24b878d0b52 0x10403b806f00f2 0xc0048013007e 0x1de42cf87890016)) (q (w 0x1d6a164c75f0b56 0x1c7445682cf8a62 0x13c42d7873305c6 0x2c00180090eae) (w 0x1e343b3876f0066 0x160c01f8041092e 0x167c3c485a90162 0x228407a823685c7)))))) (q (q (q (q (q (w 0x112c164859f05c6 0x1d7c03b806f00f2 0x584056841c846f 0xfc1f6811d05ae) (w 0xf041bb411d807a 0x24298890d115a 0x1dc037800b0006 0x229c4c342c980f2)) (q (w 0x2404d83c102d2 0xb3a0b4c00b0006 0xb2438e8169023a 0x1e2400580030012) (w 0x259457c874c823b 0x47400983bb02d3 0x1de411b8251043e 0x160c2cf85ab0f12))) (q (q (w 0x1e3400580030012 0x1bc03c844b092e 0x1d7c01f804100ee 0x7dc22a822e823b) (w 0xfc02084970f1a 0x1dc037844b023a 0x12b208ec75f00f2 0x22e210fc11d15d6)) (q (w 0x1a94344827b013a 0x243204ec03d007e 0x27fc1e3871d0ba2 0x2c001803f0012) (w 0x1e403b806f007a 0x3f630d80fc846f 0x4c11b809d0e89 0x8942b2825101fa)))) (q (q (q (w 0x1e2437b82310456 0xfc004821f0002 0x1d7c020800b0006 0x2af4236409d823a) (w 0x1a943448abf15be 0x2e243b3876f0066 0x27404d811d0bb6 0x46408e409d8016)) (q (w 0x1d7c04e85a50f1a 0x1e242d480b1121e 0x2763af809d0b3e 0x1dac4b884eb0161) (w 0xfc1da83c90ef2 0x3f627083af0082 0x236c3c6825f1415 0xe94393843f08a6))) (q (q (w 0x3f43bc877d0b5e 0x243ad83b5078a 0x10c0058003007e 0x3f61d7809d0b16) (w 0xb5c05685010345 0xebc2d6820b046a 0xc4a08cc09d03d2 0xc00484e100b6)) (q (w 0x16ba02dc0430016 0x1e342ea805b052e 0x25142d1843f0162 0xd8447183a50ed6) (w 0x46404d83c107aa 0x2c001803f0012 0xebc04e858b0086 0x2742c581e501fa))))) (q (q (q (q (w 0x3f600e809a80b7 0x4660f480bd1401 0x1e24021803f1729 0x2a9c388411d80b6) (w 0x2720b8c09d02e2 0xfec07e41a38d9e 0x166c5a740fd8eb6 0x13cc27e87850f02)) (q (w 0x16c3c480430082 0xab44a941e589c2 0x116c03e421f8a0e 0x179c483807d84a6) (w 0x16c00086f7013a 0x89600580030012 0x2c42818b710139 0x142db87808457))) (q (q (w 0x2c00180090eb6 0x1e2404e820b0086 0x1e0211bc76b00b6 0x8dc2bf892f043e) (w 0x16c3c481e90456 0x87e3b58503013a 0x1bc422585e70145 0x195c12882530d6e)) (q (w 0x5cc0818a230cb2 0x1e403b806f067e 0x2c00180090dee 0x16c3c4800111a2) (w 0x28e1df809d01b6 0x5cc30c825104fd 0x36c1de8571015a 0xe24009845f0a76)))) (q (q (q (w 0xd242858779070e 0xbc417988e3063a 0x24342bf82a107de 0x10c01e803f003a) (w 0x27403c807700de 0x2437b83030602 0x4468800b0006 0x272081c05b0f12)) (q (w 0x2c43c0822b93e2 0xf43b8850b0a1a 0x1d5c1fd806f0086 0x16c3c480030206) (w 0x2c424981a284ff 0x2a7427c850b052a 0xd2406287811246 0x9fc30d811d1566))) (q (q (w 0x87c081875707f6 0x2400086f711a2 0x10c01e800b0006 0x16c3c4809d0416) (w 0x1dc41f780fc818b 0xf400580030012 0x16c3c4806f0086 0xfcc2e8818681fb)) (q (w 0x1dc037803d007e 0x272081c05b0f12 0x1514390868901b2 0xbc20c3c1e5067e) (w 0x1e24021803d07f6 0x31418f832300b6 0x68c0c3876a8347 0xc00480130eae)))))))) (q (q (q (q (q (q (w 0x68e00e81878016 0x10c020859b163d 0x28a10fc05b0f12 0xd143bc804f03ca) (w 0x1bc0d1890d0afe 0x16c3c4807900ee 0x4c0628323064a 0x61c00580030012)) (q (w 0x28c13f876a8147 0xf41fa82f08147 0xc8c02d87890086 0x61e05180c5063e) (w 0x172c2be82370a1d 0x23440c385cf04ce 0x2400086f70c36 0x16c3c4800b0006))) (q (q (w 0x10a408c41a38146 0xd643ab81810e3a 0x1dac04e801d0766 0x1bdc08e8779030e) (w 0xc004805b0002 0x2d4a08cc0a30016 0xd5c04d80db077e 0xe241c380ad021e)) (q (w 0x16c3c4800b0afe 0x1dac0628323064a 0x2742cb8161030e 0x43c08c875a821f) (w 0x121c3bc843f0346 0x1bdc30d811d091e 0x2c00180090002 0xc7c192805b0f12)))) (q (q (q (w 0x26a062c0a3018a 0x3141fc83eb0472 0x1e2400580030012 0x2c204dc0a300b6) (w 0x130416340a391de 0x43e24e80b0818b 0x21da08cc4a30161 0x135405841878982)) (q (w 0x8de26d80b08347 0x2c211cc4d70161 0x130429d427f89be 0x6d626081b4852f) (w 0x2c2150c5090161 0x16a405842ad8a16 0xb262cd80b0858f 0x2c2167c5a70161))) (q (q (w 0x141c05842d78b42 0xc06260850e85c7 0x2c2189c4a50161 0x14e405843378a6a) (w 0xd1626880b0867b 0x2c2161c2c30161 0x6c405841af835e 0x6b60d680b08363)) (q (w 0x2c21a3c9010161 0x2684058435f928a 0xdde4c480b086d3 0x2c21c3c9a90161) (w 0x207405843c79296 0xf564ef80b08793 0x2c220ecb050161 0x2724058442d93c6))))) (q (q (q (q (w 0x85e10b80b08887 0x2c2224ca770161 0x2934058444b94fe 0x113e29080b0889b) (w 0x92222ac4c11501 0x2b4c05842498982 0x84610880b088b7 0x2c2232c9530161)) (q (w 0x70c0584415882a 0x1600280b08387 0x2c2085c10b0161 0x44c058420f841e) (w 0x11b653180b08227 0x2c21e5c4c10795 0xd04058437d86fa 0x19626080648683))) (q (q (w 0x2c224ac4c10929 0x1e22058c781043e 0x104c222421f80b6 0xc3c2288487091a) (w 0x10c02081710422 0x474392821f0c36 0xd4c02d80010dee 0xc165809b00de)) (q (w 0xf8a0b8c00b0012 0x1bdc12886110a46 0x234400580030012 0x165c10f805b0002) (w 0x1634112809d057a 0x474392821f0c36 0xc02d80010dee 0x2c404e800b0012)))) (q (q (q (w 0x8ac38640b182e2 0x234405886eb1366 0x16c00086f70c36 0xc0058009043e) (w 0xab42218922823b 0x2c437589b3023a 0x437b88d10c36 0x87c02d8043007a)) (q (w 0x2c6001800b0012 0xfe4486801d0e6d 0xc00480b107d6 0x1e403b806f0016) (w 0xd5417840b1843e 0x11cc5b980de823b 0xcc3778719146e 0xcfc1e187670ede))) (q (q (w 0xc00480b10026 0x252404e40df8016 0xcfc0f2893482e3 0xc00480b10026) (w 0x4720b8c1710016 0x1bac1fd89b30572 0x1cdc00088d102e2 0x2c001800904aa)) (q (w 0x16c0378043007a 0x476058821f0136 0x3f41aa850d0731 0x2400e873707f6) (w 0x10c01e800b0006 0x2434058821f0136 0x796037807900ee 0x1be445986a508cd)))))) (q (q (q (w 0x1444108847301be 0x8b41d2830f087e 0x1dbc019803f07ce 0x26c02180410ece) (w 0x234437b809d0786 0x1cdc10f805b0002 0x4c19f841f003a 0x2c00480030162)) (q (w 0x37e0b0849a8083 0x4c01e803f022e 0x2c00480030162 0xdd431984a6844b) (w 0x1d9c3b78033015a 0x4c20f83c3013a 0x2c00480030162 0x170c06f81148067))) (q (q (w 0x1c941ac8033044a 0x7439b841f0082 0x4740f286eb0786 0x1bc01e803f121a) (w 0x4c10f807900ee 0xc00580090162 0x5fc14a85888067 0x11541aa849305e2)) (q (w 0xf422189b30e1a 0x26c04e806f0086 0x23440b886eb07de 0x2c10f80b10066) (w 0x3f201ec0090006 0x87c081803d0b82 0x5c437580330162 0xf600580030012)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040504),(2,75264081834669510554468454),(3,128657491853445),(7,128657491853459),(8,128657491853475),(9,1008895386771816544),(10,139653010366582),(13,4949487368146134812267670362366100),(14,696345),(17,9187509990133503410328),(23,7707578121995292376720704261980166),(24,15302557823),(25,1736839),(29,75566940623005555088785586),(30,10268762238),(35,16711630906),(36,136897721466904),(37,5071211541164764753877460648779939),(40,9740205143287027277828),(42,20133175343),(44,905319193217540233),(45,1106041),(46,109960827576452),(48,1582216129874555527191914881269764),(50,16040419431),(53,9408965512751395758175),(54,604186074354943536047022768328),(57,177),(58,252563344060155608334577418256),(62,6912696375),(63,9187541524128665870537),(64,95668115996806),(66,206716307161189),(72,162730271318033),(76,139654688612505),(78,1105974),(79,9187509991782703751352),(81,1153058409173942374),(82,117658147291287),(84,117661972979867),(85,619035913036677177452637946002),(87,64685353232786859703590937),(88,1843335),(90,15975348794975511085080),(91,4990007617582793537179848369430674),(92,15386295968217549742086),(93,1788098381286187014),(96,15637405799),(97,77380440041904637786644633),(98,13423403111),(102,8117540287063461666949),(105,572000038058926086),(107,193138595433860469253046665220),(108,2523191),(113,9076770979995400216723),(116,9408960992109137420441),(117,20670226461),(118,631423173329142563385780953271),(119,819742003801809042),(120,963857191877664914),(121,963870386419851410),(124,237708969987889299084955287558),(125,53332622778393),(126,127558382854279),(128,14462814860124271362078),(130,1788098382561558534),(133,76775977055518536274329702),(134,10805747849),(135,15369789542),(136,9261256434031359631513),(137,74357498213472275128426598),(140,15772442726),(141,25502113877),(145,77078245363381793302241437),(146,169330495381533),(149,74960300628061137415471224),(152,122608030015634),(154,9408960997608574828694),(157,56825417187140972093513861),(161,11807330404531276496927),(162,12986944727638819987479),(165,50583441154067),(166,77076917161775289605742762),(167,860289795624386721),(169,41543222946071605709378039526515245202),(170,115763650198590893023289465),(180,38387859416308402258370622),(181,21475074065),(182,6510313501),(184,1105993),(186,25502064717),(188,999917878962077875),(195,125352446599271),(202,9408681751889541742758),(203,36574359943371071028428824),(204,1058448727910678691),(207,9445854497301537136824),(208,70126147105811483663212678),(209,9076870068534930620518),(212,9445854489604955496601),(213,1612349146651205687),(214,96218475946086),(215,100616522457190),(216,100617059360870),(217,100067236438181),(218,95668720124007),(223,77380661402803833608298652),(225,7933059328928937877606),(228,351317058979602438),(230,940931146800447517622188351494),(235,12215214247),(236,59),(238,66528373178469),(241,1941732),(248,12483739699),(249,3088505),(250,1121523864994226360),(257,14611532732515717054530),(258,55531042054169),(259,483348),(263,75264081843683307013193830),(264,1148547110884655206),(266,6510256178),(267,8449577170191993028710),(271,2031751),(272,25502064669),(283,9076843043636752203878),(284,9076870068534930358374),(285,229253879128093),(289,855787295844155546),(292,11476983911),(300,3247018800379179769876),(304,9445854489604955742334),(305,1008923977697665049),(307,1148554809278374072),(308,9408947486809692741830),(311,1148522920890466438),(314,20133421133),(315,9150544416351278243960),(318,11400439154611012706310),(319,9076870065234516426854),(321,89070240825411),(324,119694724539607921792851974),(326,887298196832829572),(327,109412279795844),(328,950348591616016516),(329,1022406185653944452),(331,131407344418919),(332,19865214983),(333,299617156656041770671910690844),(334,753723),(335,11953940565911115702276),(336,128108474212454),(340,8634058128326315778182),(342,136904835670118),(346,21475287071),(347,604183655912936430039030988937),(351,9408852906269715611846),(352,179227241021511),(353,118210990497894),(354,14362935495),(355,16577388646),(356,16712130662),(358,77078282319927483605622948),(359,16577650790),(361,15906717917),(362,6174498836),(363,17114783846),(367,121),(369,136904835899494),(370,8762293135876090398982167211991110),(371,886400735498763035597200678959),(375,1783634365352886338),(378,7464184254687902994950931219677190),(381,14942340130748496445506),(382,42706621998084637944824117313815429278),(383,923326993851793540),(384,128108407095399),(386,8449599696438547783828),(387,74959525675627517491986504),(388,986377388634980484),(389,1058434982672908420),(393,15235047526),(395,42374132442590650273090883088098410644),(403,1810482),(408,119),(409,25501999133),(410,409632),(411,140203773485158),(414,140203772993638),(416,77077581307605190771515494),(418,131407277252710),(419,1153058409174204518),(421,1121515618522693831),(422,9445854487954882896024),(424,123159329734856),(429,139652205052024),(430,116560447397972),(431,7969961829224621981798),(436,1031442525658071142),(437,981902380739747986),(440,237708063293524588113074257929),(441,377),(443,1031441426146426982),(444,1391662868097171476),(445,1603349094289154116),(446,42540367084086718355596038731940118630),(450,13208400242012188368963),(451,9445854487955016720486),(452,990910679573102740),(456,8117540287063193231493),(457,14611532727568720052290),(461,135801967935590),(467,237708063920772435063622270985),(469,631424683969822679765284847806),(470,1040472),(475,74357940975877835846017202),(480,64683508779089959310008409),(483,1148547113166618726),(484,1148547663123529830),(485,633902378211769004919182737511),(486,5071218969410053739338476677537970),(490,1121526064956604518),(495,60480052568134),(510,2393564522011669832017055712936006),(513,13208400238713586106415),(514,9076793500193768792262),(515,9445881518899032973502),(516,2523235),(517,73753109063630655013429452),(519,6490608781231828046739334823518214),(522,1153061708111528038),(524,3448882),(525,25502113821),(526,75264192578183247009431654),(528,633902378212012225139127599282),(531,1117018059967356983),(533,1040503),(534,1121522215793655910),(541,972894631258988677),(544,1788105528111767558),(545,1153058408100339814),(547,604181238061297200778131513478),(548,855784545454309478),(549,76775866397583089014980710),(550,8781695138458540515430),(551,616565776757819242229450195046),(554,15301681255),(556,9445881518899972260015),(557,9187550529677914873958),(559,1008928926708973726),(560,1144037465621479582),(562,9003074085041038983270),(564,414379549934411796),(566,9445854496201421430886),(570,4381530367737529625072446706163845),(571,636378257183647716534449004697),(572,1220700),(573,1148520721666203798),(584,3113011),(586,75264709168074405641527399),(587,1148520721598955670),(597,604181237950387018668943917188),(598,3080313),(620,170428463505446),(622,968391031162069145),(625,59489889687644719326815724927050891286),(627,9408938480159858057399),(635,1004420376862843026),(642,9002970490153102155909),(664,1040469),(665,13503584176538450182190),(670,139654017663150),(676,28253823077),(678,100617327411258),(684,74357940935341590908985522),(685,5071211541165355067697819817230470),(692,8523669577),(714,7859042644861767557144),(738,57181517430822),(743,1153058409375531192),(765,1391679362986172466),(774,99135717634043377827258376),(778,1148522920622030982),(784,17249009761),(786,6003850763226274190184815050063878),(789,729669461565677652),(790,14794766178158820032578),(791,14610172612439680614406),(794,3481897),(795,417),(798,3252489),(801,14462598659850004201478),(804,15237560108916392214578),(805,2555776747748960717202868393869318),(806,8449581680390569533588),(814,32),(815,1947304454500553425822304321011718),(818,7969822190145161576581),(822,3449129),(825,3547433),(829,3481901),(830,3547437),(833,202317119627337),(836,3547445),(837,3383607),(840,8117526769666905841817),(843,3383611),(850,3547457),(851,14499618272979467206722),(852,3252549),(854,23891583074),(858,3449161),(859,3481969),(860,3514697),(863,89070240825351),(864,14610298737421724516418),(865,2150173130585465956269840052797468),(867,28522119176),(870,304564685535939171768556896278),(873,55531847458889),(875,3383639),(878,77076917049169904617586839),(879,89070240825423),(885,900808995714924616),(891,1144003375592931454),(894,3088741),(899,35667370430758769427873862),(902,1026909785281298532),(909,202317119430673),(910,729668911339962396),(914,963859390498111574),(917,3088753),(918,819744202422255670),(922,1116981777828708472),(923,729666712316706840),(925,8006589573652508475420),(935,609131789255712101706524459157),(941,954852191243370580),(945,9445881518900173562039),(948,436896998315450393),(985,990909029164671124),(1012,9187586561773334503608),(1014,21475631133),(1019,12483231802),(1020,9445854496202495295614),(1022,1787965339372404740),(1024,8449599696438547857609),(1026,1148520721598988442),(1028,75566940623006105582846130),(1030,619044377030187124733630783666),(1034,8191345281055680061597),(1036,67705823328126532246773849),(1040,75566940623002805772632227),(1085,554626153516774707917492453380),(1087,9150544416351546679416),(1089,1788098381286154246),(1090,1026938374999433316),(1091,8191327264457341984921),(1092,3416373),(1096,67078330433640),(1097,3113019),(1098,3449141),(1099,2150158270771006118228631549427716),(1102,3481957),(1103,8744815141316914987162),(1105,202317521756177),(1106,7379400247656378327068),(1109,3383655),(1112,9445854497300731584665),(1113,3416445),(1115,25568985120),(1118,3121461),(1121,9003002018649833939091),(1124,9076798002144061595846),(1126,75567051312472798621507762),(1127,1144042962843959422),(1128,16712130686),(1130,21475074073),(1136,57181114900560),(1139,794649),(1141,9187586561773334364313),(1146,3547168),(1147,2150158270771006118235229424582662),(1149,753719),(1154,9482581286284998475860),(1157,567045152502920110435027959940),(1159,25233924199),(1160,977391630326628436),(1163,75264709168099148881797304),(1166,9408839395470833500310),(1170,9003002020299303198868),(1171,3416421),(1173,3022860),(1174,999436),(1178,27918139472),(1180,77380661402821421229924407),(1182,852069),(1183,117659959255191),(1188,3416119),(1190,9187586561774408368312),(1192,262164),(1195,2531360),(1196,3416186),(1197,206716306989143),(1206,25502122035),(1209,1053968221517553861),(1212,2523195),(1214,25502163021),(1215,206718655995932),(1216,125357748330601),(1217,8449581680390569140357),(1222,3088434),(1225,20737482807),(1226,162734633951287),(1228,1396215947962236935),(1231,507954),(1240,1117021365079736440),(1241,9445854497301805596873),(1242,1053962173263855674),(1244,21475631129),(1245,3023177),(1249,436897547265712148),(1255,4899209241),(1256,21475631121),(1258,8188133456),(1266,15704875175),(1267,1040439),(1270,1396180759362191382),(1271,3246852154548113539080),(1272,6913040439),(1277,9002984003701568995476),(1282,8188182632),(1284,207265324662864),(1285,1720444884563509310),(1287,8121024567),(1288,16040419490),(1291,507963),(1293,67075913957405),(1294,25233924214),(1295,73753035317191151377784965),(1296,1148554809546907849),(1308,628911625031406149845175746576),(1312,9445881518898898723006),(1315,77078097856988695796269234),(1322,3023145),(1323,27985149972),(1325,1477234008990990361),(1326,3113079),(1327,507959),(1328,136903761911961),(1330,237593),(1332,17249058913),(1334,19864821785),(1335,15302459497),(1338,202317522280521),(1348,963857191877664917),(1351,23891599461),(1353,2941237),(1354,6510313497),(1356,20737490952),(1366,14647174191377277050914),(1368,3088446),(1370,1860053724232704050),(1373,101),(1374,21475319855),(1377,1585320401054588960),(1379,24696913999),(1380,238051247046664),(1391,21475041297),(1395,3547186),(1414,999474),(1416,57181114900553),(1418,3416156),(1419,753696),(1420,6509764628),(1422,1333122671218974728),(1424,1053967671761666148),(1425,29058736153),(1428,21475287087),(1429,70126147119328882098208916),(1431,887309743919513732),(1432,963870387829194903),(1433,206716306989129),(1436,9445881521099733590183),(1439,3023169),(1440,6490633545776634927191981038166022),(1442,89470250856633543073857540),(1443,175928370454559),(1445,9003002018649834152084),(1446,6979584008),(1450,19865215014),(1453,9445854497301805473945),(1457,3113067),(1460,14610172612439882047494),(1462,19865067558),(1471,31435650338661513768132614),(1475,25502163035),(1477,753714),(1479,77380440041904637786636440),(1480,2621631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2486754 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27407e89f10559 0xf4011870d0162 0x87c0b886eb0066 0xc00580090086) (w 0xea2001c05b0002 0xafc1e04009816e 0xa4414783af1032 0xdcc2d8400b8006)) (q (w 0x34c37b40238662 0x1afc14180230016 0x26d2005c0f50dbe 0xb543a7802389ce) (w 0x10dc00983bd0e4a 0x102c05680d10826 0xc2c14783af071a 0xa4c17f828d0612))) (q (q (w 0x15fc46880f50522 0x1bdc00e875b0e6a 0x1c92019c0030002 0x3fc396800901b6) (w 0x295c4da865509ce 0x10dc009817305aa 0x102c05680d10826 0xc24185828f071a)) (q (w 0xa4414982ff051a 0x1cd42bf88d101ea 0x437b801d0eb6 0x4a004c0030066) (w 0x1d6c00483eb152a 0x8a01ec735003a 0x9644f7872d03d6 0xf420984ab015a)))) (q (q (q (w 0x1bac3928173009e 0xfac1f783db0026 0x15fc37b80330012 0xc2418587350002) (w 0x1d6c148829305fe 0x260058003003a 0x15f408782e30979 0xf9c23b85ca8017)) (q (w 0xc04040138462 0xce001890a8047 0x185201ec00304dd 0xc148403f8006) (w 0x10e00183088083 0xa3202dc0030525 0xc597406f8006 0x1e6001844680ef))) (q (q (w 0xaa2040c0030ab5 0xc0d0409b8006 0x27619280cc8007 0x2c61b082cf0af5) (w 0x2de36b88ab09c5 0x9d2066c02d01a1 0x299434286c30cf6 0x1e8c40588390402)) (q (w 0x17d4200855316c6 0x2ec5b440d18bde 0x1b02069c68911ea 0x106c19981cd0882) (w 0x96c069874516c6 0x36206fc1c904ba 0xfec23640fd9326 0x95c0b1827a81ff))))) (q (q (q (q (w 0x4762d287628207 0x7bc044801910f5 0x6f40e9814703da 0xa0410081b90412) (w 0xb0c071417184f2 0x12f40c983cc82ff 0xf1c11b841d0c0a 0xb8c2cc81a30682)) (q (w 0xf9c07941a1821e 0x72608f811502b6 0x74412e80df081d 0x19ec34f81c70396) (w 0x1dec06c8685112a 0x3d452f88391016 0x79616f886681bf 0x202c3bd827d0401))) (q (q (w 0x37c3d181e91072 0x7060e0802281bf 0x9e414088830511 0x1d1435286890cfa) (w 0x202c3bd801d01a2 0x652068c7a31072 0xaf4366421f83ee 0x7140a6422589da)) (q (w 0xf1c0d881af09ce 0x674112810f05c6 0x7dc23d819501aa 0x21642be85db0fe2) (w 0x5c20a6c2cb058a 0x1a9434486730a06 0xecc0a685ef0e8a 0x37c3ec823110b2)))) (q (q (q (w 0x21a455d886301a2 0x27c009414d86da 0x15f4118859f07ce 0x79c0ca87f08027) (w 0xe9a04fc20112f2 0x224c026864b02c6 0x1cfc0de82790502 0x1a1444a86350d3e)) (q (w 0x17140ce81a5013e 0x23ac27082e3057a 0x20e43bd814d109e 0x2164118859f01ea) (w 0x218c43482cb0026 0x37c3ec80d11576 0x15f41fd89168027 0x1734060842c809b))) (q (q (w 0x15a4085409f8afa 0x17dc04f8a6107e6 0x218c02688270026 0x1f64118859f1576) (w 0x4e0f280d101be 0xf2a04fc0e108f5 0x3060fb826b0b4a 0x3460858a610859)) (q (w 0x73205cc8b30171 0x2af408180d30e8a 0x47a05cc0b90d3a 0xca069c3f30462) (w 0x2aa019c2a707e2 0xd2c2e340ab8af2 0x131a06fc57f0886 0x243a081c32b065e)))))) (q (q (q (q (q (w 0x13c419783291412 0xe542aa81028217 0xb7435886d71156 0xcac194804f09e6) (w 0x69c3e84103865a 0x8741d5414d899a 0x9a409a80c505c2 0x20f20b1c26706c2)) (q (w 0x6be51081719576 0x6bc40f83bf0205 0x99c1198163106a 0x20c442488d10ff2) (w 0x2114198801d0002 0x2122081c79b0216 0x58e422861b0002 0xfac0d7c01d1061))) (q (q (w 0x6ba0f2c10b108a 0x79408181af8afe 0x1e6c085884502c6 0x14341ef883c8207) (w 0x42c422832f0656 0x26e459f8ac683cb 0x1e6c081801309de 0x22ac118814c8207)) (q (w 0x2b1c41e8717009a 0xcbc19583311576 0x42c42285990206 0xcc4231801509de) (w 0x2a4c0d540158206 0x2124510883d01b2 0x58c0d487d10002 0xcbc0f280150026)))) (q (q (q (w 0x56081810b108a 0x4c20f835907f9 0xf9c1fc8831106a 0xcac19483af07e6) (w 0x155c5734103865a 0xca456387070e42 0x207c279832f0656 0x2b0a00ac331002a)) (q (w 0x1adc2a0410b82e6 0xca40d4c685029b 0x1f440f48201065e 0x10b40b841ab8462) (w 0x6ac00a83310206 0x67c07d80128207 0xab440f82051062 0x40c3cd82c9065a))) (q (q (w 0x3ee00a80a3107a 0x17220b8c3f50025 0x5416480fb035e 0x296a07dc1030f36) (w 0x1bc4085419f8656 0x207c131819f0d6a 0x5416487e903ea 0x58c00e88310026)) (q (w 0x40c3cd80fb0b5a 0x296c4dd8ac68217 0x42c27082ad103e 0xcac07d81630026) (w 0x40c3cd85ad002a 0x26e40a686a081f7 0x1e6c009832f0652 0x42e2d681630206))))) (q (q (q (q (w 0x20c42218b23103d 0x54081879b003a 0x270c009414d8216 0xb8c1a38261075e) (w 0x110c40f85ad0002 0x4d20b1c01d1062 0x4c1d58361043a 0xefc1e88295106a)) (q (w 0x13f416e82d9075e 0x53435d8163107a 0x3ec119832b0652 0x13c2d680011092) (w 0x744188443103e 0x40c3cd810b002a 0xa544fd883481f7 0xb7416c83af077e))) (q (q (w 0x207a09ac32b0652 0x1aea0a6c4430a06 0x2b40a681351646 0x110c40f804f01f6) (w 0x42c00e88310afe 0x5600a81030f36 0x16bc39786b7158d 0x3ee1988015108a)) (q (w 0x40e16782c3046d 0x4a085c3e90025 0xfac00941358c36 0x58e1f08012829b) (w 0x4a0cfc3f90025 0x120c00941ab87da 0x79623e8012835f 0x4a0c1c1830025)))) (q (q (q (w 0x10dc00941818302 0x8161a4801283eb 0x4a10ec4390025 0x12040094225886a) (w 0x8b622980128457 0x4a12ac4510025 0x11fc009425788ae 0x9861a7801284b3)) (q (w 0x4a131c4850025 0xf5c009426787ee 0x9be217801284d3 0x4a13ac4310025) (w 0x5ec009417d82fa 0x6160c2801282f7 0x4a13dc48f0025 0x122c009427d890e))) (q (q (w 0xa3624480128513 0x117a009c48d0025 0x118c230429188c6 0xaa623183508527) (w 0xe4215cc4630879 0xf940bf42bf87e2 0xb86277840282ff 0x9f2172c59305c9)) (q (w 0x3ea04ac289012a 0x5600a88450a02 0x3ee16482ad0b99 0x12f41b383230021) (w 0xe8c1a082170976 0xb0c150810f078e 0x5432542178b46 0xbc600a862e855b))))))) (q (q (q (q (q (q (w 0x190a17fc0150d81 0x543534309802a 0xc3e00a862c8617 0x1b0a17dc01505f5) (w 0x5447b4323802a 0xcae00a8b408653 0x35a030c01500c1 0x545bf40d7802a)) (q (w 0xcbe00a865e865b 0xdc21a0c01516d1 0x5444b4349802a 0x73600a81cc8697) (w 0xbba1a7c015074d 0x541c942ef802a 0x1d600a807486a3 0x65a017c015005d))) (q (q (w 0x5414d4197802a 0x2d600a80b48537 0x80a05cc0150171 0x67c2e54015802a) (w 0x3fc1c3820e8407 0x83e0b889b281ff 0x14fc14d81d50399 0x1cbc45986b714ba)) (q (w 0xa6e14081470e52 0xd4e2d185e31011 0xd56112826f119d 0xd9e1b1826f1001) (w 0xdc615381f50d21 0xdd60b881630589 0xe1e2d1822d0c25 0x5c40b180af1045)))) (q (q (q (w 0x21437e86ac815f 0x1cfc2f685470a9e 0x10ac50543918a92 0xb3c16184048727) (w 0xe6611683a2872b 0x9ce13982570c25 0x161ba81710009 0x9e20c1c1830045)) (q (w 0x16bc39986a50536 0x8b40b183a28537 0x28c07f82328747 0x2ca417843a58afa) (w 0x8221d3cb4713a2 0xcc44f6401f803e 0xb8c08782388757 0xeec2c581688767))) (q (q (w 0xef61f8880082d3 0x25fa0b4c25f02d1 0x98400941f383e6 0x7840a743c1830a) (w 0x183c309803f007a 0x414177414f8aba 0x1a240f0c8b3020b 0x102177c7330e52)) (q (w 0x5f401143cb86ca 0x7ec18b417d830a 0x31e2c080c706ca 0x9a41b085a30731) (w 0x7ee13b8854830b 0x16940cf81350185 0x406185810084ef 0x6040d581f50511))))) (q (q (q (q (w 0xe660b8846c862f 0xf36182841311f5 0xcfc53a806b08e5 0x35c5a2406b8786) (w 0x18f4234814b017e 0x35e1b083a2817f 0x52e2eb85251409 0x3ea149c15b0525)) (q (w 0xf5207dc57f07de 0x68c22581130a26 0x108c58b43a3821e 0x564418b63002a) (w 0x4840c68a1105f9 0x179c2cc8247048a 0x46608c83b6848b 0xb0c1af82931191))) (q (q (w 0x46616381188527 0x106c05d8b6305fd 0x7e441042ff8666 0xd841ec8292876f) (w 0x18440ae82908527 0xb5c0d1415d8c1e 0xf462b28b4a8787 0xa341eac60904f5)) (q (w 0x12840fe857a87af 0xf7e19b861887b7 0x514109c25d0425 0xf061e0803c828b) (w 0xdea1b3c10b06cd 0x13d43948891124e 0xb3c1494085810a 0xa9c15084648527)))) (q (q (q (w 0x10340ab829086f7 0xa4e1ca829282af 0xe561b2836101e5 0x60a1f0c1f504f5) (w 0x754173417b82f6 0x15fc0a685ca8307 0xf061e0861285cf 0x8ba0b6c42502d9)) (q (w 0x182422d422f9512 0x85e087846d042e 0xf8e20a821b0421 0x9bc04a803f0c25) (w 0xb8c1e1403f84aa 0x8c407f43c3821e 0xe8a1f2c57d0146 0x171a1f4c2c905c6))) (q (q (w 0x18620b1c59d02c6 0x72a1f5c5e7007a 0x5c10486850cf6 0x17ec01740178032) (w 0xcc44bc85db03d6 0xbe403081ca805f 0x17644be832a80c3 0xab403082f98bde)) (q (w 0x5c3f68b63005e 0x9e41408167006a 0x2ccc00082ac805f 0x1a1439780d912f2) (w 0x18f413c801700a2 0xa040b3803505e2 0x21f6c9d11372 0x1cfc394802f1666)))))) (q (q (q (q (q (w 0x1ff410088951112 0x18f400b805100c2 0x1fb41f682f10cf6 0xa040b389b913a2) (w 0x19ec0e34017806a 0x1f2c0698794805f 0x16c41a58803102e 0x11bc20b8423083e)) (q (w 0x640f781ed12da 0x2d8c1048201015a 0xbc3a086850e5e 0x9e41988b2903a2) (w 0xd414081611372 0xab200bc017008a 0x5c06c81b70072 0x9e4339868912f2))) (q (q (w 0x1a94140816713a2 0xbe189805a8033 0x20ba01acb6305f1 0x146430886f06d2) (w 0x97410681010739 0x2d8c08d817500b7 0x1a7436c873f04f2 0x3644a48359112a)) (q (w 0x40c15d885b110a 0xe644288561046e 0x6741058a6f0886 0x69c16b85f709c2) (w 0x1e92030c135101e 0x1cfc01a40d3803a 0x7be06c88950d3e 0x21b4030880f0072)))) (q (q (q (w 0x95c02c406189f2 0x140c3da40138026 0xc4e281879885f3 0x2021a5c0df0749) (w 0x15e41b28363064a 0x1502040c64d060a 0x1cfc14085f508e2 0x1a1444a86b70d3e)) (q (w 0x43c11c852301b2 0x69c16b819d00c2 0xd2c09a836989c2 0x18408782370416) (w 0x69c16b819d09c2 0x4d41ba83468697 0xe66281882286eb 0x1fdc34e823b0f89))) (q (q (w 0xa241e0827904ea 0x1ea413382551272 0x4c17b423b803a 0x99c0be82a3040a) (w 0x26c42f2823a8027 0x743d4817d0026 0x5d45b1805a8027 0x1a7436c873f04f2)) (q (w 0x7a41008949112a 0xffc02dc3590b2e 0x205c11b82bb0bee 0x140c1b484a9060e) (w 0x674030810f0696 0x8ee27081a705ae 0x7a402d85d91435 0x814146821d0f8a))))) (q (q (q (q (w 0x4c304823b1362 0x743d4817d04ce 0x205c11b82bb0bee 0x20b41b484a9060e) (w 0x8e419b833d0a06 0x138416b819d021e 0x4e1a58061034e 0xbdc182810d07ad)) (q (w 0xa9c4d8831f064a 0x1604085836706f6 0x20b41b4801310aa 0x8e419b834b0a06) (w 0x67416b8061021e 0x21d2009c4e1034e 0x46a030c0130002 0x29a402d80d9117a))) (q (q (w 0x1441f283e90576 0x215c27c850310de 0x674105881b0f56 0x40d380610026) (w 0xfa453480de80a3 0xb2400984e10416 0x16e0308051034e 0x110a11dc00110dd)) (q (w 0x69c02d8a6f14d2 0x16e02880610026 0x230c088824f0155 0xd543fb81db077a) (w 0x1f1c28980b90a7a 0xdc41bd82a706ce 0x440d87ab105e 0x13e4281823b0766)))) (q (q (q (w 0x15fc02d814d0b9a 0x13840ce803900a2 0x69c03082c90026 0xd6c11980fa80a3) (w 0x82c2818001105e 0x3d40d380610026 0x141a3401380a2 0x2604161885a800b)) (q (w 0x1404009405189f6 0x16e1b786488027 0xab2055c2551029 0x77c0da411183a6) (w 0x76e45982fe836b 0x77e39987290d12 0x16042ba85050065 0x95c1ca838a8067))) (q (q (w 0x24c013805c8477 0x9ec1c4811705d6 0x9e0d581f50196 0x176143828b0995) (w 0x1f6a049ca8f10b5 0xbcc14a82a7010a 0xf3c3e782c30662 0xeec3eb83c50faa)) (q (w 0x7743ed4085875e 0xcc404284e10542 0x1f6a042c3cf0f9e 0xafc4c184130722) (w 0xcf4149838883bb 0x6b4081827f05da 0xbc042810700b2 0x5fc07381dd0e5a)))))))) (q (q (q (q (q (q (q (w 0xebc16182cf06be 0xf3c3e783d30f22 0x1f541dd87d706c2 0xdcc487402f878a) (w 0x8b4144402f805e 0x9a448e408584d2 0x26004873681cf 0x572081c5e51199)) (q (w 0x15ec01d83610a26 0x3c00380088077 0x3e0b6878e8013 0x22069c0d310a1) (w 0x175443040098022 0x1e6400e88228023 0x57600b81bc820f 0x1a1444a86350d3e))) (q (q (w 0x19cc0ae417f8402 0x5fc4b687450d4a 0xc241068090835b 0xa04160825b073a) (w 0xc2c08086ab04f2 0x84a048c81b0f16 0xdac08c40dd81ba 0x43e34101861a)) (q (w 0xdf20eec5ad0233 0x8dc00582cd0326 0x37c20e8113078e 0xb8c087857d0b32) (w 0x222445980148017 0x560b989b90d3a 0x37e3c787b10eb2 0xb840d28ac90e21)))) (q (q (q (w 0xc4400f829e8227 0x222435c860d05b6 0x1aa4536866b0ce2 0x740b7816505e2) (w 0xcc40278113077e 0x1ef445289cf003f 0xd1c3da80c501ae 0x16643ac84a9069a)) (q (w 0x17dc0a687f909c2 0x15fc0ee80df026a 0x35e3c7801d0f76 0x35c089cabb0f81) (w 0x15f400580fe81af 0x1eb455d87c101fa 0x35c00087c70462 0xcfc196400b8b5a))) (q (q (w 0x1ec43ac87b505f2 0x2c09a82310f5a 0x35c2d680010f8e 0x274405f83a681ff) (w 0x1a3433586ef028a 0x252420f83b10d3a 0xcaa05fc1e90662 0x225434f873f16c6)) (q (w 0x11e410084170846 0x1ef405f87bb079a 0x1ec43ac82cb042e 0x8c43d681e901ea) (w 0x1f042dd85c3026a 0x43e3800b1576 0x3f407f80d70b5a 0x2e06b82310f5a))))) (q (q (q (q (w 0x43e380df0269 0x37e00580a30b5a 0x67453a8a550371 0x3441e182370a46) (w 0x67c53087b505f2 0xb2406f804d11d6 0x2c21682e3021e 0x166409a820281a3)) (q (w 0x172c470873a81bf 0xcfc06884ef0b5a 0x1343da857d01be 0x3fe00580d70b32) (w 0x1ed406884ef1621 0x35c06f8599009a 0x1eba0a2c00b0afa 0x260c03e871d07b6))) (q (q (w 0xd8407187ad0c0e 0x3142be84dd1192 0x38e0058599009a 0x3545b680b70cd1) (w 0x1ebc10f847b033a 0x229407e87ad03b2 0x1cec07187bd0772 0x37c07f81450f76)) (q (w 0x16b42cc804d0f6a 0x13bc2be83310016 0x16b408c80d701a2 0xbbc2d8400b8226) (w 0x2c0f987c4816f 0x3462d282728017 0x356197888305e1 0x1a0a06bc5a31481)))) (q (q (q (w 0x77c25640df8a06 0x3fe40d878b01c7 0xab2089c88903b5 0x7541a04119828e) (w 0x9e414080bb0a7e 0x1d0435286890d6e 0x206c3c585f50e8a 0x150c16884cc828b)) (q (w 0x754216882f0376 0x25320b7c04d03a6 0x23540b887ab0462 0x1e2c089869d0fda) (w 0x2aec43788d11036 0x5c6281882f09c2 0x3fc43a87e1028a 0xab4118816e828b))) (q (q (w 0xa0446a81470f56 0x19ac38c816b04f2 0x2e4089869d0e12 0x10a442b814d02e2) (w 0x2aec4378145084a 0x2344198881b0f16 0x3fe3f080ff10ea 0x21d441782310099)) (q (w 0x13bc28085030736 0x8040a38956828b 0x154c2ec8a39133e 0x17bc1a1833b0a56) (w 0x1c843a285450a7e 0x20bc534814b016a 0x1342e58145085a 0x234411880990afa)))))) (q (q (q (q (q (w 0xb7c55d887510de 0x26607f87e101ea 0x72c2fa83190645 0x17642eb867b0e7e) (w 0x8045868685112a 0x5940e880d4828b 0x9e41408adf038e 0x1d1435286890cfa)) (q (w 0x540a285530bde 0x3fc04c87ab003a 0xf9204cc81b0f16 0x1b4c4378a6901fa) (w 0x743d5836d0132 0x26ca06ac2df10ea 0x21d41fd88d114d2 0x24f443740ff85be))) (q (q (w 0x1eac06a882f01fe 0x22f40e640d5803a 0xa0412e82f5024a 0x1a7438c82791652) (w 0x26440d878b1292 0x51206ac01d01aa 0x2640f4881b0266 0xad40e640d581aa)) (q (w 0x52e34f873f1652 0x2ca405d83410501 0x2640a588950177 0x52a0b2c78b1036) (w 0x1e2c06a800b0832 0x35604c81e91036 0x5be089869d0fd9 0x35404c81e902fd)))) (q (q (q (w 0x1da407f87aa81ab 0xd240db41718132 0xa04594816501ba 0x252434e868d0cd6) (w 0xcc442b8171003a 0xb0c430801303d2 0x82c46884e10746 0x13bc27c886f0132)) (q (w 0xb7c43a8503105e 0xccc04840dd81aa 0x1eac34880ff0016 0x36c2a885d90826) (w 0x2d8c2f785f50292 0x1a7c39f84d90756 0x225434586d70c6a 0xa9c100867f0d0a))) (q (q (w 0xe8c161886101ba 0x140c277886f105e 0x82c19884f90026 0x21d4468809903d2) (w 0x4e06a84e105be 0x2a048c3cb00f1 0x56459840998196 0x35649f824b0486)) (q (w 0x36e33f87390209 0x37600985ad0001 0x7d42f8846b116d 0x3fe1d7838b0826) (w 0x4161b083d90c99 0xcd20a4c53707d5 0x267a0b2c16103ce 0x11d20b8c7d504be))))) (q (q (q (q (w 0x37409a819f070e 0x8f4120813a8327 0x1414154403d807a 0x1cc04b831d0572) (w 0x159409e84070277 0x18c029856d0af2 0x59406e803d0326 0x7dc0ff80710192)) (q (w 0x4ec09f41cd8ae6 0x64c0e6823f0252 0x1594038805300c6 0xf40ff81f70af2) (w 0x15cc06e80c902ca 0x19c193813e80e3 0x4a40118459000e 0xf40f3823f0242))) (q (q (w 0x3742b680c902ca 0x11454c413b80e2 0x1f3a0c9c20114de 0xb9415e8829132a) (w 0x1a2431a889d0126 0x8041d783fb0d0a 0x56c049c455022e 0x144c01184bf08ba)) (q (w 0x148c06e841508b2 0x24c19e41cd887e 0x35c25f802301e6 0x734003851f0246) (w 0x19c01080290056 0x10fc30885230272 0x24e06480dd0c26 0x32404983270279)))) (q (q (q (w 0x2844038813b0486 0x15940f385770c22 0x7dc2bc85730ada 0x37401e81ff03fa) (w 0x146a038c0c902ca 0x15dc304815b0382 0x115429f40938ae6 0x24c1f583df0a46)) (q (w 0x25c10086850d6e 0x6c015811700e6 0x260c1c681e3056e 0x14141f9843b0552) (w 0x15cc2b6856503ce 0x3240b2803d0af2 0x6e06e8071026a 0xac25f845502fd))) (q (q (w 0x8c090813d0052 0x144c0a483df0572 0x79c2bb8303061a 0x6c03881350aca) (w 0x59406e803d0c32 0x24e2b9856d0192 0x45440a813901a9 0x15cc0338021000e)) (q (w 0x59406481f70af2 0x1ec14b841c81ab 0x3240c9811501e6 0x12e4158806c81af) (w 0x4f2036c5650aee 0xb4c090c13f047e 0x35406b806d0247 0x170c1fd83e714c2))))))) (q (q (q (q (q (q (w 0x7dc0f385770b7e 0x284400d807103fe 0x59406e803d0c32 0x7f42b9856d0192) (w 0x9450f40d58126 0x48a06bc5650aee 0x15dc25e84b90052 0x147c03641238aca)) (q (w 0x1b609182ab0562 0x31403d817901e5 0xb8c2868665052e 0x7fc0fb806d0b82) (w 0xf430c801b00e2 0x15b4064816501ba 0x6e06a80930ae6 0x13e43ed880f0069))) (q (q (w 0x1a7c34286b70a7e 0x1a2c4cc88950e7e 0x6c19882010cfe 0x1c409a81f703ce) (w 0x37401e86190a46 0x15cc2b680c902ca 0x79c0d482008037 0x18c03980970672)) (q (w 0x1864291801b00a6 0x59401e85730ada 0x5fa00dc0dd0192 0x3cc1d081a309de) (w 0x170c2e0811702b6 0x37430481350392 0x138406b8a6e80db 0x1b40228057037a)))) (q (q (q (w 0x15dc10086850c6a 0x1c400d856d03ce 0x59406481ff03ee 0x4541cf84f68037) (w 0x6ac03c406d823e 0xc9c1e8407183ea 0x8408b407983ce 0x24e298835c8043)) (q (w 0x279c017c02f0759 0xe4a049c09300e2 0x97c2bc856502aa 0x15e42b28071005e) (w 0x24c00040d58192 0x159406bc0130127 0x4560fb81fd0af2 0x3f4029833d0045))) (q (q (w 0x18443ef823500da 0x59401e85730ada 0x7fc08a82570192 0x482029c01b03ee) (w 0x14c11581af0042 0x7dc116825701e6 0x4540b280c903fe 0x79c16f8855042a)) (q (w 0x79c5c540218036 0x3240b281210826 0xac19387b280a7 0x3240f3802100a6) (w 0xf431086128043 0x1b62b9856d00a7 0x159400880ff0759 0x1e2008c0130af2))))) (q (q (q (q (w 0x35412f801107ba 0x4c000802f02d2 0x59406481fd00da 0x4600d81f70042) (w 0x4a017c53102e1 0x79c008802f00a6 0x3240fb85730ada 0x46010801b02ca)) (q (w 0x16bc017c72b0a7d 0x1f7a029c331030e 0xfac2918053084e 0xc4009803d07be) (w 0x18c0fb85730ada 0x20540908067000e 0xfac06b40538af2 0x1c02984bf0a26))) (q (q (w 0x19c014802b00c6 0x15b42bb88150242 0x1c401081650192 0x15942bc81fd0022) (w 0xba014c1f70036 0x1f7a015c90f09d6 0x148c015802f81fa 0x4c01e83df0c32)) (q (w 0x3242b9856d0126 0x15e40fe802102ca 0x1c0fb801b0aca 0x440148275043a) (w 0xcc44c68a1c800f 0x424179401183ce 0xfec28687250752 0x1ac37580bf009a)))) (q (q (q (w 0x1bbc38c827904a2 0x3d44a4841f0d3a 0x1afc141806f051e 0x6e55d870d01ba) (w 0x1d6c31583f30719 0x15b400d402180de 0x840fb872d0ae6 0x7fc00380110e6a)) (q (w 0x462b2857903fa 0xa04002834f1639 0x19ac3868b2904f2 0x13844a4893d0d3a) (w 0x37409a819f0b8e 0x1cb42b6813301ea 0x15e4008807103ee 0x7fc0fe80070aca))) (q (q (w 0x4cc28081968037 0x6c39a80f50662 0x7f40ff80070022 0x13bc20a8b20800f) (w 0x13843fc857d1576 0x184c29181e50a7e 0x87413a82510c22 0x1adc2cc81350bee)) (q (w 0x104c2f385f50e82 0x17d43a286a504f2 0x15413c40118826 0x1a7400cc67d0032) (w 0x107c2fa8b150e8a 0x228c043892a8037 0x782010c147065e 0x4d410740299112)))))) (q (q (q (q (q (w 0x1ea4069810711a2 0x151448789f109da 0x228c04682650a66 0x1a6438a817700d2) (w 0xc3c17d841f0cc2 0x224c0ba811b0442 0x14c40098b630bea 0x51c38c82ef06da)) (q (w 0xa434e82790502 0x82015c7550f2a 0x71c30881d10a46 0x1a2433e825101d6) (w 0x1a743a285e704f2 0x7644688047026a 0x19743d480290056 0x14c400982df0036))) (q (q (w 0x53a010c7950eaa 0x1f7a015c289012a 0xac492403d8b4a 0xae13782550bca) (w 0x3600680f10891 0x1162023c14d07c1 0x3ba029c5a504e2 0x1560ac8223014e)) (q (w 0xf7a031c1b10471 0x178c1a980c500aa 0x168c116818501ce 0x2a02ac58106c2) (w 0x7dc2ac40678866 0x1ae280800080d3 0x140c416406d8026 0x21fc05080cc80e3)))) (q (q (q (w 0x144c11c4079831e 0x16041bb837b0316 0x8944d884f910da 0x42c270828d04de) (w 0x87c4f28804811b 0x28611680128127 0xcc42ed81eb1569 0x16140358890814f)) (q (w 0x2142035c5d50002 0x22f401a40bf9576 0x13411887d501b2 0x26e406f879f1046) (w 0x200c3b9869d0e32 0x1ac0098599017e 0x8c406c87d4818b 0x543cf404d809a))) (q (q (w 0x2fc4018773009a 0x222403580130b32 0xe640ae404d818a 0x37c39086a50ce6) (w 0x1a72026c04d1046 0x3f43ea40c58226 0x2fc1f2857d04ee 0x4c2d6804d120a)) (q (w 0x2bc5c740c980d6 0x125a057c79f0416 0x201414b80a51672 0x4741c3806501da) (w 0x1fda052c5e704d6 0x1f5405280cd83b2 0x2fc2be80c9015e 0x4c2d689050b32))))) (q (q (q (q (w 0xa02052c04d00d6 0xd5c1cb820901ee 0xcc4309857b087e 0x58c4268347075e) (w 0x1410c821b0afa 0x222433486d70146 0x6ec336869f0cd6 0xb8c0878237033a)) (q (w 0x13c1cc80a506ea 0x2fc2cc820f1046 0x1ac009804d120a 0x16064879f0b5a) (w 0x142f389790fed 0x6740dd866b1112 0xb8c0878375046e 0x208c02780a50732))) (q (q (w 0x2414064879f041e 0x4c2d68599009a 0x1d2002c0bf00d6 0x7b40a381d30112) (w 0x9e41408a0f037a 0x1a2433982010372 0x287428087330d4a 0x140414d404d8662)) (q (w 0x1416f885480eb 0xe41d5875c8113 0x15343ef4037806e 0xb4c47d8a4703b2) (w 0xa9c2c0838f0826 0xf7c0ab889e8073 0x71412640a385ae 0x1ee148815700f6)))) (q (q (q (w 0x1e1c052c0150f51 0x188401d40af902e 0xdb40578911013a 0xe42b88579021e) (w 0xdec1bb819b005a 0x1c427782d70b02 0x964307403b80da 0xbdc182833704c6)) (q (w 0xb5c153810b0102 0x15c401d858106f6 0x66c012802d0072 0xddc03682d709c2) (w 0x1c42c084ef06f6 0xc1448880a4804b 0xb61b688170f0e 0xd4403081cf1559))) (q (q (w 0x1cfc0db81c7170e 0x1a1444a86350cf6 0xbdc02288170412 0x1fdc2f383db06fe) (w 0xa9c01680ad040e 0x147c18f82d30312 0x940c58239066e 0x138408782d706ee)) (q (w 0x1604277837b00da 0xf54046402d80e2 0x42c17b8305021a 0x147c169831f005a) (w 0x940c58239066e 0xb5c08782a709c2 0xddc2c0837b00da 0x1e2012c07109de))))))))) (q (q (q (q (q (q (q (w 0xb60c7836d03f6 0x15ec01682d3071d 0x9418683630bca 0x43c16b837b06ee) (w 0x160403884ef054e 0x166401e402580da 0xb9c01f8232805b 0x9540094039829a)) (q (w 0x7e15e801e8077 0x2cc005817b008d 0x12bc38286890412 0x26c174849300a6) (w 0x5342bf85c70886 0x22446882e70466 0xb7c0008013003a 0x8ba01ec29501ea))) (q (q (w 0x7e412b819d04a2 0x21414481b904f2 0x1a7c06781f50122 0x2c0b081730c6a) (w 0x29944a88685112a 0x171c27080ad0412 0x2242bf85cb0466 0x400988d1003a)) (q (w 0x4d201fc0f505be 0x4c056803f1632 0x53201fc2df0002 0x74044803f1632) (w 0x31446a403f815a 0x72c18a8624808b 0x1a7c13c82810a8a 0x225431a867b0d6e)))) (q (q (q (w 0x9402282090d0a 0x205c3c3886d002a 0x740448abb007e 0x2200ac0ad05be) (w 0x9ac068811d02a6 0x7d4112857906ca 0xe241c6802b0466 0x23440a6813505ce)) (q (w 0xae00985e70afe 0x20b4342804f0d8d 0x941c4810b0412 0x2aec005886d03ea) (w 0xac40b8787008a 0x7404480f51632 0xb7c3fb80150002 0x154c4ac866a807f))) (q (q (w 0x42c416814514da 0xac0fa88170712 0x400e808901ea 0x2c16f87f7002a) (w 0x764473803f0166 0xae2f28038802b 0x6440eb80c700dd 0x8441e384b50792)) (q (w 0xe624f82b305ae 0xb1401c801f1699 0x1e1c07a805510be 0x20b402781f5004a) (w 0x74044886d054e 0x7e16f80010026 0x94c01683b70fbd 0x49c3fb8043142e))))) (q (q (q (q (w 0x9542f284110156 0x7d400f897306c6 0x21b400585810566 0x205c3c38abb008a) (w 0x4009801d0112 0x2db200fc01505be 0x6642a2819d14aa 0xce4047813d0262)) (q (w 0xd1c270817b04f6 0xe0c2bf85c7096e 0x8c04a83650082 0xe040a680d100a6) (w 0x8cc1598077101a 0xac4b985e305ce 0x234400980f5026a 0x5416f8001003e))) (q (q (w 0x2a016c01d0112 0xf8a016c02d14ca 0x2a01cc301058a 0x1dfc407804502f6) (w 0xe4174803d04f6 0xac00a8095045a 0x5342bf85c709c2 0x178c06880530046)) (q (w 0x22446882e70466 0x7c09a80f5003a 0xe616f80010026 0x1fdc13581f70841) (w 0x7d400580b305aa 0x5401c84130702 0x234417382330afe 0x7c09a801d0112)))) (q (q (q (w 0x3d416f80010026 0x2c05989508073 0xc8418d827b02c2 0x5401580390012) (w 0x234409a814d005a 0xb7c0008013003e 0xf607a801d0112 0x2440bd82710019)) (q (w 0x9f40a8822d007a 0xc84157831b04f6 0xe404d80090602 0x171c0158233005a) (w 0x23440a6813505ce 0x22407a801f0afe 0xb7c0008013003a 0x125a004c8e7002a))) (q (q (w 0x24010400d8dba 0x11c42a989d4802b 0x7632e81ad02fe 0x43c22681f70145) (w 0x8cc040826b0a26 0xc4c07d837b07de 0x23442be801d09de 0x4c2f380150112)) (q (w 0x7e00485ad0092 0x8ca00ec4e10039 0x12f40c5818d001a 0xd841bf83830b9a) (w 0x7c2ca84a107b6 0x3c468857d0bce 0x242d680490026 0x33400e80150112)))))) (q (q (q (q (q (w 0x2d4390400d8b5a 0x93c29181330a7e 0xd1c11980c1023a 0x84044814d05ce) (w 0x4d4468820f0626 0x16b40248013001a 0x16c16e400d8012 0x150c26284c305b2)) (q (w 0xa041a480f90376 0x1acc38c8143157a 0xa434b869d0cd6 0x34066400f81b6) (w 0x3c3e7400d8b5a 0x1f450d87cb0eba 0x7c42ed80090662 0x3e00285ad0fee))) (q (q (w 0x32c0fa823b004d 0x2e200ac181062e 0x2c3fb80fd0eba 0x171c270800f002a) (w 0x9dc468820f068e 0x4c0068135033e 0x15f400485ad0092 0x3c03e87ca801f)) (q (w 0x1fdc09a819f068e 0x4c2be800d04ee 0x3e00485ad0092 0x1419c80291269) (w 0x604008801504f6 0x67c2e384e104ee 0x1244688013026a 0x2e42008c0090b5a)))) (q (q (q (w 0x93c08981bf0d3a 0x1f2c3ae80110016 0x9dc09a88d101fa 0x242d680490026) (w 0x340cf83470afa 0x124009800f026a 0xd1a007c0090b5a 0x332008c3e507e6)) (q (w 0x12400d40158b5a 0x3c00280090b5a 0x7631b868c800b 0x28c13681b3089d) (w 0xb14001807f0102 0xb8c08781a10162 0xfcc2f3857d0022 0x1f3c3fd81ee8007))) (q (q (w 0x227a008c4ef0d06 0x40c0408245026e 0x1fc5958105060a 0x442868b5b0066) (w 0x1a7438c827904a2 0x15f400e80370c6e 0x32c00183f30bce 0x3c00a8007000a)) (q (w 0x12400988d1001a 0x1322001c0090b5a 0x1c8445586890812 0xbf4291853f0e2e) (w 0x1254124824d0252 0x15f419880c3085a 0x67413580e90bce 0x11ec0728007032a))))) (q (q (q (q (w 0x3400a80030462 0x16b4024801311a2 0x6d430c40058012 0x93409481570096) (w 0x24a008c5e70492 0x43c08084e70152 0x15f400283f30022 0x1c0ca826b01d2)) (q (w 0x540018231013e 0x4c468800d001e 0xe00485ad0092 0x3c001816d0015) (w 0xde4142814a8007 0x10a405e8125112a 0x21c01a832e800b 0x9e40e5833504ba))) (q (q (w 0x1a1433d81e90012 0x225434f8b290e7e 0x3a406e400781b2 0x3613b80dc8017) (w 0x2d2007c4f100a1 0x179c00940118012 0x762d28012802b 0x4a00fc5e30025)) (q (w 0x9ac009402185ae 0xae19e8012804f 0x4a016c3370025 0x95c0094033826a) (w 0xe63088012806b 0x4a01ec6130025 0x4cc09740138c32 0x106099824e807f)))) (q (q (q (w 0x10e10282a505ed 0x4e00a80270025 0x54022c0270071 0x932023c5230a52) (w 0x19c4924049807e 0xcc41778a1c8097 0x11600e8044809f 0x62024c0650091)) (q (w 0x9c11440198d4a 0xa434e4051803a 0x2ac4256405384f2 0x203c3bf800680ab) (w 0x148c022405b8fb6 0x13843f987190a7e 0x173c2af81d90052 0xcc0cf8231001a))) (q (q (w 0x1e9402d880f0efe 0x28444340458012 0xed42d7885b001e 0x21b405b82ef075e) (w 0xcc4407877f008a 0x3e00487a500b6 0x11600e80331161 0x2144022807510d9)) (q (w 0x1dfc00487a5001e 0x3e02d8331101e 0xa44009401b8036 0x14450280e50a46) (w 0x1fcc0f385530016 0x12c27081d902fe 0x15fc1f9823111d6 0x264007805b003a))))))) (q (q (q (q (q (w 0x6c42880090f4a 0x20a40e1885a8017 0x1ccc599890f12b6 0x1e94005886d0032) (w 0x2144007805b0012 0xdb403a400b8036 0x203c3bf80310002 0x2e005800f8662)) (q (w 0x44c44a869d0175 0x1dfc3ed80198296 0xd1200dc00b101e 0xd401d80e10092) (w 0xe401e8229044e 0x14c16a82510fe6 0x157c4288429017a 0x3402285cf0aca))) (q (q (w 0x1dfc0198231033e 0x243d2800b101e 0x38c436400d803a 0x203c3bf801b001a) (w 0x5ba006c00f0016 0x203c005800d0efe 0xd40af400b9576 0x7c0168038801b)) (q (w 0x16404b400f8042 0xd8c034401b8046 0x2a00fc00b0b02 0xa8400540318b02) (w 0xe6087800a8067 0x2a001c0030015 0x243d4400b804a 0xee0048794804b)))) (q (q (q (w 0xdb4004875500e9 0xc01d80250662 0x1f7c00c80068013 0x6616f8787102e) (w 0xa4403d80e50891 0x2c4310800f007a 0x7dc00f8027002a 0x8400480310072)) (q (w 0x332004c01900d6 0x1242004c00905be 0x3e00881450e8a 0x5ac0dc81410221) (w 0x1a74335803f04f2 0x3c0208113048e 0x9c00a857b06ca 0x7643fb81f7003e))) (q (q (w 0xb7c3c388170016 0x8400c820b0012 0xc41b6803900d6 0x1f2c02740098006) (w 0x1ca434580371292 0x22419885af0e4e 0x1a00ac0090a02 0x543ef88170f0e)) (q (w 0x21543ef8787000a 0x18a002c009002a 0x1e16380390056 0x3200ac04d0049) (w 0x1124095400d81ca 0x13400280e5001a 0x59c08881b68033 0x9e44e88281002e))))) (q (q (q (q (w 0xa74014869d0cd6 0x1e1c105841f0002 0x140048855102e 0x154c20c4017809a) (w 0x17c0e3892d0cf2 0x984156801b03a2 0x6e0be80230106 0x15c021802d1361)) (q (w 0x3400c8013025a 0x9c0a3801b006a 0x1a743fb82790502 0x1cc0be802903b2) (w 0x5c1338001000e 0xb1c1058033002a 0x1442a88170f0e 0x442003c04d0012))) (q (q (w 0x9e40dc871b028e 0x1a7433587190502 0x428181d90052 0x1e1c1058007105a) (w 0x140048855102e 0xab2002c003009a 0x142a785db0306 0xca40d28b54800f)) (q (w 0x25f45b186730532 0x274439488b3170e 0x1ccc352828102ce 0xab2004c005121e) (w 0x1741708529034e 0x241438385014e 0x1544e8828102ce 0x22ac35286730532)))) (q (q (q (w 0x161c48787270e66 0x11a004c00509d6 0x28143ef87f7003a 0x5fc07e81d90aa6) (w 0x1427780010c42 0xba004c0030012 0x36002800305be 0x5ac29f81d50231)) (q (w 0x1a7438c82790502 0x2c00781d90226 0x241b6800d0416 0xc40b87870002) (w 0x10a4000c08905be 0x1627780048017 0x2007c0eb0001 0x51c00340018052))) (q (q (w 0x2e00585f4800f 0x6f404580070bdd 0x15143a282790502 0x1a74384866b0e32) (w 0x1e1c00280010022 0x241058331102e 0xb7c0358003001a 0x225439f800a8003)) (w 0x1001e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h22 h26 h32 h56 h62 h90
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u26 (R u22 (R u20 Z875 20) 22) 26)
  have u84 := (R u20 Z970 20)
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u28 := (R u32 (R u26 (R u20 Z1405 20) 26) 32)
  have u30 := (R u32 (R u26 (R u22 Z1511 22) 26) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u62 (R u56 (R u22 Z2768 22) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u26 Z2953 26) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u62 (R u56 (R u32 Z3279 32) 56) 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486754 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4083,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R u37 Z2284 37),(R Z3235 u64 64)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),Z2464,Z3564⟩,⟨(R Z570 u28 28),(R u101 Z1891 101),(R u56 (R u20 Z2665 20) 56),Z3780⟩,⟨Z797,Z2148,(R u121 Z2980 121),Z3928⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1375,Z2342,(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨(R u65 Z421 65),Z1749,(R u121 Z2523 121),Z3617⟩,⟨Z628,(R u101 Z1936 101),(R (R (R Z2805 u86 86) u120 120) u126 126),Z3832⟩,⟨(R u20 Z921 20),Z2214,(R u121 Z3036 121),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4122,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1485,Z2383,Z3382⟩,⟨Z462,Z1788,Z2594,Z3665⟩,⟨Z705,Z2029,(R (R u56 (R (R Z2883 u24 24) u54 54) 56) u64 64),Z3877⟩,⟨Z1064,Z2233,Z3096,Z3974⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4146,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u32 Z1562 32),Z2432,Z3472⟩,⟨Z522,Z1847,Z2647,Z3724⟩,⟨Z758,(R u121 Z2093 121),(R u121 Z2932 121),Z3907⟩,⟨(R u71 Z1175 71),Z2255,(R u57 Z3118 57),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R u101 Z2313 101),Z3245⟩,⟨(R u7 Z339 7),(R u37 (R u1 Z1677 1) 37),Z2483,Z3570⟩,⟨Z580,(R u101 Z1898 101),Z2676,Z3786⟩,⟨Z811,Z2165,(R u57 Z3002 57),Z3934⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1390,(R u62 Z2348 62),Z3321⟩,⟨(R u65 Z431 65),Z1753,Z2541,Z3635⟩,⟨Z635,(R u37 (R u7 Z1962 7) 37),(R u56 Z2811 56),Z3859⟩,⟨Z943,Z2220,(R u121 Z3040 121),Z3957⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4130,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1497,Z2394,Z3390⟩,⟨Z477,Z1817,Z2616,Z3689⟩,⟨(R u7 Z722 7),Z2048,(R u57 Z2920 57),Z3881⟩,⟨(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),Z2237,Z3100,Z4034⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4152,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1591,Z2439,Z3508⟩,⟨Z529,Z1856,(R u20 Z2651 20),Z3754⟩,⟨(R u32 Z770 32),(R u121 Z2106 121),(R u121 Z2936 121),Z3914⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2260,(R u121 Z3149 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4092,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1363 u28 28),Z2325,Z3259⟩,⟨(R u71 Z365 71),(R u101 (R u65 Z1703 65) 101),Z2488,Z3577⟩,⟨Z588,(R u37 Z1906 37),Z2700,Z3792⟩,⟨(R u65 Z849 65),Z2169,(R u57 Z3012 57),Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1430,Z2359,Z3328⟩,⟨(R u26 Z450 26),Z1757,(R (R (R Z2567 u18 18) u54 54) u58 58),Z3652⟩,⟨(R Z651 u69 69),(R u101 (R u71 Z1988 71) 101),Z2824,Z3863⟩,⟨Z961,Z2224,(R (R (R Z3075 u28 28) u58 58) u64 64),Z3966⟩⟩,⟨⟨⟨Z163,Z4134,Z163,Z163⟩,Z1553,Z2411,Z3427⟩,⟨(R Z487 u90 90),Z1825,Z2627,Z3712⟩,⟨(R u71 Z740 71),(R Z2058 u120 120),(R u57 Z2924 57),Z3885⟩,⟨(R u7 Z1143 7),Z2241,Z3104,Z4039⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4159,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1597,Z2450,Z3514⟩,⟨Z541,Z1866,(R u20 Z2656 20),Z3760⟩,⟨Z776,Z2135,(R u121 Z2940 121),Z3920⟩,⟨(R u57 Z1248 57),Z2264,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4098,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1369,(R u62 Z2335 62),Z3263⟩,⟨(R u1 Z389 1),Z1726,(R u57 Z2499 57),Z3610⟩,⟨Z595,(R u37 Z1914 37),(R u101 Z2742 101),Z3827⟩,⟨Z859,Z2194,(R u121 Z3026 121),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4118,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1447,Z2370,Z3339⟩,⟨(R u26 Z456 26),Z1763,Z2588,Z3658⟩,⟨Z698,Z2011,Z2850,Z3873⟩,⟨(R (R (R u20 (R Z992 u18 18) 20) u24 24) u28 28),Z2228,Z3090,Z3970⟩⟩,⟨⟨⟨Z185,Z4140,Z185,Z185⟩,(R u32 Z1557 32),Z2420,Z3436⟩,⟨Z499,Z1841,Z2643,Z3718⟩,⟨(R u71 Z748 71),(R u57 Z2067 57),(R u57 Z2928 57),Z3897⟩,⟨(R u71 Z1169 71),Z2251,(R u62 (R u57 Z3111 57) 62),Z4043⟩⟩,⟨⟨(R u71 Z328 71),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R Z2460 u64 64),Z3530⟩,⟨Z548,(R u37 Z1874 37),(R u56 (R u20 Z2660 20) 56),Z3764⟩,⟨Z785,(R Z2142 u58 58),(R u121 Z2944 121),Z3924⟩,⟨(R u121 Z1276 121),Z2268,Z3231,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4085,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u101 Z2304 101),(R Z3236 u64 64)⟩,⟨Z334,Z1659,Z2467,Z3566⟩,⟨(R Z571 u28 28),(R u101 Z1892 101),(R u56 (R u20 Z2666 20) 56),Z3782⟩,⟨Z799,Z2152,Z2999,Z3929⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4105,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1379,(R u62 Z2343 62),Z3317⟩,⟨(R u65 Z422 65),Z1750,(R u121 Z2525 121),Z3618⟩,⟨Z629,(R u101 Z1937 101),Z2806,Z3833⟩,⟨(R u20 Z922 20),Z2217,(R u121 Z3037 121),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4123,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1494,Z2388,Z3384⟩,⟨Z467,Z1799,Z2607,Z3666⟩,⟨(R u7 Z707 7),(R u56 Z2030 56),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3878⟩,⟨Z1067,Z2234,Z3097,Z3975⟩⟩,⟨⟨⟨Z284,Z4147,Z284,Z284⟩,(R u32 Z1563 32),Z2435,Z3500⟩,⟨Z523,Z1848,(R u56 Z2648 56),Z3745⟩,⟨(R u32 Z761 32),(R u121 Z2096 121),(R u121 Z2933 121),Z3908⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),Z2257,(R u121 Z3142 121),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4089,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1341,(R u101 Z2316 101),Z3246⟩,⟨(R u7 Z341 7),(R u37 (R u1 Z1678 1) 37),Z2484,Z3572⟩,⟨Z582,(R u101 Z1899 101),Z2681,Z3787⟩,⟨(R u65 Z840 65),Z2166,(R u57 Z3003 57),Z3937⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4109,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1391,(R u62 Z2349 62),Z3322⟩,⟨Z436,Z1754,(R (R Z2562 u54 54) u58 58),Z3644⟩,⟨Z637,(R u37 (R u7 Z1971 7) 37),(R u56 Z2813 56),Z3860⟩,⟨Z954,Z2221,(R u121 Z3041 121),Z3959⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4131,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1498,Z2401,Z3412⟩,⟨Z479,Z1818,Z2618,Z3707⟩,⟨(R u7 Z723 7),Z2050,(R u57 Z2921 57),Z3882⟩,⟨(R (R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30) u54 54),Z2238,Z3101,Z4036⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4153,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1592,Z2442,Z3509⟩,⟨Z535,Z1857,(R u56 Z2652 56),Z3756⟩,⟨(R u32 Z772 32),Z2112,(R u121 Z2937 121),Z3916⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2261,(R u121 Z3150 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4093,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1364 u28 28),Z2329,Z3260⟩,⟨(R u71 Z367 71),(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3578⟩,⟨Z589,(R u37 Z1907 37),(R u101 Z2729 101),Z3823⟩,⟨(R u65 Z851 65),Z2170,(R u57 Z3013 57),Z3944⟩⟩,⟨⟨⟨Z88,Z4115,Z88,Z88⟩,(R (R (R Z1441 u84 84) u90 90) u96 96),Z2362,Z3333⟩,⟨(R u26 Z452 26),Z1758,Z2570,Z3653⟩,⟨Z652,(R u101 (R u71 Z1997 71) 101),Z2832,Z3864⟩,⟨(R Z964 u84 84),Z2225,(R (R Z3076 u28 28) u58 58),Z3967⟩⟩,⟨⟨⟨Z178,Z4135,Z178,Z178⟩,(R u32 Z1554 32),Z2414,Z3432⟩,⟨(R Z491 u90 90),Z1829,Z2630,Z3713⟩,⟨(R u71 Z742 71),(R Z2060 u120 120),(R u57 Z2925 57),Z3886⟩,⟨(R u7 Z1146 7),Z2242,Z3105,Z4040⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4161,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1598,(R Z2456 u64 64),Z3515⟩,⟨Z545,Z1868,(R u20 Z2657 20),Z3761⟩,⟨(R u32 Z777 32),(R Z2138 u58 58),(R u121 Z2941 121),Z3921⟩,⟨(R u57 Z1250 57),Z2265,(R u62 (R (R (R Z3183 u30 30) u54 54) u58 58) 62),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4101,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1372,(R u62 Z2339 62),Z3296⟩,⟨(R u1 Z395 1),Z1727,(R u57 Z2503 57),Z3614⟩,⟨Z596,(R u101 Z1932 101),Z2748,Z3828⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z2195,(R u121 Z3027 121),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4119,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1470 u30 30),Z2373,Z3351⟩,⟨(R u26 Z457 26),Z1765,Z2589,Z3660⟩,⟨Z699,(R u56 Z2023 56),(R Z2855 u120 120),Z3874⟩,⟨(R (R (R u20 Z995 20) u24 24) u28 28),Z2229,Z3091,Z3971⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4141,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u32 Z1558 32),Z2424,Z3437⟩,⟨Z503,Z1842,Z2644,Z3719⟩,⟨(R u71 Z749 71),(R u57 Z2070 57),(R (R u57 Z2929 57) u58 58),Z3898⟩,⟨(R u71 Z1171 71),Z2252,(R u62 (R u57 Z3112 57) 62),Z4044⟩⟩,⟨⟨(R u71 Z330 71),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2461 u64 64),Z3531⟩,⟨Z559,(R u37 (R Z1888 u5 5) 37),(R u20 Z2662 20),Z3775⟩,⟨Z788,(R Z2143 u58 58),(R u121 Z2945 121),Z3925⟩,⟨(R u121 Z1277 121),Z2269,(R Z3232 u64 64),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R u101 Z2307 101),Z3239⟩,⟨(R u7 Z335 7),(R u37 (R u1 Z1666 1) 37),Z2475,Z3568⟩,⟨(R Z572 u28 28),(R u101 Z1895 101),(R u20 Z2667 20),Z3783⟩,⟨Z802,Z2163,(R u57 Z3000 57),Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4106,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1388,(R u62 Z2345 62),Z3318⟩,⟨(R u65 Z424 65),Z1751,(R u121 Z2529 121),Z3619⟩,⟨Z631,(R u101 Z1939 101),(R u56 Z2807 56),Z3854⟩,⟨(R u20 Z924 20),Z2218,(R u121 Z3038 121),Z3954⟩⟩,⟨⟨⟨Z141,Z4126,Z141,Z141⟩,Z1495,Z2389,Z3385⟩,⟨Z470,Z1813,Z2613,Z3668⟩,⟨(R u7 Z710 7),(R u56 Z2031 56),(R (R u56 (R (R Z2885 u24 24) u54 54) 56) u64 64),Z3879⟩,⟨(R (R Z1072 u69 69) u86 86),Z2235,Z3098,Z3977⟩⟩,⟨⟨⟨Z288,Z4148,Z288,Z288⟩,Z1579,Z2436,Z3501⟩,⟨Z525,Z1850,Z2649,Z3746⟩,⟨(R u32 Z764 32),(R u121 Z2100 121),(R u121 Z2934 121),Z3912⟩,⟨(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),Z2258,(R u121 Z3143 121),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1358,(R u101 Z2317 101),Z3247⟩,⟨(R u7 Z343 7),(R u101 (R u65 Z1692 65) 101),Z2486,Z3574⟩,⟨Z583,(R u101 Z1901 101),Z2687,Z3789⟩,⟨(R u65 Z843 65),Z2167,(R u57 Z3010 57),Z3938⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4111,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1392,Z2351,Z3324⟩,⟨Z440,Z1755,(R (R (R Z2563 u18 18) u54 54) u58 58),Z3645⟩,⟨Z641,(R u37 (R u7 Z1973 7) 37),(R u56 Z2815 56),Z3861⟩,⟨Z956,Z2222,Z3052,Z3963⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4132,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1499,Z2406,Z3424⟩,⟨Z481,Z1819,Z2619,Z3708⟩,⟨(R u7 Z725 7),Z2052,(R u57 Z2922 57),Z3883⟩,⟨Z1129,Z2239,Z3102,Z4037⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4155,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1594,Z2446,Z3510⟩,⟨Z538,Z1860,(R u56 Z2653 56),Z3758⟩,⟨(R u32 Z774 32),Z2117,(R u121 Z2938 121),Z3918⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2262,(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨Z35,Z4094,Z35,Z35⟩,(R Z1365 u28 28),Z2330,Z3261⟩,⟨(R u71 Z369 71),Z1712,(R u57 Z2493 57),Z3579⟩,⟨Z593,(R u37 Z1909 37),(R u101 Z2736 101),Z3824⟩,⟨(R u65 Z853 65),Z2191,(R u57 Z3014 57),Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1442 u84 84) u90 90) u96 96),Z2366,Z3335⟩,⟨(R u26 Z454 26),Z1760,Z2579,Z3654⟩,⟨Z681,(R u101 (R u71 Z1999 71) 101),Z2843,Z3866⟩,⟨(R Z966 u84 84),Z2226,(R (R (R Z3078 u28 28) u58 58) u64 64),Z3968⟩⟩,⟨⟨⟨Z180,Z4137,Z180,Z180⟩,(R u32 Z1555 32),Z2415,Z3433⟩,⟨Z493,Z1830,Z2641,Z3715⟩,⟨(R u71 Z745 71),(R Z2061 u120 120),(R u57 Z2926 57),Z3895⟩,⟨(R u7 Z1149 7),Z2243,(R u62 (R u57 Z3106 57) 62),Z4041⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4166,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1600 u96 96),(R Z2458 u64 64),Z3527⟩,⟨Z546,Z1869,(R u56 Z2658 56),Z3762⟩,⟨(R u32 Z778 32),(R Z2140 u58 58),(R u121 Z2942 121),Z3922⟩,⟨(R u57 Z1251 57),Z2266,(R (R u62 (R (R (R Z3184 u30 30) u54 54) u58 58) 62) u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4102,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1373,Z2340,(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨(R u1 Z401 1),Z1729,(R u121 Z2516 121),Z3615⟩,⟨Z597,(R u101 Z1933 101),(R (R (R Z2801 u86 86) u120 120) u126 126),Z3829⟩,⟨Z917,Z2196,(R u121 Z3028 121),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4120,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1474,(R Z2376 u126 126),Z3353⟩,⟨(R u26 Z459 26),Z1773,Z2591,Z3661⟩,⟨Z700,(R u56 Z2025 56),(R Z2856 u120 120),Z3875⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u24 24) u28 28),Z2230,Z3094,Z3972⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4142,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u32 Z1559 32),Z2427,Z3439⟩,⟨Z512,Z1843,Z2645,Z3721⟩,⟨(R u71 Z751 71),(R u57 Z2074 57),(R u121 Z2930 121),Z3905⟩,⟨(R u71 Z1172 71),Z2253,(R u57 Z3116 57),Z4045⟩⟩,⟨⟨(R u71 Z331 71),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),Z2462,Z3534⟩,⟨(R Z567 u28 28),(R u101 Z1889 101),(R u20 Z2663 20),Z3776⟩,⟨Z791,Z2145,(R u121 Z2974 121),Z3926⟩,⟨(R u121 Z1279 121),Z2271,(R Z3233 u64 64),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R u26 (R Z1313 u18 18) 26) u30 30) u58 58),(R u101 Z2310 101),Z3240⟩,⟨(R u7 Z336 7),(R u37 (R u1 Z1672 1) 37),Z2482,Z3569⟩,⟨Z574,(R u101 Z1896 101),Z2675,Z3784⟩,⟨(R Z808 u96 96),Z2164,(R u57 Z3001 57),Z3933⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4107,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1389,(R u62 Z2346 62),Z3319⟩,⟨(R u65 Z427 65),Z1752,(R u121 Z2532 121),Z3620⟩,⟨Z632,Z1958,(R u56 Z2808 56),Z3858⟩,⟨(R u20 Z926 20),Z2219,(R u121 Z3039 121),Z3955⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4127,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1496,Z2392,Z3386⟩,⟨Z473,Z1814,Z2615,Z3670⟩,⟨(R u7 Z713 7),Z2033,(R u57 Z2919 57),Z3880⟩,⟨(R (R (R (R u22 (R Z1098 u18 18) 22) u24 24) u30 30) u54 54),Z2236,Z3099,Z3979⟩⟩,⟨⟨⟨Z291,Z4150,Z291,Z291⟩,Z1590,Z2437,Z3505⟩,⟨Z526,Z1854,Z2650,Z3752⟩,⟨(R u32 Z768 32),(R u121 Z2102 121),(R u121 Z2935 121),Z3913⟩,⟨Z1235,Z2259,(R u121 Z3144 121),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4091,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1360,(R u101 Z2320 101),Z3258⟩,⟨(R u71 Z364 71),(R u101 (R u65 Z1698 65) 101),Z2487,Z3575⟩,⟨Z584,(R u101 (R Z1904 u69 69) 101),(R (R Z2696 u84 84) u120 120),Z3791⟩,⟨(R u65 Z845 65),Z2168,(R u57 Z3011 57),Z3939⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1393,Z2356,Z3325⟩,⟨Z444,Z1756,(R (R Z2565 u18 18) u58 58),Z3651⟩,⟨(R Z647 u69 69),(R u37 (R u7 Z1974 7) 37),Z2817,Z3862⟩,⟨Z958,Z2223,(R (R (R Z3074 u28 28) u58 58) u64 64),Z3964⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4133,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126),Z2409,Z3425⟩,⟨Z484,Z1824,Z2626,Z3710⟩,⟨(R u71 Z739 71),Z2055,(R u57 Z2923 57),Z3884⟩,⟨(R u7 Z1141 7),Z2240,Z3103,Z4038⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4157,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1595,Z2448,Z3512⟩,⟨Z540,Z1865,(R u56 (R u20 Z2654 20) 56),Z3759⟩,⟨(R u32 Z775 32),Z2119,(R u121 Z2939 121),Z3919⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2263,(R (R u62 (R (R (R Z3180 u30 30) u54 54) u58 58) 62) u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4097,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1366 u28 28),(R u62 Z2332 62),Z3262⟩,⟨Z386,Z1723,(R u57 Z2497 57),Z3589⟩,⟨Z594,(R u37 Z1910 37),(R u101 Z2738 101),Z3826⟩,⟨(R u65 Z854 65),Z2193,(R u57 Z3015 57),Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4117,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1446 u84 84) u90 90) u96 96),Z2368,Z3337⟩,⟨Z455,Z1761,Z2583,Z3656⟩,⟨Z688,(R u101 (R u71 Z2000 71) 101),Z2847,Z3868⟩,⟨(R (R (R u20 (R Z991 u18 18) 20) u24 24) u28 28),Z2227,Z3089,Z3969⟩⟩,⟨⟨⟨Z182,Z4139,Z182,Z182⟩,(R u32 Z1556 32),Z2418,Z3434⟩,⟨Z496,Z1839,Z2642,Z3716⟩,⟨(R u71 Z746 71),Z2064,(R u57 Z2927 57),Z3896⟩,⟨(R u71 Z1167 71),Z2250,(R u62 (R u57 Z3110 57) 62),Z4042⟩⟩,⟨⟨(R u71 Z327 71),(R Z1603 u96 96),(R Z2459 u64 64),Z3528⟩,⟨Z547,Z1870,(R u56 Z2659 56),Z3763⟩,⟨Z780,(R Z2141 u58 58),(R u121 Z2943 121),Z3923⟩,⟨(R u121 Z1274 121),Z2267,Z3211,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1374,(R u62 Z2341 62),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨(R u65 Z415 65),Z1737,(R u121 Z2519 121),Z3616⟩,⟨Z598,(R u101 Z1934 101),(R (R (R Z2803 u86 86) u120 120) u126 126),Z3830⟩,⟨(R u20 Z919 20),Z2203,(R u121 Z3029 121),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4121,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1479,Z2382,Z3372⟩,⟨(R u26 Z460 26),Z1787,Z2592,Z3663⟩,⟨Z704,(R u56 Z2028 56),(R (R u56 (R (R Z2881 u24 24) u54 54) 56) u64 64),Z3876⟩,⟨Z1060,Z2232,Z3095,Z3973⟩⟩,⟨⟨⟨Z247,Z4144,Z247,Z247⟩,(R u32 Z1560 32),Z2430,Z3469⟩,⟨Z514,Z1844,Z2646,Z3722⟩,⟨Z754,(R u57 Z2076 57),(R u121 Z2931 121),Z3906⟩,⟨(R u71 Z1174 71),Z2254,(R u57 Z3117 57),Z4047⟩⟩,⟨⟨(R u71 Z332 71),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),Z2463,Z3563⟩,⟨(R Z569 u28 28),(R u101 Z1890 101),(R u56 Z2664 56),Z3778⟩,⟨Z795,Z2147,(R u121 Z2975 121),Z3927⟩,⟨(R u121 Z1280 121),Z2276,(R Z3234 u64 64),Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
