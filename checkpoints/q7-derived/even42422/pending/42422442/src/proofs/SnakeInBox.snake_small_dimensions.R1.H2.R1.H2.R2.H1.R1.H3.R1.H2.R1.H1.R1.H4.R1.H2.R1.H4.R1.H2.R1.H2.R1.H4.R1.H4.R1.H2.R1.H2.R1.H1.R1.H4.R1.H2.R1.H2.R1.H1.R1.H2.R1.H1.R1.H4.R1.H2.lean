import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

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
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s37659 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211639) (lf 140749837828152) (lf 57349)) (node (lf 1400875) (lf 819738699360550936) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 1144030862041055296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900154029) (lf 1153049057083326472) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2751668233) (lf 918823944650850332) (lf 9076843028238220197958) (lf 2751668233)) (node (lf 1450158) (lf 8264961085922410414108) (lf 1450158) (lf 1450158)) (node (lf 14295916741) (lf 1130534358420930582) (lf 14295916741) (lf 14295916741)) (node (lf 17114783975) (lf 1071953477867782158) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295670931) (lf 918841538447507508) (lf 14295670931) (lf 14295670931)) (node (lf 31339772813337) (lf 1008922871206674472) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 1130537659237564472) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 108863462883360) (lf 3260681) (lf 3260681))) (node (node (lf 14899396750) (lf 1008918479804039244) (lf 14899396750) (lf 14899396750)) (node (lf 11806208975238779568160) (lf 8265042160611307880494) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693605) (lf 114358336356360) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 7231952429390097743908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3408255) (lf 134154378674292) (lf 1335435)) (node (lf 11068532865973856059404) (lf 7822338305145354944536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12249052438445024641036) (lf 9371954907919625748556) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 69826438324271) (lf 114358604791820) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11476787339) (lf 94568939094056) (lf 1153056760375722092) (lf 11476787339)) (node (lf 11363464596172608782372) (lf 9371864809538799108124) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 135804116164759) (lf 127550328406043) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443580601) (lf 140747554947094) (lf 16443580601) (lf 16443580601))) (node (node (lf 954862087519273092) (lf 900819985864613942) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 499739) (lf 7896017206044386557996) (lf 499739) (lf 499739)) (node (lf 8523620447) (lf 1130538759688732742) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 114362363183136) (lf 3391773) (lf 3391773))) (node (node (lf 1351843) (lf 1144037459110920259) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 918833285130879028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1153011673687425032) (lf 7449944167) (lf 7449944167)) (node (lf 3408207) (lf 1098992669294493732) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1155205) (lf 819738699561877528) (lf 8560181064089500958776) (lf 1155205)) (node (lf 8707709976289488486540) (lf 963856087935942684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 1130512367248523272) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986913395) (lf 140749300662284) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552966797) (lf 117660831105064) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 900815587817930792) (lf 1499191) (lf 1499191)) (node (lf 6510256201) (lf 1130534359360454692) (lf 6510256201) (lf 6510256201)) (node (lf 1711431637323710524) (lf 8781478923887937257494) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14429642899) (lf 112161125400640) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 7822320301741961707564) (lf 2056363) (lf 2056363)) (node (lf 140752589668572) (lf 1130537662727225452) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375405) (lf 135253889826848) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682161262724) (lf 819738698689347608) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6912811079) (lf 9371954894725486215220) (lf 6912811079) (lf 6912811079)) (node (lf 16577781959) (lf 1062946278210371592) (lf 16577781959) (lf 16577781959)) (node (lf 3490139) (lf 1098975077242667046) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4765048839) (lf 1143997876692082712) (lf 1153030369411907652) (lf 4765048839)) (node (lf 105015240155279) (lf 7379481341585722294300) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027423944) (lf 1130493675953225742) (lf 14027423944) (lf 14027423944)) (node (lf 16443662517) (lf 738668406630514702) (lf 16443662517) (lf 16443662517))) (node (node (lf 2214699017) (lf 1144008874291871788) (lf 2214699017) (lf 2214699017)) (node (lf 101717107859607) (lf 109955995140136) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955020955674) (lf 138001998282822) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9408965512754617893054) (lf 1062939679260966944) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10268893321) (lf 954873077803057187) (lf 10268893321) (lf 10268893321)) (node (lf 103915929829532) (lf 7896017207143898185774) (lf 103915929829532) (lf 103915929829532)) (node (lf 1990887) (lf 675614713043927048) (lf 1990887) (lf 1990887)) (node (lf 3178809) (lf 7305658340891777351716) (lf 3178809) (lf 3178809))) (node (node (lf 1035927981061849222) (lf 9371720692151699734552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 8265096208204882935862) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 8781532959386884407304) (lf 15906726059) (lf 15906726059)) (node (lf 3309929) (lf 9002902911963730853926) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548871) (lf 3449251) (lf 1062957276011003972) (lf 548871)) (node (lf 11611234443) (lf 8264961083723387158552) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 7822338331533634011208) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1067481769849749676) (lf 1153052355618258952) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 110511187370119) (lf 954848888547205148) (lf 1062977069367787624) (lf 110511187370119)) (node (lf 7717969971) (lf 954848888547180572) (lf 7717969971) (lf 7717969971)) (node (lf 16443416773) (lf 90162369658907) (lf 16443416773) (lf 16443416773)) (node (lf 16577781943) (lf 1153022669206519822) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147957893) (lf 963877534721294388) (lf 12147957893) (lf 12147957893)) (node (lf 35737953542185) (lf 1144037459110920232) (lf 35737953542185) (lf 35737953542185)) (node (lf 761933) (lf 138002669535300) (lf 761933) (lf 761933)) (node (lf 3375377) (lf 130853695766560) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 963886874261880899) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 9371864819434403758126) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1107960283042938888) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 9002839860469435924516) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 1099005864239333480) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 8265096191712208519192) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 9371954913417183887446) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 140746883858444) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1946263557) (lf 100066497314856) (lf 1946263557) (lf 1946263557)) (node (lf 101716973740197) (lf 8265105201110486532124) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951430) (lf 138005084799008) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134904) (lf 936838892513165334) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 84023517546404981246148614) (lf 954870335600754742) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 7527091331768779194412) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 138004682899566) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 1107993268392067104) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 6420169582758764707864) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1144013269854847028) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927751) (lf 7305658325498614562824) (lf 7449927751) (lf 7449927751)) (node (lf 3424597) (lf 9076843009546522525732) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1613957) (lf 900803493190197272) (lf 140751448506424) (lf 1613957)) (node (lf 34637770711055) (lf 6641602571436743295004) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 1130534357481406472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880275) (lf 9076680866765797359628) (lf 16577880275) (lf 16577880275))) (node (node (lf 918828892453707914) (lf 139646432993320) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424767508519) (lf 98960341893160) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054145634376) (lf 138000521805862) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1720444884563509310) (lf 1153029266813255702) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7896026202252887867526) (lf 116553870237760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 7822338316140471222316) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 1130537662861443182) (lf 843877) (lf 843877)) (node (lf 3522861) (lf 140753058463776) (lf 3522861) (lf 3522861))) (node (node (lf 56628540153895) (lf 963853888912687128) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007083520135) (lf 963870381587300406) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 140749300629512) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 7305739406784581795878) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 774708756574732316) (lf 8707908145663846449220) (lf 13355786375)) (node (lf 131403384971407) (lf 8264925057125391384604) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1130531059349127182) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 891790796242812942) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10109185075051814371347) (lf 954858784151855150) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 135801968418967) (lf 123151745286184) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056413) (lf 130853695766555) (lf 2056413) (lf 2056413)) (node (lf 3195139) (lf 96768163627040) (lf 3195139) (lf 3195139))) (node (node (lf 101165338640520) (lf 963880277192015939) (lf 101165338640520) (lf 101165338640520)) (node (lf 8523358271) (lf 7527091332868290822190) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 7231799291609604079624) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 9002758795676143108132) (lf 3391803) (lf 3391803))) (node (node (lf 57727112241189) (lf 7379481339386699038744) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028745) (lf 9371954895824997842998) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 8560181037701221892104) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 9076843010646034153510) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1044943977013116998) (lf 1204357)) (node (lf 8633859947400709554314) (lf 954846689523925016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 614411) (lf 8265096218100487585864) (lf 614411) (lf 614411)) (node (lf 1957999) (lf 8707502790911056789516) (lf 1957999) (lf 1957999))) (node (node (lf 109960357789828) (lf 963877533110681628) (lf 140753461969006) (lf 109960357789828)) (node (lf 12282388627) (lf 7527172387765978988572) (lf 12282388627) (lf 12282388627)) (node (lf 6376054855) (lf 16845766688) (lf 6376054855) (lf 6376054855)) (node (lf 17249001717) (lf 9076861011850404134926) (lf 17249001717) (lf 17249001717))) (node (node (lf 14295474309) (lf 1008913530995081268) (lf 14295474309) (lf 14295474309)) (node (lf 11511025036863824265240) (lf 7822203208151649861676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101305037) (lf 1130537660042870852) (lf 15101305037) (lf 15101305037)) (node (lf 3522833) (lf 891813885987192864) (lf 3522833) (lf 3522833))) (node (node (lf 6509830173) (lf 1144030862041055299) (lf 6509830173) (lf 6509830173)) (node (lf 1614019) (lf 9371909855430677545006) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 6789140484234552836104) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 8707745998485074772004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 89620398538776) (lf 1108015262517346412) (lf 4630585349)) (node (lf 130304812916909) (lf 9371954879332323426328) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 1130485978969063432) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663150) (lf 792724803277864972) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5167751181) (lf 109955995164712) (lf 5167751181) (lf 5167751181)) (node (lf 16443154611) (lf 810742494416699432) (lf 16443154611) (lf 16443154611)) (node (lf 1108007568553853078) (lf 17181925408) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089211) (lf 7305658333195195957270) (lf 2089211) (lf 2089211))) (node (node (lf 100615582834835) (lf 1144014371850010678) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548467) (lf 9371765739143089799212) (lf 1548467) (lf 1548467)) (node (lf 1827031) (lf 17181925584) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 1062958370958917664) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 7379400274593406222360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311429) (lf 9371846808334429126708) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 9002758780282980319240) (lf 6912794663) (lf 6912794663)) (node (lf 3178841) (lf 1153055656032239652) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1543577607) (lf 918841536568459288) (lf 1153052358839484472) (lf 1543577607)) (node (lf 11142328842320922066958) (lf 7527046286976412385308) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449665551) (lf 137998104789004) (lf 7449665551) (lf 7449665551)) (node (lf 2007157) (lf 140751448145932) (lf 2007157) (lf 2007157))) (node (node (lf 385039) (lf 94568939257900) (lf 385039) (lf 385039)) (node (lf 93694038668630720082395158) (lf 963869282075574312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549291054011318296) (lf 138002669289510) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 141304358953183) (lf 1153051257046138902) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 31337759301641) (lf 117660831105088) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 7896161321232462676012) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 140754334679156) (lf 942183) (lf 942183)) (node (lf 3506479) (lf 1099009158747635744) (lf 3506479) (lf 3506479))) (node (node (lf 88859811084653856798556166) (lf 6641602569237720039448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 7822320307239519846454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 8707691939896383438856) (lf 15638257865) (lf 15638257865)) (node (lf 3539297) (lf 9002839861568947552294) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 819744752848519196) (lf 1153051260133146692) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 7822230220953321111580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309199059) (lf 1130494776001740822) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086116386390102) (lf 1071934784021987342) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12013723795) (lf 819754099167117364) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 963880277192015912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 17181311003) (lf 1728715) (lf 1728715)) (node (lf 3416479) (lf 114360349671456) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020239958042) (lf 1144024264971190339) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292335) (lf 9371765740242601426990) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 8781325793804024987656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 891809494249029668) (lf 3350935) (lf 3350935))) (node (node (lf 31338833158153) (lf 9371729699350954491928) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 1008916274136809536) (lf 128107132035271) (lf 128107132035271)) (node (lf 893029) (lf 9076689871766028861448) (lf 893029) (lf 893029)) (node (lf 3482023) (lf 1153055656166457382) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 140750777352262) (lf 1204359)) (node (lf 59926403915789) (lf 7822320290746845429784) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 8265096220299510841420) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909415) (lf 747674506507845644) (lf 909415) (lf 909415))) (node (node (lf 1138699) (lf 1008913529384468508) (lf 9076870070726705397868) (lf 1138699)) (node (lf 31339638579237) (lf 9371846795140289593372) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 108856349032475) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001657) (lf 891795194289324054) (lf 17249001657) (lf 17249001657))) (node (node (lf 954848893111255172) (lf 100066497396790) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416622745) (lf 810742495222071340) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 1130531063107223622) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 1071957873766367264) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293657) (lf 1144031964036055126) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 7896026217641687826484) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813)) (node (lf 3457357) (lf 1153030367264423972) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 783715955561054232) (lf 140753864360052) (lf 9463472261)) (node (lf 130304812884109) (lf 85766202261532) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960662733) (lf 1130494775062216712) (lf 130306960662733) (lf 130306960662733)) (node (lf 202317522370664) (lf 114361021595660) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 112711552835723) (lf 116559171977256) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 954857684640038952) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167513) (lf 1130511269615927332) (lf 5839167513) (lf 5839167513)) (node (lf 208914994790492) (lf 114361021677590) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 100615582834823) (lf 109962102112320) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 963864884029161516) (lf 1564843) (lf 1564843)) (node (lf 141302345490641) (lf 1130538761970434152) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260711) (lf 127557308317728) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565637) (lf 9371648634557661675544) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 9371864822732938641460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 882802293115224072) (lf 15638257831) (lf 15638257831)) (node (lf 3342681) (lf 114361021808678) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2617368583) (lf 1008889885857701912) (lf 8707755023276515573828) (lf 2617368583)) (node (lf 97318524510351) (lf 9371720694350722990108) (lf 97318524510351) (lf 97318524510351)) (node (lf 1504262754990112782) (lf 138002669076492) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 7852564533) (lf 9076897039547911536652) (lf 7852564533) (lf 7852564533))) (node (node (lf 95667109314694) (lf 1008900880973791267) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957911) (lf 918834384642424872) (lf 101717107957911) (lf 101717107957911)) (node (lf 778315) (lf 1130538757541249062) (lf 778315) (lf 778315)) (node (lf 9445881521099734106334) (lf 882795691481792544) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2214797321) (lf 139648916504640) (lf 2214797321) (lf 2214797321)) (node (lf 499741) (lf 9371909854331165917228) (lf 499741) (lf 499741)) (node (lf 1990885) (lf 8781280757807751200776) (lf 1990885) (lf 1990885)) (node (lf 3522869) (lf 140753998102560) (lf 3522869) (lf 3522869))) (node (node (lf 127005875364007) (lf 7527046284777389129752) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 7822338321638029361206) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 7305793433487435923464) (lf 7315742763) (lf 7315742763)) (node (lf 3342691) (lf 1153029267886997542) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1677795335) (lf 85766403784732) (lf 1062963874557165638) (lf 1677795335)) (node (lf 11879694508) (lf 819740898383806492) (lf 11879694508) (lf 11879694508)) (node (lf 1744981) (lf 1130512368188047382) (lf 1744981) (lf 1744981)) (node (lf 13798732086115580952630) (lf 1153011674090078222) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 12147957907) (lf 107214463828020) (lf 12147957907) (lf 12147957907)) (node (lf 9076653868811560468630) (lf 963882476215304232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 138002669436984) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 1107976775717404704) (lf 3547567) (lf 3547567))) (node (node (lf 120958896808076) (lf 963882476215304259) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114325167) (lf 963865983540789294) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 96766150311944) (lf 7047258181) (lf 7047258181)) (node (lf 3473729) (lf 1071953479344177188) (lf 3473729) (lf 3473729))) (node (node (lf 10920724715757726105608) (lf 7822230218754297856024) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912455598217) (lf 1008918473160097856) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 140751448113160) (lf 7315497005) (lf 7315497005)) (node (lf 3195253) (lf 1044936280431722552) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 155653) (lf 3277175) (lf 891820490170613828) (lf 155653)) (node (lf 3154485291) (lf 7379517368183718068248) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 1008923970718318656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307497500845) (lf 9003074032256896827400) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 4899151881) (lf 918820090991370268) (lf 9076861042636729712710) (lf 4899151881)) (node (lf 1450156) (lf 9371765730346996776988) (lf 1450156) (lf 1450156)) (node (lf 16443416787) (lf 1130537656955863062) (lf 16443416787) (lf 16443416787)) (node (lf 17114783959) (lf 1107982274886811662) (lf 17114783959) (lf 17114783959))) (node (node (lf 10537345157) (lf 954862082686738484) (lf 10537345157) (lf 10537345157)) (node (lf 35737953558569) (lf 1144030862041055272) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 1130538758749208632) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 13960085536) (lf 3293449) (lf 3293449))) (node (node (lf 14899724438) (lf 1144026466477916236) (lf 14899724438) (lf 14899724438)) (node (lf 1441187619047702560) (lf 9371846805035894243374) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7852564549) (lf 1044909887320227848) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 7305739405685070168100) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3441023) (lf 135253890302070) (lf 1597579)) (node (lf 11068532865973856010252) (lf 7896125281440327368728) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124496039062568972) (lf 8265105231896812109908) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 1062926485121400844) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 95668450738216) (lf 1153055660998295662) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 7896161312436369653788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 138004279394336) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248886969) (lf 6125057705276382412822) (lf 17248886969) (lf 17248886969))) (node (node (lf 1237015) (lf 918834384642531382) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 8264952087519248678956) (lf 516147) (lf 516147)) (node (lf 778327) (lf 140754334302278) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 1044942872669356064) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 1144037463741677664) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 954862082686713908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 792724803009429512) (lf 7986815079) (lf 7986815079)) (node (lf 3457359) (lf 1107999868549251108) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074117765) (lf 89620398735384) (lf 9002902921859335503928) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1008892084880736284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 138002669043720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986896979) (lf 7305739392490930634764) (lf 7986896979) (lf 7986896979))) (node (node (lf 774704907278172292) (lf 123156241842216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772796967) (lf 918829986595848232) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510256153) (lf 1130537657895387172) (lf 6510256153) (lf 6510256153)) (node (lf 2089087) (lf 1153022669743390742) (lf 2089087) (lf 2089087))) (node (node (lf 12282159239) (lf 112155286855744) (lf 12282159239) (lf 12282159239)) (node (lf 1126004373065187498) (lf 7896107278036934131756) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1153045214564942032) (lf 1130538762238869612) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391789) (lf 17181573152) (lf 3391789) (lf 3391789))) (node (node (lf 8412526040113556504708) (lf 83567179005976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 900819985864589366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1071953477465128968) (lf 16577781927) (lf 16577781927)) (node (lf 3539291) (lf 1107982276497424422) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9597689991) (lf 1144021517937393688) (lf 1044949475913433156) (lf 9597689991)) (node (lf 131404458762415) (lf 7527055294175667142684) (lf 131404458762415) (lf 131404458762415)) (node (lf 15034097868) (lf 1130504671069667342) (lf 15034097868) (lf 15034097868)) (node (lf 16443547861) (lf 747675606019473422) (lf 16443547861) (lf 16443547861))) (node (node (lf 149535728975884) (lf 1144021519279570988) (lf 149535728975884) (lf 149535728975884)) (node (lf 135802102669479) (lf 112155286831144) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 16846028976) (lf 1827037) (lf 1827037)) (node (lf 17249067233) (lf 1071946878649925664) (lf 17249067233) (lf 17249067233))) (node (node (lf 12416393367) (lf 954873077803057219) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 8264952088618760306734) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 6051207670890045292552) (lf 1892547) (lf 1892547)) (node (lf 3211577) (lf 936839992964333604) (lf 3211577) (lf 3211577))) (node (node (lf 8486322024707295297670) (lf 6641611576436974796824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 9371900852629469298742) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 9076680864566774104072) (lf 16040943819) (lf 16040943819)) (node (lf 3342697) (lf 1153030367398641702) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 1071964475265761348) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 9371765728147973521432) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 8265060189303468556360) (lf 1663051) (lf 1663051)) (node (lf 130307833036972) (lf 9076897037348888281096) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 110511187370117) (lf 954870333855924252) (lf 1099008065410072684) (lf 110511187370117)) (node (lf 12282405043) (lf 963856087936139292) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 137999715434528) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 7305793436785970806798) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295441541) (lf 1008905279020367907) (lf 14295441541) (lf 14295441541)) (node (lf 35737953542169) (lf 6641611587432091074604) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 1130531062973005892) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 134152230699040) (lf 3408145) (lf 3408145))) (node (node (lf 35736342732825) (lf 963886881576763476) (lf 35736342732825) (lf 35736342732825)) (node (lf 581699) (lf 8265096203806836424750) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 140746615422984) (lf 16443580645) (lf 16443580645)) (node (lf 3162439) (lf 1153022670682914852) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 734172511369134104) (lf 140753059053672) (lf 1089541)) (node (lf 97318390243469) (lf 9371900836136794882072) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 137998775836694) (lf 130306155323595) (lf 130306155323595)) (node (lf 139654017663206) (lf 792723703766220812) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3020005381) (lf 10939269160) (lf 3020005381) (lf 3020005381)) (node (lf 12416622771) (lf 9371909845535072895004) (lf 12416622771) (lf 12416622771)) (node (lf 999917328870719638) (lf 135247849324571) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135256306679992) (lf 8560027923010472411158) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10256777044238889312262) (lf 1008906383028650038) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 352283) (lf 7822239236948668891180) (lf 352283) (lf 352283)) (node (lf 17114603743) (lf 138005085552756) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 140750642249760) (lf 3178789) (lf 3178789))) (node (node (lf 29140078370853) (lf 6641530511643681980440) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571875973) (lf 7822320306140008218676) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 936839991085285384) (lf 7449927719) (lf 7449927719)) (node (lf 3539285) (lf 9076861023945032040484) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 900827138058944536) (lf 8707908139066776682552) (lf 13221798021)) (node (lf 61026049777679) (lf 6715389547731715719196) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 1130537656016338952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1153029266142167052) (lf 16577880243) (lf 16577880243))) (node (node (lf 7527046286980775231620) (lf 139651063988264) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508503) (lf 900818886352863272) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054145634328) (lf 1130504672680280102) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1720444884026638398) (lf 8560181045397803286550) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1253401) (lf 116561319460928) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 7896125292435443646508) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 1130538762373087342) (lf 942181) (lf 942181)) (node (lf 3359023) (lf 1071986461069115424) (lf 3359023) (lf 3359023))) (node (node (lf 56628540203047) (lf 1008889885857480728) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789314) (lf 1008906378532094006) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274537) (lf 7231952413996934955016) (lf 7047274537) (lf 7047274537)) (node (lf 3473761) (lf 936849888703348774) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134610055) (lf 878297595318222876) (lf 1153049061109858372) (lf 10134610055)) (node (lf 131403384938639) (lf 9371729701549977747484) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 140754333843470) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 114358739009550) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237139) (lf 1008901980485607470) (lf 1237139) (lf 1237139)) (node (lf 105015642742935) (lf 139646432968744) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 138004682637422) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 828753594659684384) (lf 3219847) (lf 3219847))) (node (node (lf 237595) (lf 963880284506996808) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 7822239238048180518958) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 7305586267904576503816) (lf 1925283) (lf 1925283)) (node (lf 3473723) (lf 1153012775078117412) (lf 3473723) (lf 3473723))) (node (node (lf 31338833174537) (lf 7527055291976643887128) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 918844280247222336) (lf 114912455614661) (lf 114912455614661)) (node (lf 893035) (lf 8707754990291166740488) (lf 893035) (lf 893035)) (node (lf 3375473) (lf 9076861025044543668262) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1062958375522631750) (lf 1335429)) (node (lf 1417261) (lf 963853888912883736) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 9371900862525073948744) (lf 15772262603) (lf 15772262603)) (node (lf 909419) (lf 8781289767206029213708) (lf 909419) (lf 909419))) (node (node (lf 900803497552822404) (lf 1008892084880695324) (lf 140753864622196) (lf 900803497552822404)) (node (lf 16308953267) (lf 7822320292945868685340) (lf 16308953267) (lf 16308953267)) (node (lf 7986667591) (lf 138001057775648) (lf 7986667591) (lf 7986667591)) (node (lf 16577896681) (lf 1153052356020912142) (lf 16577896681) (lf 16577896681))) (node (node (lf 14295670941) (lf 1144013272338382900) (lf 14295670941) (lf 14295670941)) (node (lf 101717107974297) (lf 7895990184446622285868) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 1130538759554515012) (lf 15101304989) (lf 15101304989)) (node (lf 3522835) (lf 114361557778464) (lf 3522835) (lf 3522835))) (node (node (lf 53330676293661) (lf 1144030866671910996) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630403) (lf 9371954891426951331886) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 7231862342004387381256) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 1153029267752779812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 107212584583192) (lf 140753327489132) (lf 2483134469)) (node (lf 130304007577741) (lf 774704900767809564) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 74768938393608) (lf 121510062301381) (lf 121510062301381)) (node (lf 139654017630382) (lf 7305658327697637818380) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 81000834017453136196747268) (lf 109964249595944) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103916265447589) (lf 94562295316520) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1130494776941264932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056435) (lf 8560036930209727168534) (lf 2056435) (lf 2056435))) (node (node (lf 10268893319) (lf 1144014369366499382) (lf 10268893319) (lf 10268893319)) (node (lf 1548459) (lf 900814488306450476) (lf 1548459) (lf 1548459)) (node (lf 2089183) (lf 1130533264412213352) (lf 2089183) (lf 2089183)) (node (lf 3326245) (lf 1071965570347876384) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044026257412) (lf 7526974227183351070744) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 7822338320538517733428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 9076545756577952743432) (lf 16040927463) (lf 16040927463)) (node (lf 3211609) (lf 828759099599945766) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2617319431) (lf 954846689523949592) (lf 1153055657374416952) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 7822194192156302082076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1504262754990112838) (lf 138000521592844) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 7852679253) (lf 9076861010750892507148) (lf 7852679253) (lf 7852679253))) (node (node (lf 3154239499) (lf 918828892922937388) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407855654) (lf 1008905279020367912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 1130531060959739942) (lf 778333) (lf 778333)) (node (lf 141304358953151) (lf 747687700647411744) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1677910025) (lf 123156241842240) (lf 1677910025) (lf 1677910025)) (node (lf 499765) (lf 8265096202707324796972) (lf 499765) (lf 499765)) (node (lf 106994141370981130044981282) (lf 140754334695542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522863) (lf 1108016358136594464) (lf 3522863) (lf 3522863))) (node (node (lf 88859811120682653817520134) (lf 6715389545532692463640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 7896107283534492270646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241481) (lf 8781478916191355863048) (lf 15638241481) (lf 15638241481)) (node (lf 3162467) (lf 1153022670817132582) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355901063) (lf 819740898585133084) (lf 1153052359644790852) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 7896017197248293535772) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 138000521674774) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086116386390070) (lf 1107963581577822222) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14161207443) (lf 878301994975412276) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1008916274136809512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 17181925552) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 1044926379994693664) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736280076) (lf 1144024269602144328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 900815587818078254) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1153003977105915912) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 114361021792292) (lf 3375425) (lf 3375425))) (node (node (lf 57728185999397) (lf 6715425574329711493144) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 1144024264971190336) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693613) (lf 1153030365385375752) (lf 7315693613) (lf 7315693613)) (node (lf 3539313) (lf 882806693846089784) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 127557308907624) (lf 1335431)) (node (lf 11068316684945203691532) (lf 7896107267041817853976) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 9371900864724097204300) (lf 1679437) (lf 1679437)) (node (lf 1040495) (lf 96766418747404) (lf 1040495) (lf 1040495))) (node (node (lf 9597722763) (lf 1144003926019784732) (lf 1153052362329145452) (lf 9597722763)) (node (lf 64324987412517) (lf 7822338307344378200092) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038389123694614) (lf 138001997414432) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577798329) (lf 114359275880470) (lf 16577798329) (lf 16577798329))) (node (node (lf 954862087519273106) (lf 100060054945846) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 101717040857240) (lf 7379508371979579588652) (lf 101717040857240) (lf 101717040857240)) (node (lf 1826911) (lf 1130533262130511942) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 1107986671322202144) (lf 3408153) (lf 3408153))) (node (node (lf 6510092321) (lf 1144031961552699459) (lf 6510092321) (lf 6510092321)) (node (lf 46734412161093) (lf 8264961099116549947444) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 8707601867903835865096) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 1044949473765949476) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122437) (lf 810737553325326360) (lf 140753998577782) (lf 1122437)) (node (lf 6936768500368374268044) (lf 900805692213231644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 138000521560072) (lf 130306155323533) (lf 130306155323533)) (node (lf 24696963180) (lf 1044931879969292300) (lf 24696963180) (lf 24696963180))) (node (node (lf 95118293049477) (lf 116561319460904) (lf 95118293049477) (lf 95118293049477)) (node (lf 16443187381) (lf 1008900880973791272) (lf 16443187381) (lf 16443187381)) (node (lf 6510272585) (lf 1130512369127571492) (lf 6510272585) (lf 6510272585)) (node (lf 208914994790460) (lf 1071953478404653078) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118207768879239) (lf 109955995164736) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056383) (lf 1008900880973955116) (lf 2056383) (lf 2056383)) (node (lf 141302345474257) (lf 140754334580840) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309863) (lf 129756331606048) (lf 3309863) (lf 3309863))) (node (node (lf 810742502000967812) (lf 774702701744554008) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 8265096207105371308084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 891809492369981448) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 1044931881714122790) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764852231) (lf 1008913529116033048) (lf 8781541999571487998020) (lf 4764852231)) (node (lf 105015240155303) (lf 6641611578635998052380) (lf 105015240155303) (lf 105015240155303)) (node (lf 1504262754990080014) (lf 1130531059214909452) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 7852433461) (lf 1153055654421626892) (lf 7852433461) (lf 7852433461))) (node (node (lf 1006739465) (lf 1008900885470511148) (lf 1006739465) (lf 1006739465)) (node (lf 135802102669491) (lf 963870381587218472) (lf 135802102669491) (lf 135802102669491)) (node (lf 778267) (lf 140754334040102) (lf 778267) (lf 778267)) (node (lf 9445881521099734106302) (lf 891802890870751264) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3825475609) (lf 139646432993344) (lf 3825475609) (lf 3825475609)) (node (lf 12685058221) (lf 9371954890327439704108) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 8707502788712033533960) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 792724804888477732) (lf 3359031) (lf 3359031))) (node (node (lf 819750800901554310) (lf 7822194189957278826520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 7896125297933001785398) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535279146) (lf 936856483759947784) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3178857) (lf 936857585284857894) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2751537159) (lf 107212853215260) (lf 8707908146763358076998) (lf 2751537159)) (node (lf 11879694508) (lf 7379517370382741323804) (lf 11879694508) (lf 11879694508)) (node (lf 64327135158341) (lf 138002669158422) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114783987) (lf 7305658328797149446158) (lf 17114783987) (lf 17114783987))) (node (node (lf 14295441555) (lf 900818892459933748) (lf 14295441555) (lf 14295441555)) (node (lf 1515577) (lf 1008918473160097832) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 1130531062167699512) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 140748628738080) (lf 3383707) (lf 3383707))) (node (node (lf 12819030159) (lf 963882483530252364) (lf 12819030159) (lf 12819030159)) (node (lf 2089151) (lf 1008901980485582894) (lf 2089151) (lf 2089151)) (node (lf 7047258149) (lf 828737101985218568) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 1098975077108449316) (lf 3506497) (lf 3506497))) (node (node (lf 10920940896786378440740) (lf 7896017195049270280216) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595131529) (lf 1144026463994478656) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693645) (lf 8707908112678497615880) (lf 7315693645) (lf 7315693645)) (node (lf 3277173) (lf 1062950678941237304) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 548869) (lf 3309943) (lf 114362364067908) (lf 548869)) (node (lf 7181033515) (lf 7527091320773662916632) (lf 7181033515) (lf 7181033515)) (node (lf 1044945627757707400) (lf 1144031961552699456) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307833233612) (lf 9076861008551869251592) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 4899282953) (lf 918841536836894748) (lf 1153051260267364422) (lf 4899282953)) (node (lf 1466419) (lf 900805692213428252) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 1130538756467507222) (lf 14832804037) (lf 14832804037)) (node (lf 17114783927) (lf 140749300678670) (lf 17114783927) (lf 17114783927))) (node (node (lf 12147990681) (lf 963869287243235380) (lf 12147990681) (lf 12147990681)) (node (lf 35737953558553) (lf 1008923970718318632) (lf 35737953558553) (lf 35737953558553)) (node (lf 761941) (lf 140754334187576) (lf 761941) (lf 761941)) (node (lf 3326217) (lf 127555160834080) (lf 3326217) (lf 3326217))) (node (node (lf 14899724430) (lf 1144026463994478659) (lf 14899724430) (lf 14899724430)) (node (lf 1441187619047669792) (lf 7896125293534955274286) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852564517) (lf 1062924286098145288) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 936849888569131044) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3473791) (lf 17181573296) (lf 1335443)) (node (lf 97318390292645) (lf 8265060162915189489688) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285601153036) (lf 9371909876321398472788) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8523735087) (lf 1098955282677235724) (lf 8523735087) (lf 8523735087))) (node (node (lf 909820592747806859) (lf 98966985670696) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11363716799950966136882) (lf 8265096193911231774748) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976533143) (lf 138004547862560) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999134952) (lf 792723704437309462) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 47832447000599) (lf 918841538581725238) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 9371756731943835041836) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 138004280246376) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 1062957271447273504) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 702645107438092312) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 963869282075672628) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274567) (lf 6789149491433807593480) (lf 7047274567) (lf 7047274567)) (node (lf 3490127) (lf 140751448342564) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221601413) (lf 83567380529176) (lf 1153030368606601272) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1144000075715117084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1130531058946473992) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13651122103080490516530) (lf 1153022669072302092) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 918820095354028164) (lf 123158389325864) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 34638441930791) (lf 1008901980485435432) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704851481) (lf 1130538757407031332) (lf 5704851481) (lf 5704851481)) (node (lf 1720444884563640414) (lf 7305793441184017317910) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14429642887) (lf 112163272884288) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 8265042159511796252716) (lf 1548349) (lf 1548349)) (node (lf 140752589668560) (lf 140753326931995) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440941) (lf 1071984262045827104) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 900803493189976088) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 918834384642506806) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 1098975075229401096) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 140749300875302) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 89620666974236) (lf 1062963874422947908) (lf 10134560903)) (node (lf 131403519221903) (lf 7822203199355556839452) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034097864) (lf 1130512367651176462) (lf 15034097864) (lf 15034097864)) (node (lf 16443547829) (lf 96766552965134) (lf 16443547829) (lf 16443547829))) (node (node (lf 149535728975880) (lf 95668450885678) (lf 149535728975880) (lf 149535728975880)) (node (lf 135802102669463) (lf 116553870213160) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 138004279984232) (lf 1810643) (lf 1810643)) (node (lf 17249059040) (lf 1107975676205760544) (lf 17249059040) (lf 17249059040))) (node (node (lf 101715094462601) (lf 954873085252239432) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592311) (lf 9371756733043346669614) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 6124994647185017716744) (lf 1892515) (lf 1892515)) (node (lf 3277113) (lf 8560036937906308562980) (lf 3277113) (lf 3277113))) (node (node (lf 31338833174565) (lf 6715398552731947221016) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899512329) (lf 8265105215404137693238) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 1153029265873731592) (lf 16040943787) (lf 16040943787)) (node (lf 3391851) (lf 1044949473900167206) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 140750643134532) (lf 1106053)) (node (lf 11745452171) (lf 900803493190172696) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 9371864833728054919240) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 1153055654153191432) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83572078723204) (lf 963859940924637212) (lf 1108015264664830060) (lf 83572078723204)) (node (lf 12148170899) (lf 1008892084880932892) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 137999849668640) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 1153029266276384782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14295670937) (lf 1008905283517022260) (lf 14295670937) (lf 14295670937)) (node (lf 31339638497305) (lf 6715398563727063498796) (lf 31339638497305) (lf 31339638497305)) (node (lf 761885) (lf 1130533261996294212) (lf 761885) (lf 761885)) (node (lf 3457297) (lf 135251742343200) (lf 3457297) (lf 3457297))) (node (node (lf 53328528777241) (lf 1008922871206674499) (lf 53328528777241) (lf 53328528777241)) (node (lf 614467) (lf 9371900848231422787630) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 6125057697579801018376) (lf 15638241477) (lf 15638241477)) (node (lf 3211591) (lf 7305793448880598712356) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 702645109250031640) (lf 1071986465498316908) (lf 872488965)) (node (lf 130304007577765) (lf 8265105198911463276568) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1130480481410842632) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696983726) (lf 936838891842076684) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3020136461) (lf 13086752808) (lf 3020136461) (lf 3020136461)) (node (lf 12148170917) (lf 9371954881531346681884) (lf 12148170917) (lf 12148170917)) (node (lf 1108007568553951382) (lf 138005219033120) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999036600) (lf 1153011674626949142) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 10256777044238822162438) (lf 1008906378532118582) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11584834534455200006170) (lf 7896026213243641315372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843423) (lf 138005219770486) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 114362497417248) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414894044227608610) (lf 6715317487938654404632) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 7896107282434980642868) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 8560036922513145774088) (lf 7986798663) (lf 7986798663)) (node (lf 3424599) (lf 1153051257985663012) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 918823944382414872) (lf 9076861034940148318264) (lf 1105927)) (node (lf 11142112669538808283150) (lf 774704902110019612) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898083468) (lf 1130538755527983112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 9002902897670079692812) (lf 16309182643) (lf 16309182643))) (node (node (lf 918828892453707908) (lf 810742501865848876) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633258023) (lf 918833285130780712) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549285556453179416) (lf 1130511269750145062) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 14093884494345342271550) (lf 8707908120375079010326) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 18143619768329) (lf 117658683621440) (lf 18143619768329) (lf 18143619768329)) (node (lf 532541) (lf 8265060173910305767468) (lf 532541) (lf 532541)) (node (lf 827459) (lf 140754334629998) (lf 827459) (lf 827459)) (node (lf 3408175) (lf 1108015258624950304) (lf 3408175) (lf 3408175))) (node (node (lf 88858040197222780681601030) (lf 1143997876691861528) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 1144014369366474806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047028777) (lf 936849886690082824) (lf 7047028777) (lf 7047028777)) (node (lf 3490145) (lf 8560118003799113007142) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 810737553593761820) (lf 9003074065242245660740) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 6715425576528734748700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704933395) (lf 137998775877654) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 1044913185855111182) (lf 2023543) (lf 2023543))) (node (node (lf 1466515) (lf 1144009973803499566) (lf 1466515) (lf 1466515)) (node (lf 135801968320663) (lf 918844280247222312) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 138005085290612) (lf 1827019) (lf 1827019)) (node (lf 3285391) (lf 882796790993436704) (lf 3285391) (lf 3285391))) (node (node (lf 221203) (lf 1008916274136809539) (lf 221203) (lf 221203)) (node (lf 8523341879) (lf 7896026214343152943150) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 8559964864919107715080) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 828759099465728036) (lf 3506491) (lf 3506491))) (node (node (lf 57728185999399) (lf 7895990173451506008088) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 954873077803057216) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742765) (lf 8781541966586139164680) (lf 7315742765) (lf 7315742765)) (node (lf 3408241) (lf 1153051258119880742) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1071965574777389126) (lf 1597573)) (node (lf 24741897609229) (lf 1008889885857677336) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 9371909869724328706120) (lf 13758980235) (lf 13758980235)) (node (lf 7449960495) (lf 792716007184711692) (lf 7449960495) (lf 7449960495))) (node (node (lf 109961364447366) (lf 1008895937198424092) (lf 9003074085033454960744) (lf 109961364447366)) (node (lf 8929043885775664726162) (lf 7896107269240841109532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839052823) (lf 107756703186971) (lf 5839052823) (lf 5839052823)) (node (lf 16577896633) (lf 747680004065984534) (lf 16577896633) (lf 16577896633))) (node (node (lf 14295670917) (lf 1144013269854871604) (lf 14295670917) (lf 14295670917)) (node (lf 12416639157) (lf 8264925065921484406828) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 140754334285892) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 1044936275599491104) (lf 3162391) (lf 3162391))) (node (node (lf 4362346521) (lf 1008923970718318627) (lf 4362346521) (lf 4362346521)) (node (lf 1663171) (lf 819754092523339828) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 7305649318299359805448) (lf 15906676901) (lf 15906676901)) (node (lf 3375437) (lf 936857585150640164) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630618117) (lf 774708756306296856) (lf 1108016362028974190) (lf 4630618117)) (node (lf 103915460010125) (lf 810733698323644444) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 137997836353544) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 828759097855115276) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049483) (lf 112161125400616) (lf 95118293049483) (lf 95118293049483)) (node (lf 12685090997) (lf 900814488306286632) (lf 12685090997) (lf 12685090997)) (node (lf 6510272597) (lf 138000521789476) (lf 6510272597) (lf 6510272597)) (node (lf 2056427) (lf 828759098526203926) (lf 2056427) (lf 2056427))) (node (node (lf 12282175639) (lf 1144021519950659638) (lf 12282175639) (lf 12282175639)) (node (lf 2056381) (lf 918828887084367916) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 1130534363923857512) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 1107994367903711264) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499013) (lf 7895909108658213191704) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 7896125296833490157620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 1153012773199069192) (lf 16577798375) (lf 16577798375)) (node (lf 3277145) (lf 882802295128490022) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764803079) (lf 963859940656201752) (lf 936857587298123844) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 7895981168451274506268) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1504253957554880526) (lf 1130504670935449612) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 7852679221) (lf 1153051256375050252) (lf 7852679221) (lf 7852679221))) (node (node (lf 11745222795) (lf 954857684640227372) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 100059853537320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 1130533259983028262) (lf 761931) (lf 761931)) (node (lf 141304358887647) (lf 96768029392928) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3825410071) (lf 123151745310784) (lf 3825410071) (lf 3825410071)) (node (lf 4094009373) (lf 9371900847131911159852) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 792710509358055432) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 140753461166112) (lf 3391797) (lf 3391797))) (node (node (lf 88859811120685952352403462) (lf 774702703086764056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 9002839845076273135624) (lf 128108541542600) (lf 128108541542600)) (node (lf 3195235) (lf 7305793449980110340134) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13356032135) (lf 878301993364799516) (lf 1153055658179723332) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 8264952078723155656732) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1130504671606538262) (lf 14430134419) (lf 14430134419)) (node (lf 13798732086116386258998) (lf 792723703900438542) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14161436819) (lf 98966985769012) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 1144024264971190312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 1130511270958104632) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 1062940778772611104) (lf 3482023) (lf 3482023))) (node (node (lf 10478164998020038606860) (lf 954875276826345539) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 918829986595995694) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 738665108095631368) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 1044931881579905060) (lf 3408193) (lf 3408193))) (node (node (lf 57727112224777) (lf 810731500105793560) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 954875276826345536) (lf 128106595147913) (lf 128106595147913)) (node (lf 893005) (lf 1044949471886901256) (lf 893005) (lf 893005)) (node (lf 3539315) (lf 891813893100847160) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 129756332163180) (lf 1597575)) (node (lf 11068532865973856059428) (lf 8265042148516679974936) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 8265105227498765598796) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735087) (lf 828739301008474124) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476770955) (lf 1144000075715338268) (lf 9076897092324469669996) (lf 11476770955)) (node (lf 33538930286629) (lf 7896125283639350624284) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116164807) (lf 13958905883) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985321) (lf 1071939182068498454) (lf 17248985321) (lf 17248985321))) (node (node (lf 954862087250788484) (lf 107214598045750) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1130534361642156102) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 140749836845088) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 1144031966183538774) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 9371765743541136310324) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9003074085041038983332) (lf 9002749773083725561864) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539277) (lf 1062963872275464228) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074084997) (lf 810731500307120152) (lf 7305793459875714990136) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 918820090991149084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 1130504670667014152) (lf 130306960629957) (lf 130306960629957)) (node (lf 24696963176) (lf 1062946278478807052) (lf 24696963176) (lf 24696963176))) (node (node (lf 112710479093893) (lf 117658683621416) (lf 112710479093893) (lf 112710479093893)) (node (lf 16443154597) (lf 1144008871808172072) (lf 16443154597) (lf 16443154597)) (node (lf 6510272537) (lf 138002669273124) (lf 6510272537) (lf 6510272537)) (node (lf 208914994659388) (lf 1107982275423682582) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 118209782161559) (lf 109964249595968) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466539) (lf 1144008871808335916) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942032) (lf 1071986461069115419) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326247) (lf 130855843250208) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682631049378) (lf 783709901133512728) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 8265105214304626065460) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 114361021562888) (lf 16040911047) (lf 16040911047)) (node (lf 3391835) (lf 1062946280223637542) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617434119) (lf 1143997876691820568) (lf 9002902928456405270596) (lf 2617434119)) (node (lf 97318524477583) (lf 6715398554930970476572) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879004368910) (lf 140754333827084) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 13724904574675183108148) (lf 1153056753933271052) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2214715405) (lf 1008900880973979692) (lf 2214715405) (lf 2214715405)) (node (lf 105015777091751) (lf 1008906378532012072) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 138001058758712) (lf 680011) (lf 680011)) (node (lf 9445881521099733975230) (lf 114360215437344) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3825410057) (lf 139651063988288) (lf 3825410057) (lf 3825410057)) (node (lf 12685058205) (lf 6715425586424339398702) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 8781289765007005958152) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 6789149506826970382372) (lf 3424567) (lf 3424567))) (node (node (lf 1035927981531652258) (lf 7895981166252251250712) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028807) (lf 8265060179407863906358) (lf 7047028807) (lf 7047028807)) (node (lf 16040960235) (lf 8560172030501967134728) (lf 16040960235) (lf 16040960235)) (node (lf 3211625) (lf 8560181054193896308774) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4899020807) (lf 900809546141335580) (lf 8781695123058330501190) (lf 4899020807)) (node (lf 11879694508) (lf 7822239228152575868956) (lf 11879694508) (lf 11879694508)) (node (lf 7852433477) (lf 1130531059885998102) (lf 7852433477) (lf 7852433477)) (node (lf 16577880279) (lf 891809492772634638) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147990675) (lf 900818886352986164) (lf 12147990675) (lf 12147990675)) (node (lf 35737953558581) (lf 1144026463994478632) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 1130533261190987832) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 101166881374240) (lf 3178761) (lf 3178761))) (node (node (lf 14966513807) (lf 1008918477656555596) (lf 14966513807) (lf 14966513807)) (node (lf 11806208975238779568160) (lf 1144009971319963694) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 882780298318970888) (lf 7852630117) (lf 7852630117)) (node (lf 3522881) (lf 1107982276363206692) (lf 3522881) (lf 3522881))) (node (node (lf 10920940896786378440712) (lf 8264952076524132401176) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107132035209) (lf 963886874261880896) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693613) (lf 8781695088973470040072) (lf 7315693613) (lf 7315693613)) (node (lf 3342709) (lf 1098979475960266808) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 286727) (lf 3342711) (lf 1044942877501489220) (lf 286727)) (node (lf 11745468587) (lf 7896026202248525037592) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747592) (lf 1144037459110920256) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833233580) (lf 1153051256106614792) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79791760605869319544422404) (lf 954852741669879836) (lf 1153055658313941062) (lf 79791760605869319544422404)) (node (lf 3691421747) (lf 918820090991345692) (lf 3691421747) (lf 3691421747)) (node (lf 16443482325) (lf 140754333909014) (lf 16443482325) (lf 16443482325)) (node (lf 16577781975) (lf 7305739393590442262542) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474329) (lf 963869282075697204) (lf 14295474329) (lf 14295474329)) (node (lf 31339772715033) (lf 1144031961552699432) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 1130512371275055172) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 129754184122400) (lf 3195149) (lf 3195149))) (node (node (lf 122058542596238) (lf 1144026468625399884) (lf 122058542596238) (lf 122058542596238)) (node (lf 1441187618913452064) (lf 8265060175009817395246) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 6778560549) (lf 1071931485487104008) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 8560118002699601379364) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 3506559) (lf 1071984266475061352) (lf 1597587)) (node (lf 97318390292621) (lf 9371864807339775852568) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601103884) (lf 9371954912317672259668) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 140203773485231) (lf 1107962482066194444) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155085) (lf 107214463729704) (lf 1155085) (lf 1155085)) (node (lf 11363716799950764785700) (lf 9371900838335818137628) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116066455) (lf 138004682096672) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 7305649325995941199894) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10256777027746147745798) (lf 954863182198366262) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516123) (lf 819749694476828716) (lf 516123) (lf 516123)) (node (lf 1040479) (lf 138004548681836) (lf 1040479) (lf 1040479)) (node (lf 3490077) (lf 1071964470836232224) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 6346382606463792283672) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 1008905279020466228) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274535) (lf 7231871349203642138632) (lf 7047274535) (lf 7047274535)) (node (lf 3539279) (lf 8707908128071660404772) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1351813) (lf 107212584779800) (lf 1062963873617641528) (lf 1351813)) (node (lf 1433647) (lf 6420241642551826022428) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1130533257969762312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 7305793435686459179020) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828891447050372) (lf 139648916504616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 819754091852234792) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510157849) (lf 140754334023716) (lf 6510157849) (lf 6510157849)) (node (lf 1720444884563640382) (lf 8707745990788493377558) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14429905047) (lf 116559171977280) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 9371846803936382615596) (lf 4362575925) (lf 4362575925)) (node (lf 140752589652176) (lf 140754334613612) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457325) (lf 1108013059601661984) (lf 3457325) (lf 3457325))) (node (node (lf 30239724216359) (lf 918817891967893528) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 954863182198341686) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 1107982274484158472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375457) (lf 7231952430489609371686) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 107212853018652) (lf 140751448604740) (lf 11208302727)) (node (lf 96218744414351) (lf 7895990175650529263644) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734856) (lf 138002669092878) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443416757) (lf 882783596853854222) (lf 16443416757) (lf 16443416757))) (node (node (lf 149535728959496) (lf 918841538044854318) (lf 149535728959496) (lf 149535728959496)) (node (lf 100617327796375) (lf 117653516058664) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 138004548419692) (lf 1810635) (lf 1810635)) (node (lf 3187075) (lf 140748494503968) (lf 3187075) (lf 3187075))) (node (node (lf 12416393353) (lf 963880277192015907) (lf 12416393353) (lf 12416393353)) (node (lf 4362592303) (lf 819750793988456494) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 792716006916276232) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 8707610890496253411364) (lf 3359035) (lf 3359035))) (node (node (lf 22542605918217) (lf 783709902341521432) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 9371909859828724056118) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 936857583271591944) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457387) (lf 8707908129171172032550) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 114362498285638) (lf 1138821)) (node (lf 15772016811) (lf 918817891968090136) (lf 15772016811) (lf 15772016811)) (node (lf 876619) (lf 7896161336625625464904) (lf 876619) (lf 876619)) (node (lf 130307430383788) (lf 1153056753664835592) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 900803497552822404) (lf 963856087936163868) (lf 140753327751276) (lf 900803497552822404)) (node (lf 16308936883) (lf 1144000075715313692) (lf 16308936883) (lf 16308936883)) (node (lf 5839151175) (lf 11811422235) (lf 5839151175) (lf 5839151175)) (node (lf 9372058511608756486326) (lf 8781541969884674048014) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12147990661) (lf 1008905279020490804) (lf 12147990661) (lf 12147990661)) (node (lf 35737953443865) (lf 783720897457799212) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305045) (lf 1130534361507938372) (lf 15101305045) (lf 15101305045)) (node (lf 3490065) (lf 17181311008) (lf 3490065) (lf 3490065))) (node (node (lf 4362346525) (lf 1008922877850550356) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 792723703497785352) (lf 15638241445) (lf 15638241445)) (node (lf 3260743) (lf 936856485638996004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 878287699444989976) (lf 1099008063262589036) (lf 2483101701)) (node (lf 103915728511117) (lf 9371909843336049639448) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871749) (lf 1130481580922486792) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 1153011673955860492) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5167620109) (lf 109962102112296) (lf 5167620109) (lf 5167620109)) (node (lf 134702322573477) (lf 783720896249823272) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108003719927611542) (lf 17180131355) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753864818872) (lf 792724803948953622) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 10268893331) (lf 1008913531129298998) (lf 10268893331) (lf 10268893331)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 17181573147) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 1044943972181000224) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 702645109048705048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 8265042163909842763828) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 8707610875103090622472) (lf 7986798631) (lf 7986798631)) (node (lf 3490135) (lf 1153052357497307172) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006706695) (lf 918817891968114712) (lf 1153051259327840312) (lf 1006706695)) (node (lf 11142328850567594852390) (lf 7379472334386467536924) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7449862215) (lf 140754333794312) (lf 7449862215) (lf 7449862215)) (node (lf 9224480056519836713138) (lf 1153030365653811212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 878300894926897196) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 954862082686615592) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054145536024) (lf 1130512369261789222) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 141304358953199) (lf 9076861016248450646038) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214797335) (lf 117653516083264) (lf 2214797335) (lf 2214797335)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 827427) (lf 1130538762775740532) (lf 827427) (lf 827427)) (node (lf 3457327) (lf 140753326932000) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120685952419553314) (lf 6420241640352802766872) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1035937878814244998) (lf 7527172402059630149686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 8560117987306438590472) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3514795) (lf 8707691956389057855526) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 878300893853155356) (lf 9076861041537218084932) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 810733699129049116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 1130493676490096662) (lf 14430150867) (lf 14430150867)) (node (lf 69826975031351) (lf 1062927584633028622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1728659) (lf 1144009971319988270) (lf 1728659) (lf 1728659)) (node (lf 7010591510958326464662) (lf 954873077803057192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 138005219508342) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 891803990382395424) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1008916280780783688) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 8264961095818015064110) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 8707538817509052563464) (lf 1990819) (lf 1990819)) (node (lf 3522875) (lf 882802294994272292) (lf 3522875) (lf 3522875))) (node (node (lf 57727112241161) (lf 8264925054926368129048) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 963880277192015936) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930564993069) (lf 9002902895471056437256) (lf 59930564993069) (lf 59930564993069)) (node (lf 3457393) (lf 1153052357631524902) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1107994371796418630) (lf 1138823)) (node (lf 59926403964965) (lf 1143997876692058136) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 9371954905720602493000) (lf 15772246155) (lf 15772246155)) (node (lf 8523735143) (lf 738667307118886924) (lf 8523735143) (lf 8523735143))) (node (node (lf 109961364447364) (lf 1008892084880957468) (lf 9076861061328427384936) (lf 109961364447364)) (node (lf 1482805) (lf 8265042150715703230492) (lf 1482805) (lf 1482805)) (node (lf 7986667543) (lf 138001863180320) (lf 7986667543) (lf 7986667543)) (node (lf 17249001705) (lf 96767089836054) (lf 17249001705) (lf 17249001705))) (node (node (lf 810733705035399300) (lf 1144021519816441908) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416639129) (lf 9371729710346070769708) (lf 12416639129) (lf 12416639129)) (node (lf 14832803997) (lf 138002669551686) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 1062950674377408544) (lf 3277079) (lf 3277079))) (node (node (lf 6509830169) (lf 1008923970718318659) (lf 6509830169) (lf 6509830169)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 936838891573641224) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 8560181053094384680996) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 774702703288090648) (lf 140753461706862) (lf 4630814725)) (node (lf 130303739076749) (lf 819740897712603164) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 1130493675550572552) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976937) (lf 891809492638416908) (lf 7449976937) (lf 7449976937))) (node (node (lf 112710479093899) (lf 112163272884264) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622757) (lf 918828887084204072) (lf 12416622757) (lf 12416622757)) (node (lf 5839167561) (lf 1130504672546062372) (lf 5839167561) (lf 5839167561)) (node (lf 7852630109) (lf 891809493309505558) (lf 7852630109) (lf 7852630109))) (node (node (lf 14429659287) (lf 109955995140131) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 954857684640202796) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348640) (lf 1130537662458789992) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211559) (lf 140750776483872) (lf 3211559) (lf 3211559))) (node (node (lf 125906229502117) (lf 8264843990133075312664) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 828759097586679816) (lf 15638257863) (lf 15638257863)) (node (lf 3293529) (lf 891809494383247398) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1543626759) (lf 963853888912908312) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 97318524510375) (lf 8264916049926136627228) (lf 97318524510375) (lf 97318524510375)) (node (lf 1504262753647902734) (lf 1130512367516958732) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7852564565) (lf 1153052355886694412) (lf 7852564565) (lf 7852564565))) (node (node (lf 11745222791) (lf 963864884029186092) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 900819985864507432) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 1130537658029604902) (lf 761883) (lf 761883)) (node (lf 141304358887615) (lf 828752495148040224) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31338296188937) (lf 123158389325888) (lf 31338296188937) (lf 31338296188937)) (node (lf 499757) (lf 8265105209906579554348) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 8707493781512778776584) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 1108019656671526944) (lf 3424565) (lf 3424565))) (node (node (lf 100617059360903) (lf 7379472332187444281368) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528773) (lf 9371846809433940754486) (lf 4899528773) (lf 4899528773)) (node (lf 7449976939) (lf 1153022668803866632) (lf 7449976939) (lf 7449976939)) (node (lf 3260771) (lf 8707745999584586399782) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1122313) (lf 89620667170844) (lf 1044949476047650886) (lf 1122313)) (node (lf 8781505959233624260750) (lf 9371756723147742019612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 1130511268676403222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798700558169410289718) (lf 936838891976294414) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10537345171) (lf 98960543318068) (lf 10537345171) (lf 10537345171)) (node (lf 9076653869361651826838) (lf 954875276826345512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967398977738) (lf 1130512370469748792) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3514795) (lf 1071947978161569824) (lf 3514795) (lf 3514795))) (node (node (lf 12684861581) (lf 954875284275494988) (lf 12684861581) (lf 12684861581)) (node (lf 1564847) (lf 954858784151830574) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 747672307484590088) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 1062946280089419812) (lf 3440961) (lf 3440961))) (node (node (lf 57728185999369) (lf 7527082313574408159256) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 963882476215304256) (lf 128107132035269) (lf 128107132035269)) (node (lf 892973) (lf 1062963870396416008) (lf 892973) (lf 892973)) (node (lf 3178869) (lf 114361558761528) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 130855843790958) (lf 1204363)) (node (lf 11068532857727317475340) (lf 9371846792941266337816) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124504285601153092) (lf 9371909871923351961676) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 909359) (lf 891789696731185164) (lf 909359) (lf 909359))) (node (node (lf 13624254603) (lf 1144021518205829148) (lf 1153055660864077932) (lf 13624254603)) (node (lf 64325255864357) (lf 8265060165114212745244) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 16846028832) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985273) (lf 1107967979624333334) (lf 17248985273) (lf 17248985273))) (node (node (lf 954862087519223940) (lf 900819991971561526) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 499755) (lf 7822230229749414133804) (lf 499755) (lf 499755)) (node (lf 794719) (lf 1130537660177088582) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 891820483057057824) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 1144037461594194016) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 900818886352961588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 9076536749378697986056) (lf 1892455) (lf 1892455)) (node (lf 3359055) (lf 1071971071530221604) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221568645) (lf 819744752580083736) (lf 1153029269094957112) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 954848888546983964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1130511267736879112) (lf 130305886822541) (lf 130305886822541)) (node (lf 24696946792) (lf 1107982274752593932) (lf 24696946792) (lf 24696946792))) (node (node (lf 112711552835717) (lf 117653516083240) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 95661806960680) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839069209) (lf 1130531060825522212) (lf 5839069209) (lf 5839069209)) (node (lf 208914457788476) (lf 7305739397988488773654) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12282159251) (lf 112155286831139) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 7527172396562072010796) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 1130534364192292972) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457321) (lf 134154378182688) (lf 3457321) (lf 3457321))) (node (node (lf 1026915284114751620) (lf 810731499300388888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839069255) (lf 9371909858729212428340) (lf 5839069255) (lf 5839069255)) (node (lf 16040911015) (lf 1044931879700856840) (lf 16040911015) (lf 16040911015)) (node (lf 3473755) (lf 1071953479478394918) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764917767) (lf 1144003925751349272) (lf 9076689904751377694788) (lf 4764917767)) (node (lf 131403519221927) (lf 783712101364776988) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085556937) (lf 1130485979371716622) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662549) (lf 675618011578810382) (lf 16443662549) (lf 16443662549))) (node (node (lf 2214715401) (lf 1008913530458210348) (lf 2214715401) (lf 2214715401)) (node (lf 135802505339063) (lf 1144014369366392872) (lf 135802505339063) (lf 135802505339063)) (node (lf 614427) (lf 138001864065092) (lf 614427) (lf 614427)) (node (lf 9445881521099197104318) (lf 1044925280483049504) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10330428900450345598984) (lf 918844288233209928) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12684992669) (lf 810743594733699118) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 1152999579059339272) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 7231871364596804927524) (lf 3506487) (lf 3506487))) (node (node (lf 1035923583015338118) (lf 8264916047727113371672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528713) (lf 9371864823832450269238) (lf 4899528713) (lf 4899528713)) (node (lf 15906726091) (lf 8707745983091911983112) (lf 15906726091) (lf 15906726091)) (node (lf 3260777) (lf 8781541983078813581350) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4899020805) (lf 900827138327379996) (lf 9003056051943247773766) (lf 4899020805)) (node (lf 11879694508) (lf 7896026204447548293148) (lf 11879694508) (lf 11879694508)) (node (lf 12544308438262509879364) (lf 1130533258909286422) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880247) (lf 114361021612046) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295474323) (lf 918833290969448500) (lf 14295474323) (lf 14295474323)) (node (lf 31339772813353) (lf 963886874261880872) (lf 31339772813353) (lf 31339772813353)) (node (lf 794717) (lf 1130534360702631992) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 107763951239200) (lf 3211529) (lf 3211529))) (node (node (lf 12751913102) (lf 1008918473160097859) (lf 12751913102) (lf 12751913102)) (node (lf 1441187619047702584) (lf 7896107279136445759534) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 891787497707929608) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 140749300858916) (lf 3547567) (lf 3547567))) (node (node (lf 10920940896786378424328) (lf 9371756720948718764056) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1044949476249747652) (lf 1008922871206674496) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315497005) (lf 9076842994153359736840) (lf 7315497005) (lf 7315497005)) (node (lf 3162487) (lf 1107986675215024184) (lf 3162487) (lf 3162487)))))))
set_option maxRecDepth 524288 in
private def p37659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x399e86187c68e3b202438e4e63801200048ad46e18726129c2e083d285d70de48c2407b8b1a0eca03cc58f0ba9001e028805300aa013c03c807b01c2001c7348e991e023bbc026825d0346326c73185c30b7e3ccc0ed82eb0dc126f62bd81ae8dc305f409a86e1137a18944e64e63809a397e0d181de800f03840288053009e01341c980071cbe3a5474b825d0b8a0f4c89b853106e6060a03ec1a31ccd001e1c980e100a6013c026800700fa3c0c7788e630b8a454489b407d800e038403d807900fa014c027804d1cda398c8be8ef70b7a44b48a983eb1dd9398e89f8e6304ca3bda89fc25f04ba39c2736ce651dd23c24135915c800f0384029804f009a001c7818e6b1de21e7e12e83cd834617140ef400781c201ec03c807d00a6013c026913f000e1e7c1e6915c8f3f457c77943cd8346171412e8e6d07e21e7c8cc4007a27e0e4c8b080e100f601e403e8053009a001c8be912d1dda0fac1e68147026e280a8bec04d22bb44dc2e2839322a3051c1e94007a27e038403d807900fa014c027800722a1399e17081e0800f09742e2804d000e454a3cfd18903c1001e0d183eb1cce001c3cf8e61083a39bc023822d0b2a06fa89fc39301c201ec03e805300aa013477485c522be0f4c8a98f0507d6168477f800722ba3b5423c847d1e1603ac02382bd023a45f409e913ea34b16e40f051a3834616e40ef51a188f20ee28cfc6770a96173a8aec009000245728cec5150891466e33386aaa3330e4c1f885b707a1465e14582f0a32b012408e5193869a0e0a8c8c049091204728c7d1670ec51ed640587da8ddb1bb43da84cca31b084c13f518b81d605228c4c13d1389461e1a490b8a30b1ac437047658fd21d928b0c0e100a2014c027804d058246148b08e5f1d2a3a5c12e9136a30b0b04070805300aa013c0268e691e023bbc8bfc25d22df068c0ed516181c201ec03c807d00a6013c026839322fe3bc47318ee9191a45bc06c817d001e028c8968eed07d6454c1e68555093e0edc21984f6a25b01348af8ef3072644b477b85bd07a6129c8b085a31df145be8bf805301c20134778804f1cc6457c7798ee900f601e403e82651dee4546896915107d645bc31b8ef4a25b01348af8ef30b420e4c8b083d30aaa157c2e08ef9225a106c20e80071dea3b4c8c1c22d0c114586026915f1de615e424684a722c23be28c0c3eb22a545fe160804d034644ca8bec5c50726038403d807900fa013c0268e6504d6457c1e98f091e0a123425385790b423c348b0d12d083645842e7517b899e45e629a8462a2ef0e440d0804b005145d623784f6a2e70fb439951718b2610f41dd516f886a11828b6c5cf22d7459c3ee51698b36012c1db47878f8a1e1a8b3c80d0e59459624684cca2c70bf44df51618fbe1bb423187b50a6a133a8afc3f10e6716dc8a940078b4215e400380010f3e173c05887e3035e1bbe377873284af096c12b8342a2bb15e42e791290741456e266912f074145663ef91578fd21ed28aac3930799454e1c983cea29b16f42e2826ea1a30e4c8a647a3a1a21e8a896c5a3225945467338eff04ba3bb28a7c6b103c616fc2e186e0a29b17141e7514b8b8607828a4c1a303c5451e22f853ea28b144c8595143822203fc014514181f6042c014513f9e0244dc774513d87260f4a89dc7ad0a6d44e61c985c507a544de0d185c503c51e7e2d0912c8eb3207c3cf46f98df21d6289ac80d0f0544ce2e281e08f5f1c843e446f58dea1e8a3a1c8130e851eb686287c88de71bcc3d6475f8f5e1f3c3af51318f0e1f14398512f8f0620343d950b58a3242d236dc6b10db544b600480010af20e7c895c5cf22531e0c40687dca24f1774303481d903a18ea892c75710122052891c5bb0c554486103826ea23f15542ab862aa23b1c9c40c511b8c36444488cc63d103b207440f87eaa22f02046bc5115a1de17dc40b863b0fdf1bd43f750ef86aa43ba889d0c3101d4446293861b0d89443e19e8276a21b02f40bc510b834a069c1a15105a20a0e02884c2070481441e0678184a20b42dc36550b98c3642e2881c73510161e0286ec36521b944063ba872190261c8287fc81106fd1c3e3bd80e30def1bdc38750fd81ae061287dc0f3030543e63ba875590261d5287bc395072e13da87ac3570a1a42b2879c0bf036a090a863d0c70c7d43c62fb8220a1df1434876c5f70d7d43ae14590e9840e0d6c1a150bf82d614340b84811a18a1dd237dc46909ed1bc61ab85f70c761fac3f686fb0de21e7c40886bf09a642fa873c16f21b24382872c35b21c70a0412050e1832a063c4d850df82f20d7408e50dd850e0b5286dc50d0d79436609a8182a1af165c1dc463390161cd2318c6310abe18ca86ac8290fa70dfc3bec6f90ef91d4e37c87528dcf1b9c3e98552a1a7433c36550d18fe22092867c8250e9f1fc43a750cd84a61fac3a5c81f0e95432e0758028a19318ec35f90c78fda43164098810a187207c40e50c1903a209437d86f5101e1e8c35f90bf89aa116285ec35b047942ee2a987db10161f4a85cc3690a4e1b2c1c190b7903a207c3b950b5818242ce1af8178a1630d9c857c34b02d60e0c056877b02e61c9e37b8726a15b05ac05681732157038c39088130e150e1e28f8536870b0e1c18e8384a15305ac280834b032605c2853c61f0c79429618283650709) (ReplayFast.packedGroup 6 0x46ee173854923764a847b151d7a50a49d433c51bb80aa021c37e880b240a39dc962809b259d0b9e94c82e71f0a07ac9608f6285cf3dcc8b282e725354596029804f25923d8a173d2071f2a4b3494480870e061f1439d91651f4619e47b192cb05ce38b233cc19f23ad0b9e9038f9525124b3404391651f461bf440587150b6e3dcc65e81a303c2468c16083710cf23aa417392790505459638287710f721bfc4068783259a1a4c7d0916524be46ea903d2071ee54a7e73b80db1c59481e9508f63259e49ac2d8815d00aa32f404d91ff258a0984043802b000600c495d8f8f1d520e440759217240d0b7e16482c7253e3e8a16dc2db05be49e2967ce2d01c23b72966c5b7072600c494a52cb81b63dcc964ce77258f09748d152c5833e1c0c3e2873b03a24b0e12380d8a4eb49d43c852c19ee6468c12e926aa57f10fc1db52bd893a13da95dc15d0b62014c24a9254a57304f40b452b7885e13da95ac67b0ae14ace02a9284a5630fb42ea52af8ee2201a3eac80d0faa154a956c7c510091ffe0d181e08fef1fdc40587fea37f1a2c1e951bb8b1a3e3a8b2c5b722ca0fb47c78389006246fa8b2c39307a246ec8b252ab9f421a747d251bb88f246ea8ebc5af23ad18262ee8608a5530b8c0f052a7871200c41d052a58bba18ba951c16323154a868e491a2a53f129c754529d8d9e18c294dcf8525331a8c7d251bb88fa46ec7c75297841e0d0a94acf8f07da0f3a8e3d1c70f0519e624b812a8ceb19e42a88674a52700c492f5291833e16bc16781d2a393472412e928f9f3e114473b528d833e16c40e9528b8b7201f2944c1571db94a1e18b89c8a5034a047d15285871616b424983c2a5031a5c7d251c984be468a7edcedd1fb647246cb806907ba3e528e4c0df07c239dc0378f949fb701348e48d9700d2019403380631f2a3aa47b18fdb1cee0e2c7b9928503da3e1424a83c30f221f1439d9280a50b481440587db0b9d472676e8f9d01be39dc7b9806b0c6e3e7c7d28265239245f2941c37b0a66060a940c19f05023e9412381d524ff0b3c34c8fa2a40b067c902527d8fc2173a93dc5a7058e491c8e2926ea4f308bc1138342a4ef0aec08e52758f8a1cea939c233018e106c21f8f8f00620e7a938c00d002e15d47ce857904663e3c21f80c6a4df15d42e7526d80d649ae73b80df1db949a68d787daa4cf11447cf526582b23b72931cedd24c303ac0188f8f0722495c0158cbd01be3dcc73b809b0052069c0d2921702f60d0a90bc22f02ee485a92fc3890b0646fe23e83a089630e4c1f791be895f12bc27584b0a1a301d4868525d88de12b286bc39121ad496e02881290006021a0a6c14d1db949661679246a4af00bc0168e2ca4ab0e2c1e1812724821e3a929c153092a286a928c5ad09320f0a927d22500aa49363f0808724971f1438142f78b8201a41e842f585ea0cdc17b524980ae049a923c19f2489472e0cf81eb03a2472c04352458b4e01740e9524387260f2a920c7e90e2d48fe03783cea47b143c91dc5290a7d44ce03a9132a47304dc29884aca46f117c91548018aa619c43ea880d100148d61a68357163148ce01c808d002e031a918c1a1008606ea917c30d05fe0c24500522d81d6045a915c50f0a7d183e00f80b721bd182e30785570c1548a628480b122a217fc1109227902e1d1e3f887468e931dfc3a452258b4a173a911cfa50d223e82910c20304a5487e2cd81c2a43b120427b521b8c361bc290cc4ff2419485e04d80c2a42b0cbc909c52d0309484628891e0a41f144c8f0520d8bee4322905c37105dd48262c9843f0c1d481e8858028a40b1cd406881d0a4071e5c40987a0a1a7434c12952018ee21f8a7edc5a50b4e3f6a0d7c19d006608640d751ff813603628fec09b018d47ee30d9036a3f3061407591f7813600a28fad10b0686192c14a501da03a407c31b901aa1f743ec27b51f38b86078a8f8c61f1ddd47be06c82090136090a8f6c3531ddd151e1c8850f0a220eea2a2c54709c615123b7c32d0efe1dba8f5c531095147a616a91e790461d76404875ca3cb0e442cd917701fe0eea0b8c17123c7066c0cb8191135d4786296853ea3bf026c06251dd88e2193a8edc78d0ff320343fc51d9834a082401451d78592074a8eac2470c5d474e00d8570a3a30e2c03083c2a39f1cbc3fdc7e90ff547360d185bf0ae1472e31986fca3931b54318472d8e5a471e40686fea38b18cc3ed51c38f16202c37e51c1902a1ea640487a8a37f00fc1dc51bd8ae21acc32484f6a37701241dc51b9833a44c40d951b786ce0dfa8dac34d0d7546ce27f86b8a3630e241cf51af90161e2a8d6ced51e0a07a477451ab85922b5a8d4c19d035d469e1a986ba8c8f1acc32384f6a33315e41f185cea3270c4439a880b0ec146260758118a2fb060c1bd83770c61458609b8531030d0336299837b0dbd0326064800f019943661b990d8a2bb14541d28444a2b70d9c8c9515186ae17fc35f513f869a13fc28e9137833644b629b8f338706109e3e687cf0ef5108e21184d5084d3bbe28485f5219105c60b889b7031e28520b8c189032a2a32090c16b02e1046e30d9090812f046c0088120812b025c00680948dd7019404a46e980920ed2005c00b0dd61ba2776c5e308313a5604f842d018d1b8603986e09cdb1ac433d86dd09d6193a734c5370d96)) (q (ReplayFast.packedGroup 6 0xb9c65e85cf24de15cc2bb8f9d1f4212241dd9171256d0b7e7c2919105ce0f4c6cb8ea9233e3e8c76e83c700ea3d8c16f868b15ad3b761e982e71f0a46446cb8ea9233e3e8c8d085c11ee63b7491185a10b4e3e7c7b1825f03c61a343184edd85ce365c754815d0fb61f8440587c50e6a1c0c2a680871dba3d8a8d0cf8503463d8c16f868b115146466cb815d05ce0f4c24685c91f2a101c1c585a500aa0f0c97487910f163e3c3e2880b0fc21bf42e7926f010e15cc7ce920724ad0f4e6cb82e723420f4c9318fa30b46058c075926d00e64b649518f630582067c02981d30e7a1dc43f19190a4db0b9c9318fa30b923e54203849315e1498e1e991a11b2e0b9493692a287a7365c1738ea900a24a1c7b183d31f46125c16792e087a73aa46cb8153234201449438f63251e021c92b802b000a0b9c2d392230fba20343c18fdb05ce3aa493185c1250e3d8c2d38d9700a2054c9748f8f07220f4a96ed10106f9498e17385c924c54a3e17385a70e0a1c0c3b887c50fc61cec2e792590aee3e8c34a8fa0a50f365c0a991a105ce172494392639f2a101c24a8af0a4b70e2c96e51a19b2e0b9c7c2815d23424b8c039925b1ec6169c029928f24c63e8a947cd9700a60b9c2d3815d1ee619e439e87350ee2202c3f186fd24de021c9478f9ca4c7488c3f087c50e06498a974c031249a4662973c64709ee03cc23b520984664822971cd971f0a05741738f731d52014492d8f630a9a49ec39a8f9d10161bf4043928fa4ae08cc141519f892e467a76ed2571ee6365c76e80df1cee49ce12e91fea4b7468489cc0752271487607784f6890b121490e522385ce488c2e751a19b2e3e140ae82e70b923e54203805524b63aa48d08fa324e63d8c9479261810e3b7493080df00d639da8d0c05505ce16940ae928509261e443c5896b0f8a202c3f086fd0f62173c8cc8087099a15cc7c7802b234149ce7ca92731ee5496e6cb8f9502ba1254971519f859605448cf877124b5467e2d1919e87430e241d052e5833e074a2a6c19f0b4e1532971c2e70b4a0e2c6cb805507861e2c40586fd010e000c92a527185c201c493881daa51f067c17385a50e0a1c0c3b887c50fc61cec0e8824724de3e7430f8f9f0b764a92939d27123e701c40d182ed23e549c612e825f251d3f6e7b98d9705ce005c93892731fb54b862d3819f03a61cf43b8919f8fc6201c8cf52df85ce0fa40d1913325b20b0496f8ea90ee2054c92dc7050e32496a96fc8070fc60b9c16082e31f46168c8cf5191a332173c7c785771f420aec8c852d983464b62943c1a322660b8c7d18497250d498e9318086a5bb12541e152238aee488a8fbc04123ed4b6e02992db03463d8a96dc05300a23d8c75492d985c244ca96bc09f09ed4b46037913ca55315dc91252678b864aa2900c5df09ed471e2ee86049f37480438243cba38e021a173c3cb24ce0b9c1ea8f9b1b2e01a496a4f9b9f36499c2db82e707aa0f9496852d582ce472295ec4a325794b4e1ea9152a59f0e4c03984a707a112762db83cf87260f3a1e5d2671f3616dc17383d507260f2c1e7c069079d0f2e9678f631f0a499c1c982e707aa3e6c6cb92d3001a01cc75482c707963e8c24b83e5255e3e3c7d0858d077312241dc43cba5a6006c0068d971f36499c2db839305ce0f5465e83e51f1e16341dc83b70a2a0f2c24e84a30cfa13dc20985708797499c1c98f9b05ce0f541e552af83d6014c2d792aea5a7499c17383d50e663e6a967cf9b24ce16dc1c982e707aa01d41e752998b661752933cf9525324b3c6cb80631cee3e6c9338f9505ce0f547cd83d725a33e3c2c685d4a59f3e541ef82e6a5333e5417383d507be0f5c6cb8f8f252b00fc04852678b66499a8c9c1eb0592464c33c4767903e1d9c19642e785ce4a540348d9700de49aa1e5c5b707954a567cd82e725324a52966c37702fd4a567ca838b009a3e14966806500ce3aa47b182c70b62055494a52cd9f0a3e540268d97259a3d8c962926d1d514b1624a92c4a59b365c965c06d24d54b262b3862ea58b0e2c0f585b122ca4b06163928ca39300ec04742e785ce365c7cd91c9257f0e4c2db83f5079d4aee0d19132a55f19e432092ad8cee4abc39e52ab8d160bd2950c161012547267cd9299239146960d191a4a50300ec04651c9a3923e528ebc06123ad47267c291c91ec64a042d8806109260b249509284a393068c2dc81df23923dca950c7910f8a201433b864125554a6e38c87710f714a5624a83c30f1e1fa438b812aa5131a2c2575251829e3b728ddc3910771459693a83c28a9f155c317454b89e213b4254454990161c52173cf9b05ce152c1c985b70a924a247c286a11f42160c94a45498a9616dc17385730a921a847d0858325623e3a2a4cf851dba152c96685b707260b9c2a7854901be39dc7b99165258e3d8c0f580870e061f1439d867903a63e8c16f869307a23e841f685831f1d38b62a785490a9b0b1c0e9454ba4ca4a647ca8f850a9638b492b92508a973e147ca805505ce152c7548edd01be498473b8f73258e46ea2a5c5730a9a152424a854b07863e8c3c5869310163e843d8857d0b0613347ce8f8f08f20e44022843f077549469658f7323773d8c0f591baa40f0e4402292be8a9715342a58549093249441658791255a19da902c25906850ad615a82ab0685) (q (ReplayFast.packedGroup 6 0x26f23e6c519221906b60ce81ac836706740d941b1833a06c20b9c16b02e505d60b58174873b0e241ce43a387120e8a3e2c2fd21b907560cf81d4839b067c0e643c387160f0a0e8c19f03a1073e0cf81ce8eff0ddc87e40e98efe03a2394c77f0e511c463bf87108ed71f3c3b547a58f9e1f323cdc7cf0f491dc63e7879a8e0b1dc438247b78f8a1eda3c8c7c50f21176e3f885da8f331fc43cc473f8fe21cfa386c7f10e191d5e40487568f83204c3e0476990261da2389c8130e251e5e40987968f77207c3dd475b903e1d6a3e1c7e910051c1e40687068c8b1fd432245db8fce176a3e0c7e50bb5154e3ec85528f7f1f5c2a944e18f8613823dec7bf09c11eee3dd84e08ed71f0427047698f7a1382196c76b06591c4e3b4832c81d31c4c0744fa38b7a490a7cfc06125193e561ef92b29f1f0e4c91f4f858342487a2c0c6b323b906be2c081ae9ddb0e5477646e987221ba27b9c39122e101ee1c8807a80fb01c403e4f638b7201e2327c6b30c9d08460d282108db31ac436c46dd8d621b7236fc6b10dbd07760d181dc88330e5420c41c38342070a0e0c1a1038106f60d081bc837f06840df43b587220ed21ddc3910775179e35a85e687a30e4c1e84295834e0a5223bc39708ed06ee0d081ba9d530d6486d43b787220eda1d9c39107650536038814c9cef17049674d9780e24a2a3f1c06d258d033635880cc8e330e448b44717886e0eda2a6c33d06720bc217bc46f09510b9e0978028848b14d4372412782ca1baa02bc12700ae0786032803b03b7058404641d38b4e067c30781d2825703ac93b4057824e04ac75481db00ae0bdc73b41df80ce068c12e81de83b70b9c093812b00ce07840ed85c525a508fe11f833304890bde0d1806700be3e542e282f703bd0b9e093812b00ce0b9c94042f784ba3dca173c167024d04ae75492510fc63aa47b1805d05ce169c0cf82f71f46125c09587170e321fa43b88739100e07542a686748fc73aa47b182cf1f460bde6cb82f68edb497c89784d08e7b01a489e44b189c20cb43b687c085ef3aa47b1805d03c20b9c7c281db03da0b1c1ea92470e721fa438b815502560e4c17b812683b73aa40f08393024e0b9c7c2815503b63d8c0cf85a703da0b1c922873d0ee21ee43f191990b9e3e3c2b983ef096211e426682f7891a125c17b8fa283b73dcc0d181e10b8a049c03481df04be3e7c89982c11d523e140aa919f1f46125c0ed519f834607842e2812700d244cc1c991be9fb701a43dac5bd22a507860f08ea9024e00ec0328fda8e6b169439a87b52449078692881e0a2cb0a048748282a1d70dc4875476d8f9e1db27edc1e11f4b052c0464fa1852e04720f1c06703c5202e3b8873c8a9b091c36186250c623e7a0f0c2e71f2a16941c5812707ba202c0b381611f0a3aa424a83c30f221f1439d81e11ec6129e0f6854c83c3049c03381a305ce3e542d2838b07ba202c0b08ea9092a0f0c3c787e90e2e3e842e184a703c13e8609382e71f2a0f7440581611d5212542d2838b07861e3c3f4871702ce3e147d182cb0255202e7ed82e71f2a0f742d2838b10163e84754849507861e3c3f48717025649fc7d24fa1824e3e7601d80650119202e7ed82e71f2a0f742d2838b1f0a07b44058ea9092a45942a6480b9f0a3e5417383dd1fb607b4093803b0b4a01940758f730e6a202c3ed9199255249bc7c78fa11f3a0e44904848922e21e2e86f91888e6b067c1c587350f16074c1e182c1232312340a44fdb9fb63d8a8a5c37703093f6e093806725013b7628c90de9cd30b5c1a1439f806a02c41cf4d978d323e9265ec52f05d51e0e033808c8e2b1484734470383da19e4307d1c50b9d129604683d3801e03620a6c1a305da452a093c2e71b2e049c0fb8f85029a015496d8f94829b0b9c6cb812703de3d8c0d181f71f0a3dcc0a692d900ea17148998ea903c6077c1608fa304be3e7c24b815303b704ac0ed871882534a6c09441db8ee2186c4038674829b0b9c7ca8d97024e07bc7b181a303ee3e147b9814d24e23aa20a6cd97029a0b9c7ca85a50716365c1f083d3091a0f0c3c6880d0f0612946cb82e7024e3e542d2838b07c20f4c24683c30f1e1fa438b81ef1ec63dcc935848d034609740ed84a7858204aa252c2e71b2e049c0f78f63001a01b47ed929e87a70b9c6cb8f95024e07bc7b181a303ee3e147b9927105ce365c09381ef1ec64b2c75482e71b2e3e541f0812703de3d8c0d181f71f0a3dcc2e4840724a60c5c0ed825b04ba05fa1dcc1a303c2077c16b825685bf146430741e38346499a093cd9705ce0fa46cb83b91ec6014c17383b91ec6169c16f839307a6365c0938ea9093e12940f18f8f197a1f843e2870324ca49820f1c2e724ca4ba2093cd9703c60ee47b182e70b4e3dcc0a992e91f1e049c2e7926f0aee3e747d0920924ae129c04341279b2e0f4c0a9848d0fb61f8440587c50e2a1c0c0438003024d129e38187c50e76496434a8fa287730b7c0f183d3091a4b7c6cb42df87a612346cb82e70b923e54203838b0b4a01541e187910f8a1f849548fa1244a46642b98f8f072201241dc41e387a63dcc6cb8f8523220b7c026805300a2013c7b18ea91cee068c2e2825d028e078a16fcf8523220e4c6cb815d05ce0f4c16f849f094e12947d185a325d23e3c65e87e10f8a1c0c9304cbd8092) (ReplayFast.packedGroup 6 0x413614582f2906743c47028833005600bc98b8faa90674c9c9948235213243c4702932d1fd616ac41986fd010e0f5496990830b6e3e3c2ea8e910b1e092c7d5932503a120ce84c85ab1066413499482350c664c440e88ecf048e092c13e8e91045608bc03591eea65b20cc826908d264e4ca411a909921e238142dc87e31d224cb404387010eca114484183f125763d8c2ea82c11f56162c188829f21394cb62dc83d525a63d8c2ea90831f5615cc2c592bb213a0b0414f81b1231f463c1885329a1e23814029804f1fd61f8c748483380824ca47a69327046a43c47028281050602d499688331062270c06f819b1d22272c06b82610a5a00a40758182a65b43c4702822b1f5600bc85a8213264e08d408381631d9e0144350909d0b0a46a4398924b010e0f541f286e920dd4ca6846823526514cae2d581d0a6530a0c9938d431e9a4ca40b190f11c0a084c1158fab005e0a041bb927902fe060c15580ed23be14b408f843708ca11e483783d525f54ca64d2818f13854c9e8788e0502b23d32992d0f11c0a00bc39d924b010e0f54969932521054b4e8788e0525a60f6c022906ea64b43c470285b71f1e4bf4748479f85ea0b1c56b4235a13243c47028d43046a00343cf9097264a394c0218fab03ce07c47f59031209a16e41dc822f05054c968788e05264303847a650a187e23e3a3cfc00d001e43c470281ef03ea3fac8188fab0086394c3cf908308a23a4412e80d88f3f43c4702879f264108d684c82352142394a991c5b70ba94c6698f83b90aaa07040df82a9044a095c1a182dd22dd42868788e052632420c850932181b63a4298fc229056606ea98ec3ed076d42868788e050f3e425c81887e31fd607ac82686a321411e7e03790f11c0a07bc7f5879f20614c668788e051a8611447489319212e07bc0fb81f51fd641348188fab00da09748b78e5f05ae0b742aa81c1037e0acc98dc22506854c668788e051a8640c43f18feb03ce07ac7d5904d0b1e07040df8229044a0aa41a1826105014bf606f8f4ca5a743c470283d507b64bf211ad0f11c0a08d47d581e71fd640c40fa90970fc607c48268d9721324b4c12d817ea5a71f8c8d18e9100ea4b4a11ad0f11c0a4c6c82682351fd607bc98c531ba1e238140fb9319a062425c98bc22b260508d66a1823520614c562288e90846b08d411581bf246215542ab82a90772095c00b81dd04220b741a14235856608d2989c06701254c4602e82c725c94c3e2cc81c0a5ff00dc1ec92ff03614c368bd87dca617138c25653098aaa454a884c35b22114c1e09891d8a60b01940b28092a607163c0df530186321aaa97fd1670fba4892878d0f1206108d611a81baa5fb4234837858d0e2d4bee2c391a922620e8297cc5b90b1e1ffc72f81c121d606fa97bc59b03814bd619c8240a5e700fc1fc8090a5e3166c0df52ef845606fa975d25b092a1bb6376878ea5d301940b2808ca5c700f40dd529580d24a52969c451210543c601d90f11d9e49b603281daa2f7459c0d850f19e9a048c936908d21e2425c1fe924508c943c69699083092a048c257908d24da3a440a783dd0b4a496c878878d0f1e000c89a915725c60fe483785792362106c8bd52e382fe0ddc0688b7ea5a7423401d806925a54b6e03483f501214afe03492bea4db018c971904d258e4bac7f592e924da00f47d581e925b6425a975d2e3209a018c12e816709494b8e93680631a864b8c7d5803d25d6425c0f68feb03be09742aa916f037e07041458229044a4bb61b98342a5d74b6c974c06325cf00ec04852e383e6079484b87e31fd54b8620d8460a5bf00fc1fd8090a4db018c01d809107aa49b483783f9211949b6031926d212e024496dc3fd211949b6846926d2106018c969c3f3012149b63f485a524da46bc92d81611d9d49b62bc926ca59f099406c52cb8e5606c27d0c037074206c423c8fa0a58f059c046444d8b4e07bc0e84447888e139c22652658c664b0c7cf801f24c94b0e2d880610c664b0c0e8514984d616fc8a4514f84d6453a92dc05f24b54b161498580a583083c2b852b7892e19da959c48907754abe2af8604813b179404e8210a553199c245529f8b664a9294dc29706354a3e123918ca51b0dd41a1528ba2ae1e3a92ad28509264952253c05d094d4a1e2de913ca4ff1a447bf527b86f649de2998184a4e315e42e7526f8a22110a936c7db244949ae2bc81d2a4cf44d43ee9198a4cb0b040a452638aee173a930c4971ef9495e19782f8a4ab1e3c8ab84cea4a7019c0485171a2e23db2928c4ed0a7d493e0339168a48f0c5c17a52458a5a060286bc48921ad48fe0349154a45301a489952238b72175290fc533030d482620a80a4a40f32ec27b51e58b121752218c09f08623bb28eed2751f3d472e2d985d50dc6447a8dfc373242546863718544a33f0b0434751938a561b8c2888542a2e33dd40f68f5aa2d3097c8a7c5bf1cbd0f462e283d0a26716dc1e8510d8a02048287ed0f725cd43c602f9254a1bb014c8e550db87c2493a856c35521590e7e1c4839e8e07169c38150b180a6464a716c061258926f60f6927a903f0d5c914481380964792406c1a3229d20261ab90f09007063c858471787221c5a3fac06d01211fc601c808c8fd3018c04647e787ba4aa23f2c2c9255d1f6602e8e2c8faf018496047cf833a)))) (q (q (ReplayFast.packedGroup 6 0x42762d880610c664272a2cc0370b0e46a28e9c01d23a5515e8d891312351515630280bf0c0d514e2bc91b0a8a30faca26544fa2761afaa26c4350e31512e2de862e846f010c11b5449808e1222a23c04b091108de2ca8237037d51162c49322a77f16ec3174489845a4efa15ec4890579425e2db9096a88700e4048544185c245baa1fc50d06b21afa1e6c075079950f63a38778a87716f495254398d0612a2716c3df1c594ce60a98495267150862c9803f07f25082a1bc5b923c950d609e94338d160bcaa18c427070d4f8e02393e2a85f1234a14542d88fa22ea938d24b0fc249c2a15c049245950a602a83c2857b0af408f542787220e4c20254258b46173aa11c1b50475508621a83b6a83b01540f8941ca83f07aca0ec15d010d506e2af860ca8330b24563541789264ce2a09d413035d50568dc91b0a8271cc49258e908ddb124c376928485730ae40de54118b261644245540f8a621a2c0a384aca81b0d94168940b87021d743bb54098d6a178c27b54078a2e028c04d84f7066a05e2a02c141028a00a29f1c2bd27c5500e1c883950885500604080e6a7e7080c06893f2a7ff0dcc298814703054ff628e852118094fee20484010b6e44f29fcc373026a05fa9fbc531026e06029fac531026e060a9f9c36f0c4a434a9f8c373028605fa9f7c51f27db14040c893e727d71ebc29b53e98e221f42111c4f109da12b210fc223063e087a9f3c355015a05ca9f2c19110ed3e9e8318df507b641da7b3c6e30dbd366e6cd8fa703de3d9a9f1c599038509d6341852f0db909c613a833904e14f8623587baa7bf4e3c35f53c58d1a4f129eec13b02d14f6e29586e327b30de436f53d7a16e1b229eac0a708494f4e3a5824ca7a3170c0ee53cf8406207a9e6d3ad0a8a14442304741a762094c3a58740a79701b48b753c9838e093a9e3ce7707a20bc29e2c13d05e54f0e2958540a783184477750c18c3643029dfc595037d4d26129934908b14ef628486bea77701c48b74745869e0a1c17f81ab05421d1411153b98bee3dfc819859503794ede287934ea76b0db49bc53b38e96094a9d8c20304411b062ff85090d814ebe2fb93a6a75b14ac3718540a2a314248a847458eae1d129d5c699095d4ea62068424a74f0da49d2c61b0a4e20729d1c37f27431dcc8619378a417075c905539f86d21b229bcc52726f13a4e0688e92a73b0d4c32d86bca6cf207431d84d926ce1fb29cdc5e904854e66184837ea72f0e642455395a29e0bd29c9c68b09594e462768448a71f1dac40c47aba1fe1af237cc6f90f554e361bf938b90221afa3afc75f05a94e262788448a70f1afc3b8841ea70b196c8925383a28a010405a80f7005144961a991250d794e062df81dca6ff203c3ac8458a6fb14ac29f537b83ce3eea9bcc61b0d954dde86386b8a6eb17a435f53738fde18f29b8c46f09554dbe0e382d2a6db103422c536ba4a211229b4c61d10394d062ac9340a1834304365481d903a1b2a9b3c79708494d9629690d8865b0a1c0e3832d0e9e093a9b1c5c124854d86293935f881a4d6a9aec6250d95449689282a4a6b71b2c3d18458a6b30cf411e535788de122a9aac7a308b54d4e3b58826a6a319bc364534f8a5215029a3d34708414d362878540a697447c94c53498ea61e9a38dc71b02bd4d1e3cc8724a68b19b436447718ee2206238dc7210e354d0e11d820b0c094d062b38604a67f011c0dd533d8a2605e299dc07322a94ce602983df0b62021c8e183c2a66f163c998c03d037d48a61fa9228a31f4c8414f918ea0db162c2c6906ca1fb00dc990913124bd120e272848321f9432e03590caa56303bc01451498b620742076c0ed052940c603691489d23001c0434235846a3a44958826520614c9e1a7828706d6080c98ac7130e9a094a97ec52b0db94b26132827ca5630a04818527d80de1ed21e5c03102ba0f2c92f521788b21bd43de514f80da453a902d24b0fc247562d385cea1e3169c8cc509da3aa074284cc5612591425e2c692b09d9f166c767508d808e4cc27d0c5871f41420e72f90eb0ffd41be0238599057a07027f5c59b00960eea7a6c5e504213a467a68e909f5700c40434e538b42173a702c0eb056e047211ad0f11c0a08d47294ecf809646ea419d1af24b5204e21484f6846b20cc84b90f11c0a0fa481890f11c0a08d40278e9100a63fac0269272846b4c9c419909710263eac2bd8ecf2132168411a90f11c0a021c6a1d24b24f9204e40990831e9a3a440218393034201bc04d802901da350c06c83772062485c9024f4da1e24bf47024ecf9026420c8788e05006241bc0178fab0b3642341f587169027010484c9315213220cc84b85a121e2381404d8f4d211a427499b802f00623eac837843723be204c035925b1d9d4cde7a6909d013643c47028055213220cc84b85a1046a056492d80871d9e1bf403580d925863fac12e9030a13b42348788e0500aa08d43c987910e0a1f8484e8159010d42764199097046a43c4702802f00623eac837859b086e0eec24487e7213920ce4199030a66b16341fb8716a1af012486b4717808a1c5a999c4250f321ef298ec58d26394cc62c7932f856e0702996c07522e54c8614f9320a65301cc39953258b0e46c2850c5b721414c862c281b0906743c470288331ca74c84729531787ee1752969c4130bcd) (q (ReplayFast.packedGroup 6 0x39aa69c3850eea52468629401869a4ef29cad3bd144919ce3588379277a52449ca94010ce5532ea658a42a803081c1bc835b0d6243a41548243014e51dca008a428ce7081c1bc835b06321ac44db850d0ce605caa66c6290ae15246103837906b60c643588a2515f602040738673814e19ca9cac20706b60304339d0e90552090a0fdc5e103f619ca485c517292119ce5d393950ce62d8c2f48ba722b61de43f7890a977702c49d446738bd20d34a6a8b23296629d433986830d0a2ef45cd836507061dd43bb90c50e3a1afc2828bbb020e27f4182812502be020456946738ce62edca6a8b23296629d428c83790bd20d34a6986bf0d76533428286510b122eec30383a50c4e122c2759184a9ab19cc5db85e9069a243448886010c064ad4a6986bf0d76533427c85050ca217445dd8571074a11c424554d3902e1fbc175c53305d5533635d94c58ca21aaaa50c5ff29414e56a668ba7069a4e545b194c522b5534610592d2a72b2e9c9ca94cd964617dca61c2831e0d4e561a68673176e4e54a618774a96f1abc35485d325694e561c2838306ca2e6c3428ad3272a0c3c4fe4673869a17d49de881710361fbc3be838306ca2e6c299868505d507ee2f082fb174e0d341c287750ef243143f793bd176e07ec2f486bf0d7613e4282865117760e9424584eb0ce62d8c485c61f0c7519ce1bc82eb0d32172c36f42eb85d6172e308863a83f72e9c1a682fb070a1dd486293bd176e1de43f78743296e1a7c34c81fb164617dc35f84f90a0a2eec1d2848b09d613c422580a7276218ec5b1861105d507ee5d3834d05f60e143ba90c5277a2edc3bc873f0e421dcc3a594cd16c60d9c2e58317216a2b4c1408b9b14ea071c28681730d7e029c11f81a903f207ec06d863704a9172ea6694b70d461a6434f831b121e242c1608ad305023c1c7858f051e1a17c42f585cb0c8219cc3e187bea99b52dc3518699174e0bec1c287790e1a533418b8ad306f214cc175862927ea1dfc8be81850ffe44f4097816501aa09948d69177080953361bc94cca99f0d7c0608240a99b27f456994cb81020394a63c0cf24ed52dea6394b7164553261408f0ea98f2e9c17d8385069a53163ba90c5277a2edca61c721216a42fc53a54c18c4e4b4aa5fc68528fd52f630880cc8bc317845e054bb869a454440f881b064a52e63be8382a9630bec1c252ef80864bba863c5f5218e4ef2a57c4f108854ef62fa93bca94f1dfc01453e78a1a4f9aa4fc3a70b39178660386e5294e52bca4f94b116b652cc5568105146217845f48305050640022f0c35d0bd20d341458113057e309c2ca85050c0e1afc35a85e110360d0c3be8363070552ce877850d223a4f9aa58cc07296228c4a598be9060a3c72a5ac30f070952c62f4834d0d5e1aa42c48b0929622fa4a418775218a1afc082850d155952c64d1899f294652d435a877521d6456c5c9549f869a268c4cf86670cca1984a4f8c271032206c393877d22b60e0c5c9836306ca2fa414581d90d6a1784875834316b60d74a448aac83b315c4a5181d905e152bea5894aea96f17dc7a754b1980e52c478e54b3980e2c241878d05200243ac14054afa966301c51886af0ba652dc603836306ce0d945c98be9026a52baa5bca31069a0e0c3ba94b5820a523c55654b3980e0d34332949f10361df48ad8383070a2e4c1b1836517d252bc09a8a3129630c3c58454af8516268c4cf82f329461ad4875916516b652ae2fb9032a94f301c1a682fb070a1dd439090c52956309c2829375294d52ae1a683850eea1c84a5554ad824a057aa53cc07069a1414a5386bf0bee2d6aa55c113295342fc55654a786b6301c1a6850529161afc55685f51842030415b94a5847e090c1038280a93f1944333949f0d79528e33f86890ae152860588220a93f1414613549d86de4da2241c4f1090551c61ec9470a4470ff491152758b6249d2a0fc053283d50761ef941ca82700cca0952ff8b0e4bfa935c3e324d50b7e00782dea9370dbc9ae54998aee50929e2c375278944360c6910ca92f149c9f9531786a20482748c02d1d2143c60f690f0a5f7163498b416d806e4bea074c16d01d14d461b69350a8ef0d64a3b527380da49caa21c06928854c9601b9324a29301848a442b98b320ae2836c58920d94e76282939ca5270f9494946c186ae1b028d3d0ff234d4ace2cb92b2a5e3012c97843d180ea0f427c2c04b1f09525627e8536a92714b42a0549182f2026c8a1548f86b2523628687210241522e282835902414d4629293508dbb14ac1ba86dca913141c9f354738a1651caa43c373051604d4189868505e552161bd8184a9070c0c1c253958a660dec8c28317026a4e5490f4e679cce1b22a40c36926d151fe299837b0db951f6206850309c151ee09a947986e60bba9acc35b26b20afaa3bc50d02e551d654280af17d551ce0578172a56b1a0495a521f86f6487a21ec03d091110be217843d09ed51c6018857921b616942bc922500621f743ed9135235e0e8425c9428a8df051c818546d86421ef2a35c02f0af6436a226c0530899510e1f994429f4344d48b38fa0a5670124959546987f61272a33c0370b0e0e82935c1ed24d5519603280eb02c2052293ad25b24ea4c42a31c5bd0c5551860069152a8bf084c3e7545d858e074aa2dc4350c09515e2c3803728ad) (ReplayFast.packedGroup 6 0x134c2828b8b2a83034422c553f85160bcc178953d8b7e54ee0388e5eaa73082c1a154b78cca52daa9ac34d272a0c145ee5529838e0c0c7d94417841618ba0ebc1d70bc207eca8d84171e15543635f92b509f243da20bc0cd0d0a1a0434b86910da2179c20b952905065432a99c33d06660afaa97c0d5005154361bc877f2a5e54342ae855b067a0ccc10682bf008e03e4014552f86f2543419e8333057e011c978913d011a1012a94c0cd082e1a4414186850d020de4a94552d830643ec0a45529aa1a0cf419995228873194433384388c9f0a3c32744398d761af42fb850516a5075e2f081fb2a36189c20b84390d9e075ca948606aa4f290c4db830f1df93996135927683af17840fd951b08721b3c0eb88db8ba654920ebc5e103f6546c21c86cf0c4e18a4308841706f21ac40eb88db1cca1aaaa91c2bf008e06fa732c34d0b920a0ca93810d1cca17dc31c87ed0fe643143be94d50d7e520c2828be09ccb2cbc55d95352905236e1a686510cc2236c2fb86bb0daa206c2b8877d125e0d941c148db91b6237c2b841d78d9e548c1bc828b05e209ac12f81d70c52105c1ea86ab2a4e052c9e2913d1cca3c34780805b24a9549ea6c89df15760c3c0408ff707fa36daa91c3790d9e0a2c17881a303ae189c34e866103b2509c00a9487011939b62c885890d5d10e61bc84390c4e18a430884171cda174c33286aea9832cbc18289de9cdb0d3435885330daa15c446f90f70bee549a36ac8db221652cc1ae88948bbf17dc5a64439851e198473644178daa105c1ad80cd0bbe180c30085e706f21ac42998f0b22161a5c34092b5072243dc21c873c8bbf54bc1a685df0199529e32886670d7a3aa42828aa48bbf081ca60835b06f21ac478590eb22161a5c340867b256a474c497942706ca01dc1c190830ef209dc38680cf01c9105e36a84170bbe15542c985890bce118c39e45df8daa105c302855f0bbe535c2f386b10a663c2c34b84630e7a1214a914cbd829a09da20bc20706b6105c2ad855d036e090c33282bf051a529a2f3c6831979105e36a80cd0d620de4103835b21d643a4885952d051a0de478586970d021a0c95a85e7082e118ca88802901ae49daa96c34d125e260446293bd1022520aa91c4630e7a54441dd551d851a00a236ac3790d62184431486272a3a548c36a95330bd2180ca8f90f70a3254b2a99d52f06f254cca9bc265030954d69b98778aa671ac41bc86270c523bf4875951f2a6324bc18188c4aa475474a9186032a5f06dc2e98665293d548e31386292a4554b61a688990a1a4322a91c3790d6243aca8f892f2a462312a95c20706b6030487482ad04855476313862906f21ac4a6b86cf2a3954a62c885890d55549e27c90c8aa3b1844a8e95270ba6547aa93d51f2a4b1994355552386063c72a90c6650d4d547e1ad90e922160a3c2b8551d869a5472a53c04106f214cca5391df0309529e02080b5294d54767778980aa3707ec12785e0a95f14541d294af091554661ab850d27ce447435f55178f324ea2a8ac35d02261f343bf951385be03f401455118e7a003401f913d080d1bde37b877aaa1f30648a88b52aa1b09bca808272aa17104c20a8210aa13083413b54ffa9fe05e2960d10b25820d0aa83c04326055416299818305ca4612a7bc36729ed540e0378404aa0301b43ff54ff8082031a8fec179008247f2a7ed101070953ee7328ae916f62f2c9e594f9838e3ba2a7bc36516dd53d61478342a9e70d0c885820b0ae1532e1ad94caa9e3060c0c2806b01b153ae1ad82a92635539602283baa987007c0a4424f849e539459d85f72986182c59d828329d553961278319062a2ba450a8bcb0102538ca7254ef80c6487aa76c1c71f8953aea758a8d015a3c0c21d8e1aa9d70d74a74c51902f210ec78154e585022dec0e394d39af252b4774473d88121cf41ff54ad80ce45ba339c359217d07fe386873f01ce07fc05381a904850bae2fa8f3a849f19cc2f4834d05f60c6418a83850ee61dd43bc87770e9643143f7871d0d761afc32884f90a1a1414a72869929a6182c175824f074a044c24589b714862a042378081295a2aa2127c34d29aa2d4c5f08b8b06ca080c0e394db049d539e3089184a9a717a41a682fb070a1dd486286bb0ca21afc284850d0a0a13e418c94e30502534c4db8a43153e2a9404083a5091604546bc84eb06f64ba40c154d3869a0bec1c28775218a42d42f486bf0a0a1424a6954e5a9ba5324a71c6b106f2538615590e8a9bf118c81254dd85063c3aa6bc4631e85532e11e88d985520d0a339c34d05f619cc14183850eea1c8486294cb1e1e1a7c34c86a329ae236478354d7869a0e143ba90c50226535404083850eee1c743bc870d06f6535aa6dc6111e1714cc1bd918491b317dc2f885eb1e163c3478288dd11b2295c32085a3291619743fd87bea9b317dc78354d781ca033c29981870246057aa6acb01157643b628290eca9a7044c60c54cb8632277c2fb94b30d7e26dc2828113145119ce18a8319069a0bec1c287750ef21c84862870d0ce60a040fc94d31e0e5354787869f0d463c2c78286b70c6e3c2436b81212995535614089cb13de28240e38f0f0d463ba478293810c6e3c22a69c0c1056e08fa0fcc3850ef21cfc3868775218a0d349ca94d315f62f745c38081038e07e40d4823f014e))) (q (ReplayFast.packedGroup 6 0x55ee1b2830507011786a5485e085a30d2c85c424d849a0ca4168556d810635e2a93d527061e0c1456e552794120c0c4e546758102021450e45e183fe0a5c33a85e12ada1b9404a8d8a8ceb549ca718674aadf0de4299877f030606140a482650bcd19d6ab795270d6243aca9386b106f254a40ff8674aaf302046bd467586f2091c299877f030606140a4848d0bce1a0ca3782651e1a3ba477e82c90cea16bc5048807061e202c0e75527aaf2549a2a7c53306f6153aabcc28103fe0a5c0eb9579012a26dc88b8a42aaf30d2c17d9577870a52343ba5575936e0c14540552783fe0a04ab795270a660dec0c2957505161a14785914f05e155d61a594f72ae70e0cab8d48f0ee955be0ff829714621784584956d012a0c3c6bd556d946217840418c16aad7033c1295569869a1af2ab3c68d23095596292949aaac718c47aa5561851643ac1b886b503b1557e2dd868eaabb118c2fc8f3aaa970de4a9481092a95547e31486272a3d556e0e2861104a955661bc862904de555e2e18f0aaaab0de429990f70ae2543c3148276aaa7118c7895551815e42aa102c2050c2a094aaa7c339048555361a59472a6eb18443368f0a83ff0c640ff535d89ca12aa562c52726b924ae658910a83ff04140ff44178cda1aa20ffc417069a4dd414581ff06d224ac1c141ff83fe0a0c14b8ac4a6eb0d3485c9374aa97543c93b5375852e075c0ff8465069a552caa6836507061dd439093e726ea290aaa6d4b31501552e59793751575551609d83c7095d24ae3b990c31255520e27284f108954dd61818f12a68b069ca8e41ffa95207fa495c371026a0bcc293934483ff105c4958105052e075c60b86e5040e0d6c556850d26ea2fa458485cd010a07fa9baccb121d507fe1a6948306061dd43bc81ff218a4dd2495c105125532f688e94769257105caa2948706ca0de4358820706b60d344958a81125e143465e90e90c2218a4313828f219215c42f481b7047a099493b55498606290aaa3d0c50e421434a3b86bf014e17a48845545869a0e0caa28774a723138c9c855458e42105c1bc86b12a520d6c1a6910b021249dc85f88992a1d105e20b94a9869a42e220bc105082e2e4c8ad87750e420d34a5455398d6a54e2aa1c35b036e199415f46f78dee0392173c13305cd54fe0318090882f105c13f82970d862b160eb8ac4aa1b2c54a598a68a20f17dc101821c958b11947814417aa1a14cc1bd910729ee0a5c36181d7069a105c5c083830ef21c3407280851589105ea9f841722b5533e1df8f2c882f0dec29995430c2253dc3b987750ef21d2c39090c50fde094c100835b069a0a049de84172a8e533aa9fc61f052e1b0c0eb84650502407aa63c37b298d54361ad828b2a1954be1df84549d1f0efc747549f8eb61d2c0e38303293d1dc628686be83f7075c0fd85e12a361dc2a8cd0c50d7d1dc63b88b3b0bee54640828a8caa530a3487455178a1a0d64a6a81208ee314cc86c8770a96f52dc95a54ed850253b23b8c37b12a6255c358877121d20a3c65e86290c4e15c446d862912a6255c1bd86b121d20a3c31385710d9e52da65ec37b0d6243a414682070a663c2c084950f197a061aa87c0d72a5d1dc65bd80d1050253ea215d1510ee210aaa86c3750d6251ec09a8343243e082403680d8a9ab4474754549fa6de0ca412653d3830a026ca7853c98a6643629acc36722b6080c9e9877297770d0c406c1850e7b0284a7846d581fa043c01446d3815e545a368d101070510ae28485ff177507e61ad833d055a08ea0ebc1d72a3607ec2f081f9019a3c2c340868526b209fc215834d29ee0e0c3ba90c503ba0434a6a86d10bee52cc35f8505020a2a92368cb152a522cba215c0cd26b209fc78586d30da21a4434b86b10daa1a14406834d29ee0e0c3ba90c5277a1c8420b93c90856543c1ae82bf25e2548ca4783430aae1654a9382112a1602dc225442b8d6243dc33d8683069a0a34156842b09ee11dc08990bf2a4d10ae340868308264ad41d3949f08561cf2a13c41529e14d6678586d30da21a4434b828126b120368f9880d00da487a9accf0b0d0a0d34a7b83830eea431434093bd284e077420b86850d0207741ad834d29ee0e0c3ba90c50e421ac4885950d26b2533c0db820b291e041444c92b4a84f3c2c342835b069a53dc1c18775218a4ef4358910b06b60d3434294f707061dd486287210cf61a040ee84172a1a4d64aa281b5036e082c95a91d3011a509aa86c6b10bd2180c300950c8a9f20340369276887315542a741f98bc207eca8d81d729921b5c3678611069a07e413f953f29ee0e0c3bc87ef0872172431c93810bee2c545979529157510e61a694f707061dd486284390d55550e818880d2a6b01c40c3550faa4e3bf49f394c0a7930d3427c86bf0bee530477e50ed869a43b440d877d22b62c54a5d8b86a1db4ef45a690ed2a1d07e636b86cf0c220d341ad953f29ee0e0c3b987750ef21d2c39090c50fde4ef4aa185c90ba218e414093810bd207e420b94cf0402523c0828a8114d24f2452154cf8482029ca3b94cf150229a4a948a42882f2f745c3952915f507e6140834d29ee0e0c3ba90c50e420d6c0fc84172a8907e6a9a81f8aa870d3430894f707061dcc3ac8775218a550c35555478bd218eaaa2d4cf0482549c0539476aa87194433386bd09aa) (q (ReplayFast.packedGroup 6 0x2602a55d5ad026256cc0ff827f019a51fc2dd94ab200252fca6040e78e22039aad9d5ad02620334a3f85bb04fe2ceca55d2a5295556c61b982f0ab5f0a2c97655ad8262566aab7c66d0d4d556e15f85952a4554de05885ff043d542ea858342a6b300ec08c48038262200c52b8a69151a07fc13f8efd2b2e55d4a63935906ea0714ac5550daade1afa401d5372a1a1434401953703fe04c413f8efd2a1a0d9c1a594c107063c3c3b986e50e960dd4a6386852b16556c78555ab86d20e0a10dc20304355436098950cab5302040af553782622deca9b8b3aab3f20441c1559b84fe565e3728f0eab0b0a2cac2559381a2187c3785537815a080ca9b556f89a61b2a913c3570d82489ca5055638a62051c0c3555986d60dbc5f4554785861d9aa9bd3e70e4a1d1c40454d5a9aa4f9a6d6c1f31f753696acd82f29b1b36946c681f31b593c56ac98d7b1dd607bc78a552b8a6643da75dc5b31d7553ee392870d29f30344071536786de18749b354cb8a0e04829bdcb7b01a253ea7d3cfa71eea4dec6df4fa79f4e07bc0fa8f5aa6b7149c9ad54a785160dc41a154558a0e0d2c090539588c63c0a09cc1392415420e6e48fc503ce3dfa7d3cd8f03d2368a7cec5bf0c5907f62988145030d04c6098837703f9399627680b50149267e1ac947283fb04c41bd81fd2ac6301a327c4730cfa198432741318262267c8418f9d1cca552a7ced083062a420c7ce899f0262081c7d385bf2b3e18aa7d3c1fd180e07f40988f9d040e09cc5e5836d1f4d420e098899f1f3a420c0fe895312ae04c4ab08f9d0262081c0fe8c0717960db47d382730dca2ba4ad59001020a0c1c50a4fa79f3a04c40fe93949f3b267c098825f1f3a552c0988f9d133e09747d382e121d6448627781869f4f07f46038f9d17960db430d94f89f3b267c098825d04be3e7490f814d1e153e760fe8131133e254c4ab95610dca301c12f8bcb06da186c29393792122353440e8821104a118c2f490c50fde54ac31e8a8d0b920d64a5386ae933f04c4103953704da44847ce81fd12a6255c1ad829701ae567ca2a86b12ab2093c4cf95292996454c5f88465036e16242c9950f047600e47d385cd15d151564ab89532242081c1368c070c564e542dd945506da543c5e5828d027e0be2a9bc1311f3a551c29995372a97033434c8f0aaa8f07f47ce8c070dca569c30894f906da0c545e554f983fa04c4574820706b6149c9bc881d104a17a43868319142a020407380a7056e090a7cec131040e3e74136912103fa254c4ab835b29f21ac44cf9529036e543c020823aa9f307f44ab895302623e74890820704da301c88f939506da2f2c14582f10b76551a9cac95312ae4de441094f9151a043c07e950e9f3b55bc0fe813115d20d6cad4954b05164e54875947b1f3a565c649554b826207f4aa581fd17962ba4ad58105142a0c1c78e55ab9796301c1b68611151a0d649bc8821104a43143f794a70c7a172435755a9aade07f40668c072b4f186c7aa556f83fa04c4372958b2a971ac4a94895312ae1ac4aa5956eab3f1ad42ee94caaa8f43ac35986b50ae1420e10386b12ab243ac841950100e2487aa2ac55f0aaa0d6ca2a54f986b2551a9cac28b05dd04c6098939503fa2dec09882812b3e0c54a7c8bcaa9df0194a7755a5838e368aad1c0d11ce556860c1806b0309567640790c326a155fe61d8cdd03ee3392ab6ccdd199207ac61d54d3808208fa75dc5b52309397e1638eba826307f4140813106b6255c5748c911dfa534c14583431cbe5672983c06d27e1397e77e94d300e2397c2dc8f0503e607dc76a8d79036a4c1c7ce54d3838a0774a6985b903ee3c12098cb7b12ae2ba4a7c8c911dfa3ba45e581eb05160bbc6bc80651f3a04c4ab65395862a4e526dad57f1b69567e0fe8ae8ab3b0bcc0bf959b8b8601b472f559988ee13daacbd595044a0d0c61a81eb19195656aca81f103d63b4aacacd7703ca35d2ac9d59303da07ac6c155939de607dc6bb471b86b21c6c85f556b8c3a17d440e8eef0c76146c18f87eb030a1d2cab544a580c61292ac7c36f2b1d56467e98db503e23daaac7c6250d8e20943a7957cab170a2c34282f0aac72dec30e86e52ac555e60328148aadb0d6c1a1810923b151560da823d28aa08ea36dd38127a21b6aa8fc01102912eee2998bbaa9c7019c3ff5395a2de4f2c038817ea22f0f542e7499f86f2547a0fed4a903f9178623e903e83fb267c17d81ff052e075c0fe834d0bc202541c287750ef243143f791172b1e0204a7186e51b15267e0fe81ff272a206c3be899f07094e560ff81fd272a267ea93958b21d65584358899ea72b07fc2f0829703ae02540fe834d070a1de43f791172af2563a88bc9cb14624e5450e86b106f254ac2e685e90c7d07f60fe86c30dca532239fc123243d07f60ff829703ae025414081fd05f6549c14595430e7e0c3cab68af28e7f0a2c04a89cb146228741ba8685010a173478582f11b7e16fc2ea41fd850207f418a8efc83fb0e143bc873f03fe0a5c0eb8095050217840fe91172b1f2bcc08984c5160107f64f789cb141228740e380850b9a07f2ac6c37721d1562e42d830f1189562604a8d78aafb1894abe55878d1656160a382f2ab071dcc8618ac4ab0302040418af2aaff36840f48e00aafb034412a55618516550c87586b32ac1) (ReplayFast.packedGroup 6 0x4c405294dd03b22e9c1b4834d07061dd486293bd0cff42d45db41d98262029453a83592bbd0296a6e96251e1e02945f495e7151a57a49da40a5a9920ddca6e8207014a04d418b95f722420cc41a28231045e51ec17995dd0346097c12e867f25a6061c0ec84e309da112422583a708c957deafd846320920c24546958917f14486a6495fb014a448414295f706122a34a4785270c3620843f686c50c7a19b42e486acabef579c052813529920ddc546861b0a1a4474828904917fe09942328515030e0e94275848b0ca24492052d4dd2c4a0292a93c31b2a4e400216cceef15f50296a6e8f0f05020ddc09895fb2c6a3c7418d82071962186c7aa95f71e860994afa846308ca05fc0c282d909c613b41a19279014a08c409f83a9089558d6184830d142958ce0f48df4ac630db4ad953b983564ee2b17d47b04ba4fe2b16d3bd216a3082b15c24b1f890a961a382a4ac5318c48fd56278b4e16ac31c5625a16a535ab11c77321862aeab10c34d0d7d587e33e8473095146f62e091bca84f13b4a13561d8c4a4db2b0dd39d020e2ffab0cd0c527790a6e3a1871305360872848c4630bea4244b0bd08f223e471a323c6470cd5177e2fa85deabf757ec5748a43069604c4569850d29fa272c9e48add2c2b0d94ab954fd861653f498b50bf86a242fab09c1c1047d58460519606a8170bf4a0556078a2a112cb038448ac1f1654302560d803e006406c560b8d064972b04c6852309581e1d28464ac0b0c0416a44db84a64d243a684db0e25580e2f4823eaa3f0d44a8f9316ac031a3492e558986b25622affc041022d57eeafd8b08abfb193423a8294abf7290caf48abb15d10a8e14382a2a20b0da4882540d850e5032afcc4651e8556de1bb85650ad618acadb4be982622e6c5408bcb06a22fa2a06c2fd281957de4ab852706d21b2caf48898abeb15942b5862aabe7007c00880c4abe3196c2829124ab671494ad955ef86a64ef288ed5cb223a4e72af6c53124b953ee1a580af29f651caaf5c30b25ba4c5aaf4d48f1041579e1a990b8abcb00e406255e385220bca387c70f070943761ef85b121b92fa685c8be8abc30334132927aabbf42e45d355dda172255aab3c3752acd576e2db8570abb3034430f8458aac70dccab155d786ce0dbc6035559aab22dbc1b68b92abab2cbc17e8b3aaba71ac41bd853324f6033413a81832b4205240788f4d868609a61348f4caba317dc9d251e986da19bc8f493509b4b4fe409a8da528f5573e11d859504a91b4e36988168b03163c0e042938526197c2c04255807a0702128c255064a0942ae6c68b027a4aac1e684ae8e7f1cfc16a540ba8161f12331c6630cbe200aae5c351299557262869384ab2f00ec08b5589933e44749de5575825e0a52aadc04b25ed547e39187570541533ea678b9b06122f2aa67c2ff06062e9aa66c011003202329e3c6630ae143d61cb8391091543b65e595c5180d2aee1b49378903b0d2410e48038c4e533233ac1fb2a3e031a110c3490441093e006811883f7005c00680c6826304c44018377052e565c36185330306093c0fd867483ff020c07241d786ee556a098c803052e07fcacb86c324f604c40eb84651e060ddc12e958a826320740ff880306ee565c93d80cf290e04c4145814321da0a0c55d481d90060ddcacb853303061b0c0ff828b02864ffc098829716762d5c0eb8465278e533c5a241ff90060ddc40e86c30d6214cc93d877f030607ec0ff90f506ba562412c82650686179c1468148a1eb07fc40e86c310060ddc299818303f649ec067829721da075c23295751e2543b687a8a8c83ff2074361880306ee14cc0c181fb02620a5c59d90ed03ae119478941fb90060ddc14b93f503fe07ec6018bf108ca4ceca67481d8dca3c7440e95c92b962fa2ae4c13121da0d5c85c95c917952076098880306ee4fd40ff8c0316762f2c603852506da186c2fb881cab133bf41ae880306ee10acac48c9122165734182892f2a262f72ae6c85b2a262892ac4c95712a6544c5fc555ba502035c94bc06502fd2aee401813106ba4a0494b955b1af23c1c2fb8aba8ceb565c3618131052e0a0c33a9588ab2f04c41419596aaeb52ccaba55cb980e0c145185527aa4e2f2c50a830715d156e60388276a2430dc409a947b04ba448412b555bab72556aae4c1311676571e2fb95c586da4e92ae1c20d016e4822ae0c36506f9482e10b86ba8287050c90555bf8dca4002adec42b17f156ee23283bf201d56e62c88606ab6f06940d1826eab6b165430355b38cde1b3294bc6b5252d56b623795818a2a0e94245551b8abe181a09fc143027e00a2a7ad37b00e209b2a60c6b329e94dee139826d22eb16fc3ff480390060c5409882792b5a4dec3618803052e53026bbc51522e935d66c18d7703d235d2a74c00d01b1530633a8d792a36025233ad51b0cea56044e54f4d81423d3255dc9df01022aea9bdc13103fe09e49bd4e7f9b7a39fc06d8e38a95753bc04750eda9822cea5a9c3490705200e09894e929561ac4401835d0a660dec88581132b422d4c101881f2b66544c8768bf896a704c459d81ff02621b0c14b8b3b13be075c5a28113098a2d4aa89c11306ba04143e69512a9d3200c1ae8131162a17dc089827f16f63c1ca7490eca9571b94a55558786e6561a4bec97d130200a2ad9d0f70a32))))) (q (q (q (ReplayFast.packedGroup 6 0x2b12b12c50f292544361a8910c8e6b018439a432d86d60cb2932c06b24c94f7e1a693dea89f13fca27561dac3a2fb42618a0cac3b131c2608a10ac370db45b352dd86964b72958c68b09514aa633390f5022a4ac4954435586d20d9c1b28b7082e70d540b95289827a4a22b09c68f0d5554661a69518a5bb4b740b956039b7a079c7dc55598b1a5562afdcdb91f6a07ac7f955f78b2e0eeaaefc017001a030aaebc5c50ae14a364f084c7168d10fe21f928cabab05342544fe583ea079c7f255d38cca06dc2ce55d18eea0dfaadfce770301399e7338536ab770cdc19782beab6714841b4912c884f109c1c255ab81de0462a93c1a12a4d40c60cd9030ab3f0da438a55998082477aac1c0a106853c166bc8f0503de3ba2ab5c0bf0092111aaacc045237555261a58172aa4f069411e551d869a56aa306c5950c1953fe2c5858f057d53de2c691baa9e72a9c26189b8a9d353a450884bd17f953a626184b5142553961b4936e8f5b1eb435e4a9b8a0213f427d8a9a851b0a3419f828f2b31537e1ae9345057e068436a54dd8aba15ac306541b8aaa506aa69c19b032228e2a67cf0b06f6532673b8182a9870d6ca794f179dae086478b528d8b2653927e6c41d167d3e1e7358e2101b636027b2c0691ebb00f40484dcf807a54fa46cc2b311b13666358828b251936460b081829b1b36646e78d9103d207d46c64dcf9b3207dc0f68d8c9b2336440f78f5c9b3336646e781e503e236326e7cfcd03ce373a6cccf871eca07ac6cc4fbba9863ecc7dd81f71b45530ea618dbf03da36daa61c1ef03d63fe2a5fc137095552de0f28ed4a8170d749e3d10b2a3a0d0a9dcc7a50a6d4e3e4088384a6df0d34acf95688def1bdc1c2535f86ae2c3a8fdc017298540c60cb88468cbf197c9e341d783ae061a3b8c3590e424314a3b8771014e580a7f7d113277939b61a690c6901b145c0bc41d783b20d0a052c1d7101a0414052837b0a66060c40694bf1fde39b456ed4cf15ba2b4c17e8ae89cdb058c800480d814a0deca5f86b103ae14cc7f781832b420ba4078952706ba574c1a190e910190ba61bd94bf04ea05220ecc2e903b133c61b2940a83af02940eb91fb02e249dc4a98fef19e214cc86c80cd24f640c4a3f85bb06f6060cad0867b26be003ca788e6d10054d7e09785bb05ce543c61391d901364a942ab90e52c2539b60dc8e6d1f4e174c8f294d29cdb06e48f380391cda08fa4a9c895031e254a93bc899031e255a8fdcfef1e1d47d600794e8a3cf05940c150eda99a55e2847c03d01193fbe0528d2fabc20a02613d50f277d308653a818f174d1d061bd950124ed0766078864a83af02940eb947f019a1d0418c80a503ae51fc0668c270e8214cc1bd95a121b24fd461085bb05060764313913d1a5e2a348fd90009a5f02940c7895712a6300ca5b95bb17e133c6574818f1485309e05280cd28fe075c098874186f614cc358927b21b2060c134812f0e81308659d818f14ad07662fb8357014a033493d9031019e184413f81d9151a29a454094f7040633c48008fc505864c520ecc18f015a2f2c0ec8b7a8e830d848fa464b8c960a520ecc20306d61d020ebc17129b902960eb80a5180e063c0ca834d155a28c40ec90b5020e308461385090bea3bbc30f8b9306ee4fd42318c29081a148c697846b27bd07660eb80a5180e0654518818f155a04140ec47d38a4e0344b0e475d86da19bcad991e726dd075e0eb82fb1fde423c293875d0fa64e3c876935f019e4fe23e9c75d0c3657443e990b521211d76052908f06ee075c0b893f518062a341ac82fb062e2f2c1b693b50cde2084411911b0eaa1d745748319174e0a1c16981e905413fbe1b4834d27451f4e05295d1216a577a16cd58306fd08ce2c8866a83af08cc0eb908f27720d343e990b508c6537c8248fef020a533c30d82d89fdf4fe4132811a8fa70da4052818f03ae290c9bc8fef105247ec3e953b9a11e075c1bb93f50a4e08cc601938f151a2ba47f78bcb276a19bc410911b218a172475486510d5d3fbe30d813527f23fbcadf9037229e3f149dc82f49fdf186c12e82651fde0bd482893b983da19b488d538f86ee4fd460190b5020e04145fc846317fe2e9c284840d1a5e11ac9c7961aa3f75524540508f850258a2119c1d7014a423c876818f27720d341b49379274a20a411987d2a1ab43549a850ed967617dc876508f814a423c0eb93f921b2033c06a84e326be063c9dc955923f60cc4a6494fea3f74fe4a3d962f04d647eaa64c1a7299155669d788dea7734ebc52b535fa4362cea847c27f2c5108ce2fb95d5020a2c8a0ebc23303ad3946293861b26bd075e05281712ba242d4aef85f503ae17d428495d72ab218749dc4233814a05c4ae890b52bbe17d41b9956b03af118c84794df0466075c72880e11bf155aeab595d796f606544f7556babae55aaaefcbf9032a2892ae8c0a52bbe2cecae885f70c360c9431d86f10fda0374404c7431011577e0ca93af13bd5746ae88b3aabbb0d3417e939d102246daa64c33105221f34a8753b9a6ce3bbc31d80dd063e4332890c61b1ddd433e053936697d3433c1284b5b8276018c0b440a596b62fa409880a517822c246038309068e0e143ba90c52c592fa60528b09155a04c45e08c0706120d1cabb4b5b814a04c40ecc28317822c249dc8b5a814b) (ReplayFast.packedGroup 6 0x5b60f3816d251e07426b9c6970d360e8c2da9049184f0ff42ea4a938b6247424b3c69b0d2e40fc2da83d52ca90e8e34d86970b1a05d454983a3208a0f5c81f43a39526259c6ea8741074605d42c6858f0ba615cc34d86930b6a1a5c7cc8281050635cc12382131c0e0f5c01b9459184e421a703d06120ea0a7c0d6872b0e5e18cc3b2914906223f6416094e292cf1d040ba858d0b121a5c4b38e069bab05d42c685890d2e2a4c6ea8e07a0e20f5c8424dd595260e8c0ba858d0b1e15cc34d86930d2e3e6480683d7006e41148439321184f11f439885f52c992e5e32e855126212a4e2da87410ba60f3a3a0c3a302ea16342c4858f0ba615cc34d86930d2e1d0250dd1cf03611d063a08e0707ca41c23a0c74107be0f9481f815d20c241d47c98e77005e3b248c782c1058e4aec7ec47418bee17d46d08e0d1bca11f4a2c803722610e8e0ba858d0b1e174c34d85b50d2e286c1d1909307ca0f5cb258da10d160794ac88df300ea1ffa1d1ca1b0b1a163c2da869707463e4c0f2900d1fb21f8c92794e31d1a41cc345922908a241821d1ca930bee17d450d81750b1a163c2e985730d361a4c2da869707ae419c5cb868b29c63f8c7f88f6b1cee01a4a2190a10f6a1d047178e791d5a01747d78035058e092c2d583a3220607525cbc3d70ae648a4b2b91b9210d2a4e0ba858d0b12163c34d85b50d2e41c4b2383d700ce1ffc842868b2451286e0ba858d0d361a5c81f83e51bae05d434b869b0b1a40fc1eb85d30b6a594a4d8c29f1b8925a676b8eeb03ce35ea4b3c5d3093906ce01b81b28e833e4c23e8fb08c2f3ff423e8ff283933e2423e8f8082eb16342c4858f0ba615cc34d86930b6a1a5c2e481750e82259c0e48acb184e0c0c5cb41c992ce1a5c2da86930d36174c2c785890b1a17240ba8741069a15cc33689690612072481f9053209e3e2c1b483890caa17d42f5819d27324c943b9878121861b9c30b86c692d32b5c17e903f209e3e2c2fa85f728ad07264b386970b6a1a4c34d85d30b1e16242c685c902ea1d042b98309200240fc829904f1f160e2432a85f50bd6067499287810dce26c47e981c912d21234b2e49b1aa024aec9e88e89208a097c228905092d3079c2d88dd7245241124b3c6970b6a1a4c34d85d30b1e16242c685c902ea1d042ae855b0cda1a141b989b112ce2bd41849001209e34142f085f50bee304c6068b472c861454225848b0082089c117828109d603bca8781d692cf172433686970d261a6c2b985d30b1e16242c685b502ea1d04345868513620d341b48a1b15e2259c4b48309273240fc829904f1f161dcc32a85f50bd6430c99286c70f02185c3734a1b8d2e16d4349869b0ba6163c2c4858d0b9205d43a083690cda1a144d8834d0a4a4e7c4108829218a1df49ce93bd27322bbc576963d0a2a2bcc24584bd09d643644e249b1a2362ec23a0c5590ae62e7c3a086850aae15cc4d88bf3223e186c7d7829f214526c65f9893b126e40fc829904f1f1619542fa85eb264a1e0437386170c5641423a0c93b15c22e7c49b8bc305fe40fc829904f1f16178432a85f50bd62fb45f593250a2a1e0424586e708de072434787411fa505d62ac85731362286c5e18ae12a660a5c3368c27060e2834082810d150a2fb42868359213e17dc599835b0486029c0ba871f0e4a430c3f78a930d0644445f94a938d1e52f431e4a1b95c21a2c1458bef2a860afc5998dd50bee4214b238495029a3b424d8c2970ae619b45498c27282a59041878a030d161a141458a1b143e550c15f83690a4a275c1ae86c90bee26c441090c5287d590633689c515ae1a2c342828b15e22bd415f93d706ba062c51d541586060c144e24c27a07e413c7c585f50bee00dca0a4a93ab76155c2ae855b0ab203e40828109021a2a4c16093f50d1e49ec61380cc832742a40c986d095275904b2d8a930bee598c5278a7b0516550ab31c4ff2152064cb30c7212cbf1f241c3565dacba1a2c3428c14acbb2f4c3418bd6952713fc1a686bf213e206454987272151596e5ea8c110516427caa185f71689590633696410d161a0c88d8bd6ac83155c2ae855b2c8214ac36f8c27290959062ac9640a7af0da429293d72a39596628893ac8bc31784829565587ae0f94b2a56578b1a163c7c98f9907ca48a46d056559bae594e1e790449bab0cbc1988e7707a20bba6e5cdcb08fa3752b28c50f0915593e0f28daaa127424c6f2564bac9636840f28dd6ac9756446f283d107ae37cab21c4f109ce122a845d08b08fa419284fd643213d3fc601b81e52c963fc4398847d2c9b1e1c1d1564b8366079414f8ff09fc73e647f181e52089399e2908e66ac93145424551b9806e11f414f91b8a1273e4c0f8903ea0cf015c83390932c9200dc23e91b9a3720e8ab24c05721260a7c8245647a09e3eb40f28fecac8b0f4434592ba8edb11f43b6424f8032093a6b9c14b012a35cc0ae83e5207d35ce6f28dd707ae05546f98e771ae544c689883a2ac8711f48385641a6ca1a3ab1fc50f26ad58f6287848b09d615027cccf9907ae3e4a8d3c3470bee469aa08c00f001a4502900d4110c0a1ad4900563b85f61aaab1cc3770a6649ec0c1812f2a1d58de1a685f727162d4a9d1c369274558d617e837eac5b16dc921562980da468aac5c3152b1551ae0fa946aa83b00bca0e4ac586de)) (q (ReplayFast.packedGroup 6 0x1acc19d86b1067e0bbc34785bb0e0607b467f90a319b91c0e6658ccd08fa5992266c1df025a00f4266926d0e05076e032803d03b51c0e63881ed18e9133635a86b1099a599c31b91231901133601e92e883bf04b47ec84f309d2122c50381df099a11f46898c770e06059470244cd825a077c01e81750d5631cc26692e918ed13362498a07099a1ecc3d89135235e497c0009284899b281c62f84cc98e74ba464244cd807a281c7d284cc98bf1ac40328c850926132412286a483bf3f642d28a07092a496c3c6878f226a455c3e181df08fa0e74264841b22f1077e6898ccd0c820b3c7b5412d8b4a281c033812d03be496c3c787c318be11f468986411ed60b0416594e319ea15549974c5f807a281c7d292ea83bf3f640968067007a281c0ef92e9190a31dc23e8fa50926398c37641df825a05d4355412d8b4a281c2e1814d025a496c639924f03be317a096c5c329c60b040f18a070f1a1e3c89a92412cd2017cb35945124be000c096566b8b4a18dcb35847d1a1e493c66f566ba5d659940a78c92acd30534b338c730c6e493c640412d892a04b2b33cc7320e631fab32c15525d5598e160848d28c959762e181eb19a522ce31986b50d661ac44598af50ae2170c2dd8ccd1a1e18948a4565b95de196c5655657807a0adc0b39631a99a0472b17c2f103d646aa381cccd19ea018438155db8456112aa21c6b50d623e7612f8f9ca85b510c623532f808e4cba954ccfd03ee311a672cd3320e63392560c1f70062055c86d48e783de335a0bacac111ce05d427783bd09e619b4254858f0d6a1acc27481a10ba215c48e98023002a16049548cdf0926262c23e906f19d905d64738ac102ea163c50386b50d6613a40d085d10ae2474c01180150b024aa466f829700ee33bc349869b2bb60534676956d2859576eaed8ced18e605742c1847d0aa1576e6808c750b0611f40a9855092f7281c6878d4b00623e543c6913524be41bc6a448e7acaa41cc56081750b1e17241de86b50d6613bc274833f09e606842e8857123a6008c00a85812552595c30d95db0bea22dc04088510c7a0c643f590c3297e25ecb189565124a58bc47355db8d6a1ac4aed56578d62261c4c985f51a1a11f4b26d06f1a812b060ba96572c9a163c94c8077140e0d0419d86b11ec609bc560956d0d4633ca560caf50c3a2b02b2bc58f253233acb26d65508c1510e8398c3a82eb510c01e83fd012a0244026814b140e05d423084652caa14d492a8ceea88741bca218c4b187e163c1de8a070d6a1acc27784e909e60684336848b095211f42498c0f131641d62e885709ebb1ad43024a07ac9a595c7f885b50b72556c14b83d51d9e3d7483a84ef06760cfc279908d021a0bc425490b1140e0f7c6264a0787be30d461e8c390926056c1648a06a16331046908c9b199e33dc0ac90b0acaf3d7483a9052acab13d427490731ae6112a221c4f509d2111411b8442ac9b59347ae90752ca731141ef8d18ac9b41d47ae83e907ba31027aec33b1eba018c277964b80ca061a62fcc8108a2317a7aec3d51eb959060868ecea0eb0f54b208f6520e9381e27a84e9288e381c224564187d258f4b208d0b09de0e4c0d084e90d6a13d42cd91bd1a72575c669955b052e0adc67d808321615146686907319bd41d6b208c3f07aa310c7f885bd18924bc42cd963d188a0d0419a94510e2e41d4120564187c658f41f28c4507aa3d92b1ec1a10b1e4beaaedc62b1a7d575e35a86b30726575aadac6b10c550bb635986b10b860bb43474e05808e3812ac8c15919194a9e2bc83e7254d54ce89491d4a97b1a6469d517788a231a403580eb22ee052404d814b18b600b430f90dca3bb47745495443989a1a5c62752fb8d6a1acc1c995daa4eb15d486d526580d61cd215ec04b0579474683a8c48a39f18dc11a51b982b2324a898c3e100a61ac43ed87e10c6646bc92581d10786091c246863119fe1144631806b24ca47fc0a58e9118a9440e30d8b82a14718dc8398cfca13f18dc67f5093883a46c2839c6b520e5421e35a86b128c541d635a8637188e41ce11695b49f570f9c7d550679a2a0f6c6275053a0a630fc1ef8d06a0a70f5c1f28c40a0a31a1c254504987ba0f8c683504589de0cec0c1503f99a2018468b46358b7618d27f8c6b50d6606841c8859b0ae13f8e2d285a7199d3f662bc85771a213ec6767845f1fd53ebe0338f5c9f3347eca784f938bea513a7c4c57907b248927c0c47d0b0619727b5c4930b5a19da775c2ad01d93b5e6ba81f503de3b4a764c18f28e53b0e30e871492cf0d5c2fb944e82eb05d44b34b97806215fc1d047f983ca49d22a8d2eb092a1544266865d0ff21eca3ecc35b21d254e4317476380ca00ec9504761858e0c443b087630c661f623b1c7630ec21fe43198b968947128c9b14ead8d2e3dfa746c3d50746259a6d0d59103d607946d04e898826112273cc8a911560bf44524e4583ca3f12717c063011d05b60b686970d3616d497d90489c0f08ac978416d8d361a5c0b690009bab054c24a84cc82db1a5c34d816d209135ce115950692cf16d42ea416d874616d42ea86970d3640fc34990531ae6375c949878522ae1e048d789670bc20fc4822816d152613347e98153029a3b0a0b6cdd700aa4a4c3c08633092a3b0c0a68fd30b6205b47c582831bae08ac72280e11e39) (q (ReplayFast.packedGroup 6 0x16cc2da85b90eca30f467b8cfd19fe340c665838b0bae3e540cf878d1a0215f432087d48ecb0cfc19d85b50b720bc43c2876515ae27141828ae08f0b13bc27984a91872313462082c909262f4a3b2c5b90b6a13340f5805519b205743764703821a33ec622815d138a59748cd462d9fd6381c671460d9a5218dc693944719c5166631b8d468aa314fc37244919a3a124c6a5444399c2124c67742378c824a148ed865c82eb466caad412d8c6e3472021c12d0086110c0ba82371a32077c6224237ac7a31041fe823682eb110c021812d092234640ba86a31a4505d609685510ba204b467b858f02ea1ad435981a10ae21664670858f025a341cb2a92ef116e107462b45998b1e04b40f58ce1199e1f8c9778c6501b6315a2a8ca0700f2133667b833b067e16d42dc8d212c5e333a248d63d0886342c503906f1a6e4a4c23e878522ae34ec35886e5194614d40ac84d0888704b422184911a0e421c68744918886010c24884cd02ea04b450384e909e6310468e8ce1007a510c667855119ee41bc62f4551937a49b463c44cd83be421c6244491888604b42488d1d006204b46709443199e3f8c0f7812d140e41bc15c8d1e892300c42218a070d6241bc8438d491a9a329c37281590a6a1db2221c0430c6e05d21cec247089908de01e84ef067654fcb25809082eb04b40ba8d1b20e633820bad63d19ca1ad4358946302ea41cc6868d3f0b42077c6238031046e3434503964d0573499c92f4237a0e6077c62392a903de33542e2807d208905d60d08175046e575c2ca8ce6846f33240f7942d03bf0fcc7b2417599be05d42bc8a071ca633aa0baca070fba44d4673823718a600d4a29841b03bd010e35a8443099a04b468b963d1a4a1d940ba8cf9025a345cb1e8d25008634242bc8a070d6a1ac42de85510c5a338c115825f18b23344a99831082eb04b468b932f2c7a349435886370739010e684812d1a2e58f46928443008631642488d27083a05d469582b90bee2ada2a8c1f703da338c621924f19a1124635a860c82eb342420e865109d213cc245847d11cd010e91882b7025a345cb1e8d25008606fc2cc82371a4e110c0ba8d2b1a1213a4279848b08fa2bdc2ff8ab8873b447c6944175a46233e40fb8c4319c60e74248412d825a110c0ba85511a4a20cc3818d270d6a1ac499f82b719f207b46688ce30c6e3e7469448e78bee2d22419c83319c51c0e09685511a4a349c38187658c6e34a2381c12d0e06258462c4703825a15446928175077a1ad41a083350d62029c1208f9d19a207bc621876518ce037464f42b98b3206fc15c803d19f207dc6214551825a110c2c78f5d0b1e1c0c09683bd140e1ad435981a11a4e15442b885b50b7234b481f88e718b2541c4b0c22b19c5239e2bf831111671e048d792848aa304b469388b31a521c0c2c784430d6215449778c59083a186c4c348b38d6a16ccada48338d6a16548c14765807a018c1ff80908e0704b46844175825a05d46844551825a338a266d60f1a4d05d627484f320de122c0ba4491845648ca0bac047025a110c1de8a0702ea124462c84cd08062bb420e8d270912338a266d06f1a56281c35a86b30342163c3818d27083a154426647038b1e3d722a8c8b720e9124609682371a4e124467144cd88fa2bba248c12d08860ef450392ef0456163c2018aed0bfe2ad20bac047025a110c671817518b208ac0dd9233073b04140644175825a110c0ef8d27083a05d2188c0352125077e35a960e83b713bc19d8763030505d60968443116e281c57683bd0d6a1acc0d083ff0b1e41d2096d06f03be16940968175077a281c35984e90d6213cc0d0848b1fb20e7468885cf0fb61f7c8d7876524b631dc24881db080a30fcb2d8f9528520a5c15b8d13091a12e467a88b3062215548cf449189e613a42458a0715de076c202439d83be04b4a3885a5140e0e7423e8c4b03b6466464188330fb50e760ef8fd909e613a4245812d02ea0ef45038aef080a076c3588b030b4a0ef427784f309562bfc24984950922123c6418c2b24c61f7489a839d0a1210343b488212221077e0968175077a281c27784e909e6342c837848b1a6e11f4577840503b612ac63e849515fd04b6837817503be342c0968c450062281c69b847d25261e043c28789235e455c3828f951baa34e463e814d19a6507ca5e8cfa83bf04b40ef8c3f03de333466f944320e6343c31b8d0c83bf41bc0ba812d03be13342a88595265d154627984e9091605d409683bd080a16940ef84cd0716281c2a88ced19ce11f44b08c3b0af24a4c67985eb0f021a64373864119dd154627984e9091605d41de812d080a281c35885511a82311c23e81ef18263354a21861b1a7d154627984e9091605d409683bd080a077c26685510e06239c6254703940e13d4274847d0bee17d45a095db18111546a2191d10c6e510c6a6869912f51336abf8c3d20e607bc9548ccb0c6e510c67f41df8b4a05d40968a0703ee07b461c906f187e0bec625847d2cca30c40a686aa825b41bc0ba8a0709d213cc245812d1a1634dcb2b81df03b631f20efccfb08fa160c1de84ef09e6048c24a8155095615441848bfc825b13cc274848b025a595c68081ed19ae33b4839924f1a8218dc6a4412d825a077c266870309e613a462fc48b2cad1c0e50385a509e60ef427781230956) (ReplayFast.packedGroup 6 0x255c2b689450bea15a42ad860507260e441cb8973095221ac372895d0cda2474838852106da1b2441090c5236650fc23e887b0a2e252a222c02312ae25cc4a884b5097a252c42381070889214634b8f0a8adb008c4ab8519088b25dc43d43ff924a388a06ec0dd1ab2037c70940dd81c203746ae43d98bf2388a011c3d923420f64b2c83d90ad2156c3028445002a15b401180c507fe11841fe86b11436221447188b710a224966e080e11c79238e06e80df1aad22de6ad80e11c21214600e802310a1221600e80231c46361406d8e6f1e0e2146af080d8888b0ffc23083fd07b215b43588961143621442fa844490a3005401180c510a249ec00e802301b257847204851803a008c07080dd1abe0364af08dc8888b1114442456d8a26281a1ecc3d90ad2156c45b86050ada158c31583ff12c2238c00a80230a2614ec428861b213617d44af83fd1c1203140708e5690a3144c2e4898710a2227a471c52d0ad2156c45b86050ada158c31583ff072a0e5c27b893d130e17d44718924927b010c2e489610ac6156c1c983910c3634746878d3f198217d49928c270f02446c62491af1f2922de2b6856307fe156c22f85d48adb483c8f083ff0a2217242b6894510f621461ac90c68adb0f640c78851113d0ffe4b083ff127a158c2ad801d0ada0f640ca818f0a5a212c43f9365020a144c50390f70676041c0c193f50cd64a8cb0943ff8ad2156c1c980150722008c1ff845f0c0a22dc4a285f5124a1ac45038a1b0a260314639887a924b15a42b1862b12ba186c84d8d3f143522de22f8c8511c621461ec8195031e0d341b4861b15763bbc414888510a21df429690d9020a0dfc492890105fe22da471c987069a0f6428485f5081a4ef4215818f102e238c44f879927aa4512642c45f0d620d341ec818f140e286c289888519034f040664c7b8bea4e9a63cce4f09263972639c0af1ca931c629484aa98cf18bc06c861f18cb03447404c5f8a5a144c2a04c598d220332621c37727e9258600a801d07aa02441ea85630ab60e4c1c889610baa2bb61ef83e907ca415a4c0c3d707ba37724bec5f5130125de0c8802692c3156c2b183d5072625841eb83e30baa37a24b9c52f12f925861c883930ac60f546ec83dd12c237724b2c3e31bd1239e336923890d70e4c1cb92b0905f21ac01383d91132138c231851511160e4c1cb84c3096a20bca5f889090d7009c1ec889909f2138c1c9839108020e1c3e5870d11ce39ac068914b10d5239e067807701c90f6601385690ab60f6447385110a261814175888491cf0f648f0459f8c363cf21ecc59f07b2009c43f8513140e25cc2b4856311ce286c31595a691cf167c1ec802710fe144c50389730ad2158c473459f804e15a42b1845f0b3e22142898a0715da261c473c62b0c36329a2cfc45f0ad2156c30285f51e9e329450d43d991ce167c1c98c9b07b22594651459f92ee286c1c989650b3d286e1ca83970a7214ec27b497791ce0e4c1eb8f36804f310c01383d7004e0e4c4b283e31e5d25961ea856312c3156c2ea40279692009c222898f223a3022222cc4312c2259422280272b1225da013ca1b004d315e1bb8182804f315c5a4802698af2ad462b497d87260e5ca1c4027804e007400a80232b1225f2621c8e706b21434013801d002a008c621948f0f920e1c4be840d28e602bc9a34c43aa2e239c621865118ae2d244c74c578a2a43d2621c8e70a1a447457b8c08985f14dca4787c891cf30bc47383910a7214ec64b90f6985f0e44790444588be1112615c369070111162888444981304c4488496592ca25bc5a4c50d15ef523cb2f496595ee14444af8a1b12ca15a42ad83910c0a17d44b08f2495ef15a42b193ad12e618ac30d8ca715db14b487b4a1b94362ad6328951694370e441cb9650940f1ac429590f6888b0e541c89403088a17a44dec0a712f732f4a1f496188fa545a473c3911e5520ce16e8e688f0b161401b8a1b1f011bb603392d48c5b0d5c2fb84ff0d7d0c462bf83108c1b183474c84971e69183624a84931d3d167e79c83dd1e5908de80d81f31fed05d601b83a08087010c0ba823708f218b211bc1750f0a33e40218ff10b3e281c277833b067e13cc11b8d252c7a16d42dc8d171a5a12a4178903f2cca1bb463d815d28ca310a11bd06f02ea010c7f8955b052e281c6958577046e18323c2c689008508de2de85bf0b76345c81f82371a591c0e381955a8ecb03846514175a0de05d2381c6671d9d05d602181750d13166c997457d8b861aaa0bac04302ea3ec476783f70d621b94357417580863fc42cf955b052e281c23c857d07f20fdc1f58175187a33ec6808cf70aee015411b8d030b86332c0f787e70fb646bc89885d7a4b631d20bac0430afa0e941f583f707f2556c080810d022611e47f8859f140e05d42dd85c30bae1a246258c41189230e42bb966503da11446189265185d1a260fb86b102ba271c4e689a50d121a1c1ac89c113923fbc9a845d780863fc42e185bb0b3e281c6228d191a6a334cb328c7d0d121a1c8bb4175808615f41fb81748afb010caad810d1fe2281ca2680950afa1c0c2eb919b012a281c3b280431fe216ec978944d06820cd42cd871723a209023b2c1f702ba27122ebc10d012a1c0c67e919b0b76427a2bec0432ab60434a26809508f23fc42cf8a072c7a)))) (q (q (ReplayFast.packedGroup 6 0xcfca198e770d5921ae3c881a30c6a348caeb8d050086331c0ed8c4f03e200bc2c5858d1aa2345499087310f0e4a4a31ac0150f22068c35a86b310d634ec2dc86350ae121ae0218cc703b6313c6828157a8d6055c6584791858234140218cc703b6313c0f8833b067e336c17882ef1cee21aa24ccd050086331c0ed8c4f03e20cec19f849905821e4466d82ef00e621ae69188479f3e211c39d479189de0cec03695348c6b34140218cc703b6313c0f88335067e162c2c694ff1aa2419c14f8aca893334140218cc703b6313c0f884ef09e618d403a80711a46321c0a887911aa612cc165849915b51e4603a8d23189e010c66386b50d66170c8e9874128d634ea31ac015009a006c68286b509ea13bc2748cdb0f22354c31a8d2300e646f464383a30d5e165c1638d3b24d6345231ac7911aa6336c6828043198e076c62781f10d6a1ac42d8886b0e7645249888247190e01ac635824b0c6a3532435cd050086331c0ed8c4f108f492ca0e479199b601346828043198e076c62781f10cf21cec3c8884700e621ac69148479a0a010c66381db189e07c466d804d0cf21cec3c8886b108e348a435cf95189d211e277833b00de061a417c01503461ad435983dd07ae34ec68a85b90b1a15c22ccc5bb0d661ac4347848d07860f747468d3a8a371ed4a1085991a990e5e19d833f0cda0bc48d543938086331c1c98d0503e207946278cdb072b00ec9294393802a010c66386b50d6613bc27484f3043e313c0fa81e71a76336c0d18d970b72321c2b886a10b1a354468a848b004e11f41f28d53095a125c607421f82ce02520e1cd151a8e010c663834109ea0cd42748c5d0486112c10c8fcc831b012c978910925ed009e2da87410ba9008e0d5821e803b53a45ff8c030972285200ac01d072a005200ec0230386066c00e80150046070c083894b072e12d44a8401d90f600740c8882e802b0054417401d804e21ea00ac977002a00740c6851b113d007600e8393108d218e2e4963a908f00540c6896f0a370da42909031072313fc1a6912c803b194400a9031031a007443184ff29c900760c68015206213fcab4881910361e943be90a5003a146c290890910d624d200ed0310a6d00560c685350dca211c1c8801d002a0234456808112ae38224b7c8630986264a4b5c34706160e0236cc52b0db125a637295a692c3147c4afc4ff0a6d25761a58c2a92af186c4ae454389d213bc2a149458102039249ec521293524be1b78ec292533a14b159036924b3be47a9824b1ce524762908536922f147c4b3484ba2e2212c0f28dac9223387c76d82191e612426290851d13392406290949c91f3010c65c847d198511161a084449133580c02b4867808608ea425cfb303d23fe2417c02303851c561b6871482e71c840b94569a16a118a2b1c36707051116021823c872315a42b183910c550e4e28b90f48723008c0e1818d91f225844b98899088a0e44417818c8723258429984450d6214d4433846310960e4c00e80150722023420048f9888a40c2425c84b097a25aa222c899072a066c222485190a2033246fc365227d063629a818c919f0dec13a48cb8a02064485648c581a24db2433c51921ed070e0e1895690b70dcc09a904c8387219c48881c310b6041493b485b8386065442d48678386219c93b48998d6254aa433c1c3032a216c083886706122312433c98f0cb61414892832311090e5e1c9839710cd156e14a8f4c8387226446f8c09052e00542ad81c30ad2181c2fb8ee10356231244cc027113215a42ad90b50c0a25f42318f3a9177062ca7e48b786f64fd2211d3bd0bea205c3cc842291230deca7847ab869a1eaa445c365110b0d4c87f939c90ff20449ce48678a6252fa090d10102410636425887f12de06340134395872a008c4ab84ff10ce009c43d810712964e7440c87a5070e255a43ad13b0d79219e1ca802710cd21beaca896890cf23e4082887a872b222c1a68023072a0e44433891109fe009c442886f1212147429b87c9218a1afc2f48f930bee240446785190182112a433c8bb069a009c4488867061257041c0887506d222da460c7c9218a4e7245dc34d1116224446584ff110a041c47988c11176147489d939c91e70c241c248cb8046244446283092b820e0449783692792268a448c88b00461dd4862889111962444083939d131d232e448877b0f4a1dd4862888b110a13fc08385370a3a262c9ce890891231dec3d28885004e008c44c889109fe147429b488b910a009c01181051132224425a810d111522de9e4889e914f0dd4ac54885869a009c1c989732512221449a836907060e4c9448875020e24a43ba88b7218a4e74479488587264a244b9834d004e229c442889f020e232c4c983032b821dd4862939d020a245a453c34d004e008c44c81072a62263cae08775218a4e746044885910a247417e8303114d247629084ff069a5704471d3b90ef5221629084ff12e60d34013802306322214ab4865111c657043b990c3273e239e33686e50d51238e0138303020a219a442c393251225cc407881b0efa221445b83031196430c1cb852111ce4e7a45bc3932512041443a4885ab820e041b489348adb14849cf44458046255c271856d128a17d44428951096a12f44a58847020e21eca1f880f21b2430c48e9351088a2572442c02309c6) (q (ReplayFast.packedGroup 6 0x190401b87850eda07941eb81e31991188634e85998086337465a829f19d915462c486068a37010c65a8c530432339a259ca99176244746094499802a010c65f812719f6055c35a86b306761ac419f81db188a07c4017849919a6014c25996530a3634e417882c90cf222a456f873722ce4c8469b85510ae216f430d8d348aa3010c65f802f0ae616448d485f71a65146e6698043197e00bc67d81f11cee31f40a882c70d22463c69b44b3824e33ec0ed849919a6010c65f8c4503e20e5c358911b15e91266277833b030601c40d18015188a13bc19d80eb0eca316c0208029013606120cec1612089049e0ab84b30aa2049c0ce821f1889067635886e50d3e1a6429a8ca31a6e34e40ac83931a3212641f28d0b01be03846348c5b033a3e3a24cc043197e056401784ef067606143b68f8f1a161554070871718b50e4e02a83df24a906762aa8716824f15440ab8127033a33241c9879118750e4e34c851b0e8207d467783e9284a1f6c8d78f9503c74344670419d8a3606743a086b10b4e07a40f18c3b0d3e1a646768cef0c820fa44588af50b9e1f743ed87d50c661264226862119d5078e28d81e90b4e1d040f185cf0fb60e4c24cd1af0d6a421c670909d152616ec221439383c607141a0833b0d6233ac13781c283c70f741f18ce119be421ca108ceb0c6e339a093c1570aa2146c3a0869f03c6049c1f4821f0d6a0f741f18c41187e421c6248637188e164ca2d4127802a07a42d384ef06761ac42e787dd0fb6459c3198393030a060c0358127189603ac0b187351882421c7c78c490aca12640e18c3f0092543a1c9c1e9005e113494787ce83c7055c35885510dca14d434c851b0e820e4c27784f307ba0f8c1f486a703c6166462041e380ce02540b292f303c64122353cccf199a4a5461c439389de0cec0c28183105e01ac66c812718720e4c3fa946b284a333c3ef915722aa1234267451b80861ac465a86e50d3e1a6429a8c8b0a361ff441786a68ffb010c1ee83e307d232ec65c9295186d1a9e19a84ef067606140c1806b024e30dc353824723de09fa28dc04309d213cc3fe882f1966146c61b9421012a122c65c88f9062e0f8c5e8482f89de0cec0c2818300da0974a2047fd808613bc19d82c10ffa32cc0c2825d27951ff60218cc5059e31bc28d8127186d146e0e28043198a1ac41f4815900a61a9c92a8247197650ec28d47418d3e1d023fac04303de07d4659479189de0cec09381828e83010c2bd857719851a9e0218cb3198633140f786a5889a4714a4c45518aa2055a2d4c0670fea09741e9455189de13a435885508b334b642cc41e389de13cc0f18599895a0f4228dc1c3198112ce35181568727564461c42e38c3e186c5c841c38c3e440a0abc39305c634ec0e18d2302ae13bc27984b30d36146c254859907be0f5c62786a71a2916666438d5306760cfc4178cdb05f20b3c56d44b385c634ec0e18d2302ae12cc28dc69b0926354a259c2e31a76070c691815715e212cc6a685a90a361e4c405859919b601840e886358d62189457a459989de13cc6cb84aa8a372a4c1e18cdb00be365c64344b3802a2bc41718d3b0386348c0ab8043198e1ad435984ef09e616cc45786a10ae235442b9858d1a2a12643c68a9319b6365c37687410965126601b913522ce05d432d81b085c7070c69184ef0d6213cc1ee82e31a9a12646a984a90926186c60a449982ae010c663849903d207d466d81e3189d12661718d4d0386348c0ab83dd0b4a010c663857b0b9e1f6c8d7925b08a2321c635816301d60b9403587350292336c24681e32852313a171c1c31a460f742d281570086331c35986b10932336c2df851b05c6078c34a868f189e354424681f5285249a43f3451b8386348c1ee84ef09e6354c254849307262bc224cc3dd0086331c2bd81e900c212646a9942524d24a1224cc0610086331c0f483dd0b4a15ec8ea81d30fb60b048d7859883870e4c0e142338c8216147c087fd0dde17dc0d941c38932354c277833b067e13cc28d8d150386321c256849707a2336c17c82cf17a60f8c1f28d3b2452313a0e1c51b0932354c0e193291a75070e0218cc71a2a161c01b81570d66168c1f182b9233235443ee82bb01d6058c89a8fa102ea010423c82330385146e24c851b0b6e435c352451b8932354c0218cc709de13cc31a8d3b0af6146ca1287db0c661e4464384ad24b20f4466d4791893218d428d81570f22313c435807d19b521ae0218cc71aa634ec2bd9425005e1f849258053010e0564658479182ae1a9e01f93048a3718d469d83e9189e34c4034851a8c6b1ad4359858d23a6454a24cc4ef067653220abc043198e34140ed8c4f03e21e4469d857b0932055c6918e77190e0fa4028945d2c8a336a0abc04302ae331a24cc043198e1e4469d857b0c6a126468281db189e07c46a985a30d4e434469183e128d648940a581510fb6321c8d780eb232250a2353c7911aa61a9c69d8d050086331c0ed8c4f03e2336c1cb83e710d51e463c886a9002a1e446a981db189e34140ae8043198e07c401786b50d66162c43d857125f616e4691941719b521ee3c88d5303b6313c68286350346336c164891f07ca21ae86b8d148f2300546828043198e1ad43598335067e16d41d186931d1a15c46a882bf053e23ea31ac86b0f2218d469183d10676) (ReplayFast.packedGroup 6 0x122a4a8c52d0efd252e2969213002a060a49ac51327850b2e16582c71f85247e75e82c91d5d022604580890051242e2bc805303de48147d549098136010400a48fb830a0cbc0bc46dd8d0a1b7247cc06f22a917762ee85bd09310bde29482f69163021c7cd9498915b16fc12f883303b9005600a90ca913f0054b1c487b802a5042435c01529bd20be00a94c2900700549a247fd802a4f1a3f2c01528151b5600a86d48cbf005432f413f802a04fa173c01505cd1f5600a88028cc700543314791802a544a3b6c0152a291d9600a950e8e8300549604717802a5582353c0151215188600a92b48baf00549c145a9802a528a2cbc015280915f600a91408ae300548a144cd802a476224cc0150ae100a600a8028888b169c029857b03e200bc22292e50932021c180930d23a912662bd8d42888b169c2bd81f10c1d078e03280630301076e02392f882af438450681891509049e01f83b480b7005402d815703b6068c0f185c9024e1ad435984990d56170cb228571099a164c2be844519fe18dc67e457d8d62447a24cc01503461ad435985972bae473424c84cd808633dc0f98cba8933010c2228cb719fe07d466e8c3d0b5211446314445808607cc0fb8cc1196a30dc2d4845118c1016e0ed90d100b50e5e2668c8a82eb00bc0288086825b010c645405b802a055c1cb81db0346078c02186b509ea1acc27784e909e604b490385a502ea11142e185710ae6489402487db235e496c1e18c6f00b647cc075950f18c1111627984f5008613bc274920702ea12a457842eda1ae1aaa0bac043091a124c24a8cc505da31ba096c15721ae00540f1812703b6055c0d185c90d6a1acc09685930afa15c2096c12703c615ec0ed83970b9204b467e8d1b1a821694912829f0fba1f6c8b391af0d5606c492d800118fe0f0c24682ec825b005409381e30af6076c0ab8397034613bc19d812d0932169491280490fba1f6c3f09167235e492c0d7925b02ea315463a807123f105d614f941d1906312c03892a0825b010c19f8335024e0afc0f1857b03b60e5c2fb81ad1636459c22287dd288648940964157872e076c0f1812702ae1884353857b02ea33d468381f30b4a48943ed87e1235e492c92d941d18ee1d8c61f417589de0cec0ba8cf70bae07d466e8c3d00ce02540c290d922fd175e2d2857b28e2489461e87dd0fb61bac8d785d682eb15ec0f990fd0e2e1d04a388d1f0eca00dc2bd86b3226a459c0ba932528b206c423c82970cd616442fc8d1a8e8315ec3598c4118964bfc91282970fba44d48b38175264a516423c866b0b2217fc623471783e643f42bd87411a3e1c5c3b2c7dd284a1a44690474183e615ec91287dd0e2f13bc19d81830dd703ac0b0803b1f411a9e02184f509de13a42798cb9240e15e40218cb709de0cec65a8c8b03060614560825d186e1bac86c94ac8c4343440ed439783b6078c1cb81e303b60fa41ee90d11882345ca108d1b025a510c6704397a1a241220edc1e3024e076c35386210e2e0e5c1f48c4b07c6435c61f471787d230f2310c3e918710e5e021833f066a194415f862106760fa461b829f07ba0e5c6208e7705de30c41638ac68d4f055c35886e503c6049c02186b10c422bd40ab833506760cfc570834d06d21a9c56582bf0cce19443488aef05e2141456b86bd0f56203ca0a93f521864d4457846a783c6049c358862115ea0da41a685350d4e1c5c51d874115ae0a1c17e9125199622141bf85770b4e1dcc2e790c30fbe4d448ab84c88e83078c09386b10c422bd4277833b067e0bc4345866d15e2439c9eb4717802a078c0938621115e0cd4277833b09d20cfc38b8ad705de03ac0c281792b4247da38bc29703c6172409381db0d62188457a8369069a0a1c17e9125187a0dfc328965b0ee61aac083875b0cda27140a987c48d4f049c0f1862103b614342828a3b15de041c4e2830b237230f2310c0430d4e188465b46a7808607cc0f68cb28c6b0bf4ae0462183e607a466544cd99260a7c65444999a3e0a7c67b41e383b6078a119c5f70bea2c720f1c49902ae049c0218335067e078c61e8c37004e1a7462682bf18960a7c1cb85b9286e1754623858d046630fa1cbcc4d008630dc61e833b067e30e417881e52831078e24c81e302ae049c0138043072e32dc02b8cc5099a0f941ef8cb9212e32ea266c04309ea13bc19d84e909e606143f190a11966481c0f591d6872f1a74013802f072e163484b92990baa16e431084cd03e2079c66546218c420f7c67b462187be347c14f90b0899b0cfc19d85b905e213cc27784a90d622bd42668af115ae19bc2488d0319b218d4221c15d21b90e5e1cb84ef067607c40f38ccb0fc606121cbc4f30d3a13a42458043067e0cd415f802709de0cec35384431a22353c1f281850fc60e5c66b4443805e0cec19f829f2642596c567873120a61e1c0ae9293096e26fc6898ad10fca50d495d8ccc83c712640f18157024e188434e84e909e6110c2c6848b19da166461d8cdf08fa0f945d546a789e613a42458d010d4e596a221c4430aca1752221c0150d661ad434b86210d3a13bc27992fb0ae212a42dc8599088655b456846a799ea0f9461e462180860cd419f869d057d078e0ab81270932411403281e3007e4a820f1c6970d3a188435886e50a6a010c66e8cb519da33bc6488cdf02b6))) (q (ReplayFast.packedGroup 6 0x260c2b2801b10fa14fc1cb805b068a11848a988a508de204c34543458bc20e5c296898310fa14fc02d801b004a1184620814906e60bbc88590b5068a31546308864872f14b44c186e310fa14fc2f08bd30036009422f8397188205241b99213019e31a447f830b070a1bdc3b9808121862aec4634c418a5a006c010924503060ddc06c439790fa14b49ff839690fb144c43e43978ad6068c0d080210a7e117c20c8397114a4d5c237868b0d3e1a7427b83f31b1a39e464948a58bc2004c012811c8d174d5c34882f6872f14fc22f855d0346004c0d0868b07f20fdc1dd82f718ce11bc34c869109ee0e5c4524bd39076210caf3885e909b25040ca884c930714b42f08013004a4d3408e481191162044421488b832a062443b487d8bc2009400981169023063c41545e18bc2317443e881118be15ac2ae8607034221b4628886903563eb2408c87d0bc23174445887710fa204462e488b9116204685a89351021222e436830926ca5894438888b110d21f63718c410bc231742b2855d0346004c00d81a11022117c04885d510fa42d41418fa690fb57d444d887d0c3602142e68dfc902331a447f834d18de260c9b293bd10222f4a637c34d06d2588c9cc4c6991ea25644a0861b23d931562b2855d0346004c00d81a1012217546334c418a8a1b8c2f08c5d2422310440d877d18aa0d34907886d11360da49cc4c558ad6157430280130ade21dc4a081070bea19ac4a383bb21153106489834d241e3102489c8f52bde25022f0cc5d0bc21b8c62a8c6318de244c184838518d21dd2637cc5d0bc21b8c62a82d118c531ae288936a98d33154a474c679dae35d477981e71dbd318e2b2855d0346004c00d81a112b256244a095f50c363cf477b8ee308be079c04885d51ae931562f086e318ba063c47a89590a5a4d9448c8bd1050e318c1bb828118a9318e9fa8183129a048c8f445e198ba1514613818f0bc1309e2b2855d034606847738efb03d2079c7a48c271b15178647a85e105f60c5c48c82872c4a57244a345e198ba1574009856f26ca524cb128bd10a8e19ac2f0894698bb229462e886518c622aa604cee718123c72631c35318c2063c88e96251171318637188ab118e063c85c4c5d8a264eb446388ab06d222949b28e79110a041c45c4bd392262f4c498836506fd316e472856b0aca006c010851123c20364317845f27ee034430f893922a63a3c4a64c5591ca15ac2b2801b0042319a629c6e3279931462fb886891ff244c63d88fe989f149c2fa94809893143c9d64c41a77a2202615c6e3119d1a2e2b2801b23010be60d181a706e6051c34582f8981f4e74408896a98130a7ca8b4bd392b20bf44984bd185fe0c2448c4bab827a4aaa58ec351031657aa577c1a30342363443248cd8ee646da423c52f2c151f960098025034e068415f866702311d0622f8544800315ec8ea81d30fba00048bd45fd88be483a1b8c0c31c390bbe17783710bfa211c45045fd91422c742fe82831df917f60098021018622840d1801b034256543f888d1020a0c24466437195de22ac17785fd0e82387457781a3034e386c13c837105e21f9443293e70e421dd4a8e8685118d1f960d08e1718a2157400981a5003615bc01087e5114a0c2c14f88311c4a041c33547418bfa15942ae80130ade069c01080c31756324c77e827906e205dc3a04bab802600840618aef0bfa22ac1418c911756004c0d2801b00420dcc09a87e510620c2c4524bab8346069ca3c4adf95be3bf258ec1a30342385c70c81e51c3917f617785fd0506386a2fec0130042030c0bb85fc908f0a0c58e45fd8aca15740d1801b0ade069c0d085fd163a09e41b88741191632340f38c3502ce1fc22fec5fd0aca15742b781a711460dc43a08283192117f6009802105de091c2fe80c3034a069c13c8c9102ee4bb22fec2791c350bbe2b5855d0342211c17782790c0e17f2488d27b0036008406c42ef850656dc1b888470aba068c0d281a105de17f4893826e85df531c177884718120dc40d08f1712220994a8249119cc20864737484795de2282177caef05de2282227c1551ac10bbe17d8aef0346069c1608bab06e60bc41778c0903422f4c05380130036113c0478e77122217dc0d181a11dc23bd44238d84889f06945e881a703420d0c22785fd9e0e086476a444f87aa02b405880a70346006c0d08021068a303c2278c2b074a1b844888c4104323b4c7308ed9258617f43c0839e9883068c00d81a100423b847378ef51e4a4b0c3c09324889f006c0d080210bee39bc79d92cf08be3d2c37088951222113ca274c2b8026009476e4c0f910221341ae88ff06162502604c56b0aba181a5e9c0db0ad61574009801b0c0e02342fb8d8497a315ac2ae81a11916181c10c8ca497570bec0d181a728f52bbe57782831dfa2c760d18ee903423b54009801b03ce4b1c6bc4aef8346004c00d81a703420becaca947b01192b7e0d181a1296e3ba256bc2872c092b3e3b2927a959716dc9684ac1816202bc52c4a1b88c611941fb844a940f03949f48536937f26046ec49a3831e142c05792dc933b14143b4499386ee484a4c7c523077e116a448c5331121262e1bb894a930f1b8c49a497d810602048ee4977830a5684353447588ea05042564973803e0064435496f869a4e2c1c1495d869604844ae4957a856) (q (ReplayFast.packedGroup 6 0x68caeb4c838c02534263fc3f31fb530de0218c3698fb010c65f4c77808632d214dc34f053531d6ad0952c8edb04143b64c738a4e430233ad1fb0ce931461a38cf097a30d1ca064aef8a4654ba4ccc04329d525761b7957c91db0d5c8834717862a1c5a46cc043263122f629994ce9173010c46c48af86ce134c26a845926921e9c18f94b890770d1448646d7aa321dd21b8c3790685098e123856b0aca18bc30f8f54800300041bd837711d900061318f5504c60cbc1bd86e5068a000413a887706e21a8c41d88aa80030d1414b81a11dc6068c77b855d0026144c082811300020bec35186990d3e0c5441d8f531ea2231c41888b911520b3416786410f0a47a42628f27117a22bc1dd845f2475000614b81a11dc6068c77b81a71e320afc0f2869d0d223d147a982c900020f541f190d71e4d098e13186d72be9098e787856b0aca098c31748ed8c3623b2482c37706f62412152c2fd050e0a924a9c36518dd24c61a595b2921b254c0cd93e4920b256448088e491e3034446548e186a251ca469cbd111ea0c0c478489b834606847158e3103ca38d242fd3a710bd225629586de910f5544aa6488191ca18744ac4871a74a256242ac013003602341cb88309077068c0d08ef71dc607a47a248359b5207a46f447e5862e573220ec61d158a071c5f443978346068463386a310dd064e1ac819285f30be447a43818cb219542a9421586060e02012c0250026085408b42f984ea032c4868397042a20ec25e82f912090e5e1a588f106ca064a16ac721215109d6065841d03160d1443888350fca0d6c19782d5072e09d442a82d111c12156065885508390e5e1a286e305a20e5c1b282f9126110761a28871106a1f941ad82d50196063c286841d06ca4ffc41f48718196063c16a80cb068a0c5417d850d069652343ba895d18565704498486da71e43ba41cc34b2ae520d641582d501960d1418c93f5065e0dc21cbc2d1072d20ae0c780ca8a8f0d6c1b8441dac6e20d216ac2d506f615bc1a286b10aba15940d3882f019614342b580130042181c061818f0dc603342ae80130036008493d80cf275a14442a392cf215a3bfc7838e1b083a234a16ac82b068a0b5417d88390fca0d6c065885f11c221560c594b290730b54065882b031e4d9417d834512620d941cbc50d2c6e0e5c1b8482b81961a2e0c782d086e3069c0d08ab5057d0b5606582d5031e0dc21cbc35b11c10dc61a2831926ca15942b7868f1e36006c4158999092644f478842d5868a032c2b280130ade008416a868f062a1f941ad818f072e23840568370872f20ac06542d5868a032c1a5801b004a0b540a4886d03161a2c42f883f10aa0ddc9a88397107121b61a282d5019620ac42f89991262231c09280810e3520ae286895c8d1714b40c142d583460c5434582f48197032c41581a3032a220444a82d50fa21df485283852a3a21c4185889b114e21b2440c0cb110220ac0ca834d0ad615740d183450fca0d6c3038c512172226c45386e310e20c148274881905606541a685650aba004c00d82fb070a1dd43bd90c50f4a4ef444082d5112a21940468081110e1754351845f1bf1221e009801b011a068c0d08c66873707a461c42d5832a2582065c21510e2032c16a8887069a15942b781a118e622541a283190a5a0e6c34886e32b764fd4347439b8ad615740d18013034215042888547110218142fa90c71fda41c482796471f5a172487882c707362bbc3ee86eb1da131ce10a887101960b54443850506ca0d340cd8c6fa8620e0a16ac66d06ca0d34086834510da225417e828706fe1dcc861875b0ada0b5444d81232505032e10a8871019604341a28895069a0d9443682fd06fe13fc3bd87a503360e1a446c1a303422b7c62e91ac8197032c10a8871110e141432883650f560c0c43240cb910e085443880cb111a21b418c86a8911b0d94434c2fd1109032e443821510e20d9406582fb0632221443640cb90d2032c1a286e4819708540d381a1057e56ec1ad888d112a4fd4065488d848a21a64438505042a21c41b281a703422234328865b10da0c6415f835b10d251fc3718895033658da446c8870a0a0854438834d0d7a206c3be947f06ca1b8c44a819b070508560d181a7062e51ea065c87106ca2234443850510d20d340d1801303420084637837f18e6203c861935111361b8c9d685110196537444085ff1caa3fb47d68d45042a551a639cc512c4131be3b98775218643149a89151113659644404c6989fe50c262ec6a31e1d303e60783232be1310614395f097a713fcab4424b84963de24c1c5290a7924e627f936e923f1ac41bd910a91ff0d5c7c942cb91fe0b2c48f8eb485970b3c1658fb291ff3ffc1658ebc914b068c0d08f7f1c8a4002445c3f5095121f634b82f08ed73db46db81e71f651bee2b5855d0c0e3c1a345c1a3003600940d395b10291178640b881b0e8e1df4110832506fd0e5e85b91b6868b17842b5855d0042260c371852d068a0e5c34581951116256428985fd0c0a213448995f5083214242fa88190c36149c2068d3f1a7a1bec3b5468b9076210c42f8347031e20ac2fe912110990e5e2f08983068a1b8c1cb884310be063c415920f08c242d49d78834872f1784009801b011e0d140ca89390aca15740d181a10baa22ac6c6831b097e0be44a643458a5a) (ReplayFast.packedGroup 6 0x34c005873b2496507a069c1fb1dca01f479483d507b63cd42db8078801705d477c807d1e5200c400580d30f11002e0058f3501d23a7c039915f1e8103a60fd8ee502ea3be40f5805300fa3ca41639311039a16ac1238f53253e08d41888e271ae63c32005c1751df201f4794803100161e4c069c705283d0266035817a801705d477c81eb1f3e0b0c8a482470fae07ec7728a93001608d494f861f1ea5002e029807d1e5200c40cf857f172e46c400586ff283d002e2918e9f034201f47948389195603a4023800b0132034c00a8e7283f705d477c81eb00a601f479480311956161c12d82bd0dfe1bf489a91670c6646bc992946728b206c4990850305320a747a081fb21423cd48a48f9f1526080c162846b0a46103425841fb9eae162c109807d1e524c9420d9467235e18cc0ba8ef90b0e067c1c48cab1ce60bb430482350622085c2f78e2703f6457c79a85b122922a4c373824908d61dbc32240e988da03a4a3e42ed9df23d4c492932a857b05d477c807d1e52096c018941e855b1cc43c392e12649096e03e83e51e5105d60ba8f4083b70ab478d417582ea16e403e8f29074e36240ed83f11e6a183402a8d972a763c6c12d83cb0729076e1d38d8900fa3ca40ba848d07a23cd41ed85b923ca08d40d1860d1b2e01c4a9d8f1b03b60af412d815d1dca39cca0982ec874f05d424683fd24521d8c306417582ea0ab63518f5882eb1f8c73982ad02ea362478d85b9057a0f34a9d81dd1e6a3a7c0a883a703e201e477243a780fa3ca41ed8af10fca271215ec2bd19a90ab60ba8d891e360f541568f3500ea0f340ed825b1dca01f479490fd072b3d5c34e8f58855b16e4156962923464fc40ee42ad8fc60af4739425b995a07c47728f0d008e4c0c2c0825b055a43a215ec4511ea6097c7864175872a04661fe8f4080fb01f47a381191b123324667407d8232362403e83f91e81046608c8f47074e3a7c0ba8f3500e645ca0bac1191e8e0af47728049074e3a7c0d08cad088a39cc00a80a302fa12140ba8ece888b04646688f46874f04647a382bd1dca423478d83a71e6a38b477c81db00da332c78643a782323d1c15e8ee5211a01dc09181691e3605742c6804907da45cc996931d21ae46ec00c8ef91eae11e40f58761052e3e1485a8116857b04647a382bd212e3cd215ec1191e8e0af40f383a6857b04647a382bd074f3be43f18cd11ce50af608c8f47057a00bc2c68049195a4ce474f8f41266a0fdc2148e272376121406d817d1ce50af608c8f470b1a01241db817587ee3d0208cc07d07aa0af477c8cbb1e6a169408c92b31eae05d477281f528d61f9c0ae81530fb63c6c74f91af00e20b84a1792a282eb046403e82bd1df232ec79a85a507aa166c0ba932f1fd601c478d84792cca3a7a08ccf4100fa0f5421b84351c4e08d408c8ee503ea504c0a581530f163a7a08cc433086e01f41d383a5057a3be403b804902ea4cbc00c807102d2437c08c42bd80fa1cd41d382bd088a4cbc7724445888a1bf4319844d048e1bfc8b381ef005e1f3c8c68f0c8e6b111492587e103de01f41ea92b31eae15dc8ea444580a607bc03e83d5088a3b942bd802f010e052c7a083eb1e6a054c74f80eb0f164acc7ab87e70fb61cd4319806b2b4611323c5c0eb00920e9421b84330f15111634482bd83de01f41ea8f1b088a3c3477282bd11b2389c1158f851e8210dc7f5811301910af62d3807d07aa1bf492586330fc2129c9318e9f1eae03ac95993e3216a0af246cc02d07aa507a0bacf0d009205d40fb81f51e362364772417582ea45a47a9417599763cd42d2807d07aa01246668f1b11b23b9466f8e9f02a6496c8e1817499bf068c02480eb05c245bc3b284511ce533360ae946b1dca166c97794491c4e08d401692749977337c03e42ed9212389a0e9d1691e1901f603e82fb0b920bb203ecf1b00fa1a24772407d9e36074c77c821f1b12338465d8049199a3a7c96c807d00e20b842aa92a3237614c4240905099c3052ca35831725763cd20e9c21f1b1200bc65d90d71eae15dc02981d302960fa492691d483a7087c6c48053005e32ec86b8f570aee0fa48ea81d30fba0b048b3929b036133361f48153138932ee65d8f1b0d123b940fa81e91b121bb477c4cbb809207dc0f981ed1b123b9477c8cbb0b363b3c08681c0915b22b46664cdf87d63d0266ec5a70b423be47a9807522d1336e01f83ef00d2024266cd0d11df105ee06c817b2b05335e1f58f8e99ab434479a4ccf9ce651a479a858d07f6333a668cf410b1a0fdc667d299199b11447a94ccb9ce635cc06d8e268fc71f8c7864cc980c64b7a375c5b100c21bac39b878d25ca598c5494cc7a49e331631b8f5299830f547948cc11e6a330c77c924f1ea6331478d81f31dca10f48e74cc58076059c3c14cc38b4a07a40f68ee51e3600f421e92e9046a3a7c92d878d226a0c4415b8e2704564b8a660c3f31e8132fe2d28f890fb646bc0f0925b1d3d0f2e1f283ca997b00440068148997700f49894cb986ae4e3c35f4237846e015a65bd6612b95329e2978ca6996b0daca4f41db8086076a4c0c3df130132ce4698e78994f04f4b00448389d6120a645c04325f1260e287898297570c5c5d544758a6211d24b9c01112e5062e0c594548367161c0d94c8786963b2236ec6e30db909562c78254990b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd94073825482e722ac0b988a1049242d40c94173915608c41a683830ee600040d08ed5191e084c0b98767042e1bea0b9c23105de22a400081a31dd23c3c16682c300161a6477e40d382de22ac11880010342143413a8249118622845a98ed501a61dd410c817284ab0bbc4544249869a08c400081a112de0e0c2f487752a4e1dc41af8864846322ac118819503b620c2118c8c3033622aa108cd9b04223f9c0f38dfa842307d40f48dae83f7143445d41df89fe43220edc345020a09d20e9c35b2b5d073e6d08fd31f16079c6eb41af869a48620c9c509116905f61b784ff1d8505d6181830f107d039e1af910a81970d6c6cc40018002039c0ba80cb0dca09d443b835918c63182065c17501ce0a0c358891106f2032c43b88ab2b1231544a088770aca15742b781a7221649e4417823105f244744a38515074a112c55a964281970a0c0ba80e70002247c065850d06b60be445d8855069a4f24659957682f7033c37b417581ce0a0c2b5855d06be42d43028175128217d4652910b06c6247c438417585020a0c85a835f01ce00040ba86e50d620de488541758026006c1a286e3020a02341cb88b5118e04ae2fa850906d225ba073c0010506039c0c780cb06be42d408c818f0196065448f8345020a21342fa885e8233247c37240e7850615ac2ae811911ca04ac1af90b50c0a250407385f50a12029c9b3891f12b104ae08c88e5000224344088c5b10ee14344a085f5015e4d9c371895882330004141812b121a0464132899282570a0c2b5855d216a181407380a7128214242fa93a902561e5c3f6863a8257250428485f5034e4ea430d879912b2205c358837922ca244a08cc90d10220ddc9b293f5129a1b8c4ac861b0aca006c89e855d0ade069c41d868f092220ba000c2830ad615942ae856f034e04640008275025605d4af0837712b218ac41d861b1a9a20ba0bac56b0aca18bc472801b0042033444080d91d2504ae7a18c2711550006052890d1e86309c4558f43184e06847738cb103463bec2b2855d0ade069c06582630002442c93c882f046238a417c8f4f035e30240c9872b05f60d943198385039e1de42d385ab26e50466141856b0aba0d7c85a860518be029408c819b04c600044954119814a25042fa8d47120a442a074c3791129039e0d281a106be090a069c4ff12dd01f60d181a10ed501b662e8f0480cf4aecaea4059836a200a01ec3ed21ad002e0058f4700fa3ca41f1806d00b201f4005840500790166786800b1e8e337403e8f2900ce002c7a385790c1e002c7a3806700fa3ca40368d8900620ae47ab80d31ce601bc07380e91c4e3a440a5815d02a63c6c74f805905764b640758ef9089a4b9412382c101b24a8c007817d093e0474a03922c81d33c340368d8900163d1c93991ff073a3be2073c07d1e52019c00592711e8d034e0058f4700ce01f4794806d1b1200c415c8f570af2034c95384791a8601b46c4806700163d1c03e8f29009e036c7d58e27029605740a980411e3604ac74f40d380ce002c7a3807d1e5215e4895406d80163d1c03e8f2900ce00f47a083f3197e3cd2033c067046a01b40698d8880db01b477c800b1e8e32b40fb81f51e1a3c6c0748ee481a700f40058f4700fa3304786406d80163d1c0f781e91b12034c77240679e1a00f403e800b1e8e019c77c81ef19823622033c00b1e8e019c77281f5198e3622033c00b1e8e019c8b48cc480cf002c7a38cad002e0034036806700ea39cc6c48f3503ee3c6c98f80e7044a22b2073d31f037606fc15485550aae095c0ee8211106500f601e8d8901ce32b40058f471e1a07dc78d81ef1df207d477280e9046a18dc7a981d304be4e04006827b05ae0b7498f931a81d316541168489037a003c00682b305520ee412b855f042220cc8b740e781ce3d040058f4700fa3ca401e8d8900621f7489a92e128a5039e03e8f2900163d1c2bc92250b9e3cd40058f470b4e336202cc05300a23be496c8e9e807b00f402c8f3500163d1c03e8cbf1e5100f601e8ef900163d1c0738ee503e61bb478d40e7807a3ebc77c405999b200f602c8ee500163d1c01e8f0d00fa3ca47b28cc31e6900f602c8ee5007a08d4069c43d1e1900f602c8ee5007a01f47948f0d1e82077c04a953f1e6a024473980d3226a0c44713822b2bbe04140dd40d38e6e03448a4405980163d1c0f480590fba039a02cc0d31e6a01f4794803700163d1c0f4913522ce514c3e7841b042603a43ed8633023208d4a0d8f41038a31fc7c78e7300b20bb208cc00b1e8e07a403e8f29006e459c3e791350bf2514a074c00b1e8e039e03e8f290af24752069cf0d00fa3ca401b800b1e8e07a403b8cab1e82034c54980e70e6e4524123827d055a517a073c523006e15e489a916728a6519c3e7840d0a0611ac1cf80e709c1034e01b81e90f1a1e4c8b3880b0f9e4a3c8a4400b80163624069816702320252069c0e91dca034c0058d8902ea3be403e8f291e3607940bd83f51e6a1fe43758e9e82f703a477281751df23c6c0f280d3001636243b1879f1d3d03a60058d89257e423407481e1095d046600581191b1103a678d81751df2002c6c492bf1e6a16c499b825506b6034c03e8f29195a41bc7ab847d2cca3a7ca32854d2b5d034e0058d8900fa3ca41ea83d7093a3cd2005c1db02ea3be403e8f290062) (ReplayFast.packedGroup 6 0x25aa233c4670e0b066c42244678a4213fc2118389071e0e2c1c68705109e0d143e387bb192a326464e83eb08cd1c1629090b512ce20da37fc19b129d1bee237940e8ddb108c18582fd10b2436449646eb86f61a34ac246d5828a1054014468b833652ea22ec625158a1e8c22e44558a3e11522ebc377034a05fa2cbc2552505154637280a4896314941b6866f024a12c418082870ebd108e2cb85510bae108c49d84b7129d165e2eb859712b631244a445978b2e175c4a488790bae1a2c353c10710891a2e2a885d7129e108c25f893a8b2f15442eb894f084624ec0b5850d0b2e246c9b284bf1089140e28187bc8cf3104c01045518bae4ffc48d8c2b12b60db42a84663a4f649f445e465f820a044c429464580b613da2ebc55d0846175c1c5852d0cbe198c36e86e318561912331c861126625c49ff84bf1335197e21185d7093a197c3318461109e1b8c0ca8f428cc7175cb2c865f884621844b8819501060c1432f86f68c8b0dec93d9283019a56848fd933b259e40622ebc52d21b2108c1c68c530aba24cc4b88365069a191448a82fd110a0dfc4c887730bae1d644cd8aef0cbf033c068899311dd19161b28105113a063c41c462ba48645542aa800d076d188603991528c2f1fdc32e45d7a7ee04dc92e846f0bad183e2e08f8e8c13451405a80bb055917be00693088bbb48e42ebc4ab0d0e3e3a2d4d28318ea47ec7764597871e0e34292935326a1161e1a595ea8afb0d348f845718ade060a244c12518a1108e211855d0912117c1c7838d0ae226141a6857d110605ac286818f18561b744bc89230aff148c1b294b909c115f6211855d0912117c2b88987130915c624e84228adf00048a2449d869a14242b84489893a122434584228913127490885450dc612222a6c28b2b0d12762a6849c8abb0da42a8d3790f4615422a6c50f23c112762a6855d0ade039c2118529069a12742b8c389071a17d49c3456fa41e4684211834d113a223c29684b9105a4d94439846d26a23fbc441456b85160c4c9e24565874a545c32894af2c8617a44de915c8abb483c444454d8a1a142428289750bfa2222211c55d0a9a21e4295846d0846250a2a6c54d241d15762a6895b0aba483c43c455d8a4e05ac28683a7874e1e842a8c52707160e3430d84528a9b117c2a6838907160e344ad89430a1217d430d8527083e480c229454d88be0e241c5838d128614242fa841f0f2a1d6493d80cf08aa148c615894e8a8f186c9ad45038dea114a258c38f071619bc24d449d88da220a24cc509092317d44b74489930a108e1ac8389015e108a236c511228d114632895ac888b0e3c1c684e10efa5472220c53126e110ee06883670336147c457912d070e0c7c9d987c687b706940c343d1925e279a1e6c429243a46521e5c7af11c10ee656288290efa42921d3c38d071e1da21cfc359289d0e760f28678872f14b409f8182872b0d241bf434589fa2472188c3492b650be66e481eb1f890bc624b84931d7d0bbe0988bae822f006c08b811d016a2032176c0470b0109de103827685cf0cdc88742dd8ef61e94290895e85af1fac3f690c3218a5432166c7b710090b1688c93788587190495b42bd8aee1972000c001121102260008088856700042ee42ad8002262a14fc00112950a760008ace853300044bb40158002005213ec001113d09d6000887a84c7000497d425b80021b5212bc0010cbd04fe000813e84ab0004173424980021f5211cc0010cc5076e0008790834f00043b641a580021d920d1c0010e2d0686000955482eb000435341658002188208cc0010b51024e000859680fb00042be4029800215c2012c0010bad0086000849880370004014401380ba4a42000c1a10036004c0d18001004a0924010807d011a095a03ec1190042068c0d3809305e205d403e4093804201f41b9817480fb00040d180250342212c124869d02320084009801b00fa3db47d98fff01260fec1fa861707aa3fcc12a946700c222ca08cc001034600940d0884b0d2e0922010c2490002068c01281a102ca212c009801b00421a7408c807d1eda3ecc7fe92db25be024412a8ff307aa018423e94670f0246bc94286971ffd046608c832f0002068c01281a102ca212c12481a7047100860108165004a000412d8ade8233092401081db0231008600081a3004a06840b2884b0492069c01081a5065e0d7c1ae88d111ea06ac7b6823990fa234a0d2c001034600940d0816510960694468856b0aa200040d180250342212c12481a70d3a17dc15f8ffb1eee40bc14f88f4834b008400081a1034a0414a93823904750086010801302ca098c13a80c5000206840d2887704fa151c85e890d087611048f0427d800200940b28345121a2b7a11cc24904720d1408c4275800200940d081a504760d6c1a2890d1119098e01280010026008446880c310ee02b444d41658632059212dc1051055059612480250002068c0d0816504af1a8c7d3416582ca0d1412492830dc9092600080250346004c00d81a1114a4b1c8414175804a05d4124891884ab009400081a303423dc47db81e51fe90926183884284631a847bd4217868e56ca0c9c6831e1505ce1b790d281cf144c91d40d3ab763642012c001034e08c44558c9101ce2194069836506ce22a445182ef2b1a0092073c001046222ac648817306c6)) (q (ReplayFast.packedGroup 6 0x49ec941837b0a6653c405091fb12c21f24390910d01962e923c4c4ff27d51e0627f8a8b088a2aaa3b7c35909fe2ce4ad98b588edb32f43fe47698a3e119a3b2c18929651d8e3e987a315891d860408dc88ebf0d5c90c417581ae05d239dc91716b11cde20580a72c0d1c160cb851f11e203444b087c72b12187c1cf87590bd2116420587048e6b258406887c70e96094238bcaf915a24474143830115fe547c12b83ad03521672382c197169625843e4872128ee522c053960716a11bfe1a98f928df3065c4b3852129662aaa376c4c318491b5e634915a8ceb0a2c6d2457f86ee264c0c1812f03490e5e99e8041072d15961ae933d0a26043c1cb91fd0cea49121cbc373072e026c909450382ca3c2a258c6e31e1d1176078845c88cf0d9c896445d80e20522222c61b2b3d110627f963685bb0b74a8e442388be1592126c75b0e960d940e3824c871f17041c743a7819e4fda165c2c10a9e0b2a1c4c51f1f25001600283890a0205ac28f83a70e2d0f2633395ac874f00140c88388871f44f4370838d80de487a1c5c6870cfa00821c4c0050a1a108c1c489a1000a05ac1d384230712149c4d043898846255400283590a1a05ac1c7838d031e0e2478586830d0a265c2bf892c87131844211800512aa063c098890f223a2634286816b071e0e2c1c688bb10b2036c4cb85230a05036e09b8846800b108c002895501b6263444b83890a0a1114487835d020a05e442c84e307910e26211800512aa108c002838910b2001421180db131a12e44cb853107910e262118005112e036c4c68389071e0414487844121b224b4282865b08fe1be415244418846001444b8105121e0d1c07b80410a6214cc4cb89a106d211049fc892d05fa43521e4c423000a036c4c681950262243c3768c0e81b7001421188970716041c42c80db08ba0f2493d89a088bb05dc000817500de018c22e814f02a635fa22ece9902b235aa1e4c423000a225c06d81770226243c0838859022203fc1e48997096224b422093f10012045c4bf842b11b91106293842307160e3406781a508ba23aa1e4c17702221cd4000817500de110206dc423000a25542118005112e044407f80db06d20d9c4d0829d11d5036e2118005112e041c42c8113121e0c2c233897f01b623ac1e4899708de503c496819522b61dd43aa82a50ca256b44b680830cbf034437b43c988460014233897f01b623ac44b810710b2044c487830b0a2e0e241c584bf12da0e9436b96430826105412b80290cbe0f2481e8ec50d2a125c82f46d7874a112c2f481950c3e0344457896e8cbf108c0028897020e2164089890f061604441c4838b005204fc039831b2079036e2118005112e041c42c811101fe0e241c581a506ee570c014849d132e12fc4b683a50cbe268490f94ef00e6376474580db1c8d197e0028423112e041c42c811101fe06941bb95c3093a265c089890f096224b409f817e893b14c4049818688cf108c00288970a2e119c2ff90b311b9119e2848423000a225c089890f020e21640ca86d712d5001627f8004864f43e41524005864e00140cd8878864f147c1c387c7000a0e3c1c687bb064e0c848968878878f065c4b04009816e02f400d4005800a00241e3846710c2211442984b510ae14bc1bd93ff2b4221041b2849d109e076c434883c88cf13fc26184bd129226240cc93ff124e0d9424e963712ea42d446a43c788ce1c1426384bd033224ec1e3894e88cf13fc1c7838d08ce2184422853306f6197c14c885706be147441b96370bee0c9c9ef4467822613fc26384bd08ce14cc1bd829906be197c4a7890711ae0c2c353c5f71971197e29983c70d0611bc2aec6630951119e4b883c713350fbe3e487cb0fa243143f7877d2ad218f41c2865110c500261f7819b000a041c00443ef800a119c1f78107093a2522233c00508f20024002849d07dd11161c4838f0cb64e748e0847e87df041c00483ef1322041448a939d10361df447988c887df041c00484ff071e0e341f78975216a235445b89890a3a18b440787bb064e58da1f7c107001212d445b8105120e4e7440d877d11e622fa004c737116e256a002c4670dfe001400484b50aba041c4a44009897a148427f875f109d001637f84b5097a1a9c37f84bd096a12ec39d865f216a0e242228c95000a0e940838848800b0e2464a8f8519120e2c64c8369001200144b188d512060fb41f781ab27ae24e465088b11865111629084ff08891a9e35389488e771bfc25e819b108a041c39b46ff8dfe1cea3afc5f507120e3c1c6841f0f32205ca3686be8e77253c29086c309fe111421186e5195d1cde4a784b512911c5e1c7838d0f761f1c4b0446788ce041c23385210e2e04dc9fa93f7065e0d8c1bb81050e6e01bc06c809b02f2139491c866d0d92208441390c50f4a4e7447b819b12c11cde290838f07160e34257866d0d922084862899d273a32640cd88f68e2f119c38b8949069a14849fa93ff020a0ddc493890311d20bf431291048e2f066c4a4446788ce131c38b819709864ffc49389490a4213fc47190a48e2f1c5c1b693ff078e248238bc5210e2e1dcc86186c90cda044423785312bda1cd4a0380928e2f044c1e388fd0e2e24ea1e3c53108de03fc0888735280e024c00d83c708811cd6298846f0a2e06040c288fb01260cec96b47178332) (q (ReplayFast.packedGroup 6 0x1d84520871715b51676301823f0b3a10dc8c945e584be02542f28081061e36d46eb81b7063517963ba8721032a19cc520447b8a4e143458e816b032a321c05789a3081a1c7c392872912f60c1486187590f761e6440d85fb0c464e7c32184211d5219dc23d8616825702cc0ff860902f612c40ca812b0aa752a435c44b18dc6065414243b98e0e2a72142d5e11e1d04ae54e812b155507fe0ff817b04fe065405982850c620b8c784428584fe065425841ff877205ec0598195069a42d40ff8a672172143445d8b9116c20d6c142842716fd0a16041837b032a1b8c36e80cd28fe2db433693bf060a0d9485295390dee1dcc14280cf0eb61cfa0ffc1ff05c618c42a94587a17230922a9c19507130a0478441ffa16a0e243718427019a51fc9df86010bca14340ca915b0eea1de4390870d2a92029c872819506ce161c5d680d103fd0e260ca834d217203448ad8aab0ef21c3407280830711001600285528f0300143df46e7800a1b9a3b7c00510011cd654e94bb14a90ee60bd80b30772182c13f819509620d340d78775218a4ef4a6c8b4a889b0d7c1cb43b9832a0ee4226957122b51c1e1a686df8a1217d4777896f0c220d8c36f43b98772299c54e870581a21be630f8204877314b4289835f072e05e49e9837b05c606541a68eef170a2f6c1dc8c1e82f705ec50946c5958a2d6235cd589183d1136ac48b848713109c54a43818a4e10349b685470f420c74b0c431f8c3a08162fa8eef0c760c7c18e90cc82f702cc0bd8a8b040a2fdc0c4852d07020ddc3b28b3912a2060c2268c05071214b41bb8183024625440c48bef00b6020c38a8ba50e360c34573444d8d621c545d2911d0dc64d345fe44278a22117c9be438988462ff4a45911d0e3e2e9486181a3276a2f221c0ca8b040a2fdc0c48b79070230141b7861d01a2149c9bc93a50a8e0f1c41285e90816029c386874f0dea0e24072895d12fa116a1c0cb79040a2fdc28881890dc61b74066947f179218442dd93bf254a03442f183c7014e0e021e3d0ab28ed0e2628881890703112422f8bef01060394384874b04a2071c5734205831256220bdc0b302f6264c2968377030615bc59c80cf0de2486c30893db180907ee1ae839682f702cc5bc817b03af564c59c417b8a2642d48598bf7014e02d405d85090bea0a7c9b3837b180902ce0598a2d180606540988bbd040a05ec0fd8aa882f700141238c03032a04c45de830b069a26542a886c3181e0e1461187730eea1de43ad8755218a1fbc9de8c1d03ae2d5c2fb91b50c7e18ec32a86590c22184c30c8f0b10020e04342880b17ca0d941438ad705a6048c226817b243d075e29986b106ee0d7c103811101820d0c07f8285054206940d481d704863c2c2f485ca840b02cc5168205171d032e8629621019646d2102c00518060d340ca836702622ef4185837d0ef21fbc3b9874b132a187c06890a70c7622bc37b8251040a15d49b780830102169c8ea865521750a6e1a6836706fa1dd4b1b85f70406469c065c4d7053502ce1e380b314260d340cd82dd145e10ec4f6851f12c2259c7c987d113ba288c3be80cb070a27ec18489c8835f456ca8e8b9083430d945b640b381660684055c19709fe58dc35381af0c5a17dc192830f0616205c3a387ef0442207431f80ab0af606c42d084c722d9068605983c703420d340cb84ff05ba0e2439d851f12c244b43e883650efa1e241c281a3083f0c2c5df4389832e06841a684ff0712107c5a5851f12c244b43e487d106ca43143be8b2d17a60e14328830b0e0a2c8220fc197071213fc1a6841f216a065c1918bb4883f1ac487580cb12a62f6a1c4c34d071106860d0843b16250c8e4b0830b084d06860d090b508762e120d0c197034213fc2fa82dd12de0c861b38b9083430d340cb84ff0bea43244b7861106ce0d94785868516d902ce1e381970a3e02cc1bb86f916720d7c10389610f8e1f2486187550f2e43141918c050d620d0c14281a1174a0d4ca278f930bd22fdc060824315ce06a436241a18a3e13fc0658bf70bea3e4c20686b9083e0c843dd811308f62ff2065c3770d6254a4103835f2982032c1a1853301821464089810f1dd60a340d28243082a104c90f86030ffa01c40d04323840e0d7c28f9379276a0c741918bc9289e3e4c2f48bf70182090c0d4804315ce43ac5d286c5861a0a82311c6230d8a16b42294705821e0a2c18a814312e6096c208c1a52b8502ce28f819702de2de406889610f8e1f2c3ac870d0df253e4072802d0106187c39a936d08b2116c54984110f1a1c1c05946f9832e245a21dc61f08750f1e0b883c7169226d21e3c171078e1ac4299837b2506568437c87050ede0b564b082d50f911dbe3b2896116721f24390910d174a1c56a9490eb02911c1627f8a8b069a147c4b08967225a1f4452a83650efa29fc1c290eb061629ca37cc3c702e21be438a87910e0a4fbc58947158eca1e2c59c46f989fe2a2c533834d0ed10f1e27f81710dca1be465887930e2a1e043b783c70f921f44390877d221a42943c490eb088a2efa3c4c44517cd1c5637c84ff15162ce49fe8c050f12186c8868715174a43ac5e4479389fe1e043c9879512622e423cad15b0ef61e941e34793980a24bc5bc4791a4f64a0c1bd853329e202848fd80cb12c21f243e887210efa44348ad8b608f17) (ReplayFast.packedGroup 6 0x3dc00d809b2166139425592db0d5e4c3c335859123dd17ee08193f7026e12bc23a923900de139400d809b21651676037801a883b0bec9ff8105020e22dc27f841d179a30045d482872709107685a81050b3a041c27f82fb27ee4ffc06785fb178a2dd420e8ae28bf717ec143876316cd17ee3b1938516ed16765d0876316bd154e29a855306ee4fd40b840058dde00122a9d3ff23c6534c45b93f7019e066c0c88a8f14f2154c52f45878c4a2fa45624553838e1484a4d861d17d1151e00c800d0239130601d963088bb1bb4517442588be0e9420043b98dce1f6a1d5c45d04d90e2605d801a868b19ec1244321a43e570c09f42e3869213f405885f90642525426c84250f3a1df43a482e286430d243e487d10e861df4171d4a1064a2d4a16bc64901e611da0d7c191133e1ebc1a241a186ee081c08180f70bae069412a8e65030905ee0e382508257144429c845f0c8903a609581af034203a416b817b05c6063c1a6852d06ee4d940c2846d0bf6033c1c187730ef2430c38680e5157630540428b0685c705ec296837726ca06140c1846d0bf6035412a810315562a5430d838882f705ec0c7855282f705ec5558c7b153905ee2968377030a033c9b285fb069a182430b817b18e50b5e60282e30c3614b49b2846d17922fbc1b682d685c74d945e4836d17ee10342968377030a033c2a341d786b214342fa86d3277903a61bc86e325fa03a43138165074609f41c78c530756022c20241a1835e075c0d083b905c6063c1a68aab14ce18747778a9d0a5a0c842368a9507130b142e68a4085c7068431882e307110ee60d081d7035e2de46028a8b0c3a0d647778bf70a5a2de4602836f0c3a11b45f782d7858a173457341a183ae06bc16b86dd03421b8c1a6852b275a13e428883b9031e320454e43b9869a0e0c09083b885af06bc0eb8a8b06b21b8c9d6851119022fda0ebc4c1035e04ac2c381d7069a0c842ce82e30bfa188c2fb863b21920b5c28281071849188e1718b1316b22d0c36280d10a4e0b141ee93548b3b16740bd842b06420d345c28c1f0c3a0b5c31d459d96262d646278b4a8b0f144c29a814b216a009400b8019009a14b4a4991e102661184922917d05c60f54044806f02d21a64140903524aa4052260c987035d075e0eb8b78835f130420f81af0256161c61483690b3a063c3118aa8896303ec2584623820a041c5de8c23110a0c24582459d826254745de87750e4243149ce862e8b0f161c0c7827d02062aa22c3c58706ca4f245f245878b0e20e455444df81ee175a260c4c1083e066c27f834d0dca56cc1c38f430e761f1c3e4846321861c8485a86730b39130609581af083e09f40cd81030c460d9426f441f835e04ac260841e89bf13fc9e48af714fd06be0d784df02562e3c2a88643031e2aa432e959316ad19765c7834d216a47c460e46438a6643645f2813122b62ef43ba95dd0e4218be61181070ce62aa20d7c4df025618bc0d7432186d20c820d7c19b18d206ba317c53321b218bc0d0c367034118be0cd8623869a31a41c1461796b210ac60f44c1980606445458c0309822ce43af861b180a161e081827c8983300c27f90b5020a041c5fb8463174a2ff42fa83530cb643249bb84c10c22186c2e48bef180a09f478586812a21140e889939c89bf107c6018b7903222a2c0eb90b517ee17d44808c0524f6033c37c44b184aa175a20fc41f180612c448b8b38896342d45458b49180512461248502883f2fdc6019589151604ac28f8f93020a0d4c5d2422989be4c52112c5e92c0d07fe1128229068506e63178f0a82f717d42fb8b4a825702cc095817b0372288c0ff818f136a42d44ee841f145e525c4f68993019e486a20fc1b9144642d44ee927b019e107c4f6847b88f61bc220fc1b9144642d4ac989dc83ff04ac059817b03fe52a451741ff884627b4068915b0ef21fbc38687730e96187c128863d01ca07bc4e441b98372063c4da842b13ba451430480b5017627b414f837b0ec628ba0dcd4bb13ba06e44f686092b1226d20dcc50906ce1242095c0b3037204ac0ff817b032a12c430b841f0b0e1dcc3ba90c30e424f9c2ce4587832a54743b28aaa883f14b40d3877f132603540ca841f0eea4314014834d0bee161c28296208c2f2d641b493a1032a54722b2c63b08f718449ed44238dc60a120dcc12b03fe05ec0598195037215941b484230e6a1434857847b1695159660f94bb16b1108e0dc8565032a107c3ba90c5069a4ef485c8c1e883f0e14a8e841e83731b74295877f23164a0a095c0b302f607fc09581b90c2e42d41a68623032a143445d842306d2068c5df44238a1a22ec1a683830eea1c840c5834d0b0e108c02d90eb21722efa311c19521722aaa30bc17b016607fc09581b90bf60d340ca83830ee6430c85a859d107217ee1b4836517cd179632e85bb8ff61e022cecabb15550a361bc86b1040e03041af828d04861564a60804703810a361af80c106863bac12141b9a16a0de429586b10a22081c37186dd25fa4f6433d82490746180c0dc836514fe143445d8b9906b656340db95d3048610c41d6828c83730de437192fd0cf614ac9ec82490c060e8c31385bb0dba109c85a8195069a0e0c2f290330372143428286b7154608e481c41b9832a180c36e84270dc642d420d936f0ca216740dc81b72956)))) (q (q (ReplayFast.packedGroup 6 0x3c12397c3591f250be617c90008d0f07d47bf40799e2a01e443746438c96190a338d08f235919a627284e3095519260f68fb88b0314bcab344cda9065922034c03b011e0194034937088e710dc11f4011803e0044b06849c887f4acc202441d80ae10746e681e71f9510760f8964e8393072420e843f03ca369c23e8db0887f367423e8d92883b07c40f58f6908fa3d7a0e4c1c9083a079c6e5441d9fa211f47e343d18d0e0e8c2ea43c5a65212a21cec4e309da112a1c5c555255d0dc62ac85610ba908f67898d8103d63bc210bd323095d06dea4184a8836b4d0c11f41b38d2e10120cfc4050b0210fc11e411789e657f41a1409987d20f8c6ed404d809a067c04c404d8132013410b8117040e193c1ad853106ee05046218185036a02fc35c961d04761804301873504ca09741c583c4809b14d420e8217022e013404c88cf09fe18c464181b30c620dc47aa84c316ee187460041b38c9211ca04cc41d0cd201360268099042e14d426686e4809b091404c83790d62081c10b864f0bce1a0c124804d056a236a026c2170132179c32782490cca06dc34186b106f254a4361820706b61074246853508ca015c0d986032ad6529411e80b904be006c026800b1e7e3bc432085af0ce2201c405839d056a3c4a0d9c683052e084c374800b1e7e3c8432081b30e5e1fec7c0437187a2285a0cfc19f042d026629a82170dca14bc358837101311b1638687cb070d1ae61ad90f2878b1be41e285c6855f14d4afc409986b649ec1bd92831e1602649e98281067a0d6c11d824105520abc94f86aa8d030d347c946698a6a535a324c31906e20e2c33283a30d5d11ce91c8473026e12bc18c86e50d521ab433285b70c9117062e085b5080d16b633486b88ae711bc254807324b9067e298866708de56b428a9649022a016c24286d30d01045e10b819f083a14d408b84cd0dca16b4a6b44cd86ee1ac493d9529022a069208bc217033e153408b841d0a6a15cc1aa86e50b5a13341a58f33083a25822d6c2170cce107429a95ad2bf1133627f8445099a2a822b9c53108de0d6c35888470d0649ec1bd8f0b095216f404c93d3254a0cf4872419f8e76067a2aec36513c9103e9ba8250833f085c1ad840f040e067c20e84ff070e1f248628141036a02fc12185e92c41103e28f8217022e10742a684ff070e1f1c3e887590efa111421d86c514ba16b485289a8833f045c54d841d070e1f1c3ac851f042e045c29a84630f121574327927b0bce09ac1248ef10ae619940cf840f1e7d1e261c387c70eb21e2421d844514d51e2628f868324f63c2c067843b0c224db453146c5a2b629aa266c34d09323bbc1b283670c222a0c2f38a5c842f1b1420e878b099a1e243628217022e107428f84ff12c20d4c3e490c50d7a1944ad68f93150d1e2620e86c50f121e2e28083870f921c8498b4789883a045c10b86c515121dbe27d88c1070d1b1610b811714de140420e851f0a6e1f2439084cd0d8a0b544cf8ba08d8b085c5d18217083a045c53785010a3e14dc3e48721291629ba1f7c7750ac50b5655a95ac842f107416a84ff083a045c362838707de0e1c3e8877d0c6a1f2486287c721864e7410b846f281e2aec5414217842e2a9a1f7c6831e1618441f746c58d8a1cee20e82d48b5b49ec0678788881f1234361868324f63c2c00580cf0c22190422c845b081e16b43b746c589fe045c20e83870fa21df43e490c50f8e1d64861851f0a6a456cab48a5b0ca20ddc39d9161019e1e243628a768f1304dc3418f0b095e18441de845a8e7726ac9ff90a514d91b161b494b111ce1b22340c41501261776af686870d8915a609b85310bb9133629a84650a6210742b484cd1e8515a629a8465022e10742a3855d8dca3d0a2a3c8b7012d133623786e50d0615721b8c6830dc90ac6200858d07750aae358820706e1082e2fa9620828b147c9b641178d02051408388470d0614bc23784a900e6044c088835f01fe045a0a2c145116e1a020a2c6810d0614bc785820b0556151c0a287b50e750aae3c484ae84171a043418f0b0a5e0dec29a92830f1616f42b481450a8e11d4358835f216a082c959919500924c7435582ab0fb1082e34184751e160dec35882b10ba60fd410585670c9e181417694a48563102401d84cd023a0ad41a182b10d551e2e2a3873b8e7612a2105c4090ba61be415982490416438a3c4cf0b24fa487a3c0c0a308311d2694490d11755153618a854c8e7f1394985473b89ca42ca39ac6030c0200822c0c5812ab6101238bc0d116f91c1e1b4836f2c35151e05a85468ddb1bb450582fd13fd1be62e885d300410f6e1bb83da8ddf11cc25646ed860a0c2c5ce46d3a812320a362c46f04ae0e2c35cc3ad2c91151e05d809287a7151c1e9811c8c6b0d1c31a4389816a0e2235bc3bd095d1a0685a841d0a6a1b94a6b465d8672568426641418a620ddc0c2818302820692324c0210c62320a2a9c01b2a8a1a642a94643899a0d0a2a9c01b01124f7220ec53127fe154c1af90b5083a0ddc10381850306035404980bb021e42cc02384e904860d0c9a080ec8c5f18440c946238602310220ec41d032e066c4f38553216a283c3118763142d188e93d8683019e3c2c30882048c2f1d8c507441d8aa6066c45b85350dca17ec33e8103020a4fdc09b810706be14c420e816916b6) (q (ReplayFast.packedGroup 6 0x434544467ba92e293230bc67b016621644d78a170c2e42d4a4b89d490b3216454781130986300242cc19702f91bae27a950a8daf4d44500467b83222d2221dc4bd096a28aa10dc3490435082610492088167066c05942cba50604bc93d88b70a661ac428c8107112206e605184f708ee15842b3867b037102ce05982cb0dae1ef421d82dd227e2d941b293c916b91b5e05982cb0876245c58542cb859616fc082834d09fe1ef428e91370a6e119c1b287c9291e2972353c3650ad714041a5913685972164a43827f020a1b5c16580e90a3a44fc4b3836516190b2e18c856b026e1a0c0c982cb0c222c3488a8a5c8b7f0d6c18c83730516216caa19539023102ce0cd80b28abb42e44f840b3816610ec4f182dd13e21a9c4e787bd0b7e157489f46a785ba27c427f963712ce1a9c1b2851d05f6279437580e881671e4421d80ab1616217c0594801862a1a14400485f8226130c58840b384fe1fac29a8a471e06130c588885f097a02ca42fc2d508c9216629a959a869f2824518866f14590a8e143834f0eea21643aa82a290b31dcc3ba8767218a482a42bd2a50aaa449a33cc50d2c6d111e223919d075a19e2065c0cb0ee92156198925690630d841a141eb90aa07ac0f681f71b5d07ae7f381eb1bf5026604c883090ab412c6e881ef1f9d214e6fa83dd1bcd213e02483b6909b46240c14849997a48b2422cfc527a240ea421c317257121060b486e10d5520fe1a4883e8ad315a49fb482f869a0bf406595d0903f0da486a4811826e05a2126c24d06062332403c509271920161ba960890030dd48cb904d2a7a46122bec0f90212006a2b7c523242d15961ac8357134d11ee206847b101d0f66296877f13260c9606a8028841720441ec83250416283c0c789b30c1245141af839713d602d405d8a05053e0dec51380d10b0e071c4e3420b90220c941058565142e14242fa81d7100e26ba2b2c52d24f64a0c3718c2b0ade4d3407489af142205ac28580af0bea11ac20685232665082e1ec8811064a15f4105856506ee2002105d27b0dc630ac9d680cf019a03a427c861104161034291937e8acb14b490981830ade159442245e18a5a4a0c1bd86dd18563e622b2c3690c36484c067936088f7148c9f0432590220c944028a0e864b0c944ec85f708f64e9c513447b93b217dc93d80cf0aca11ec4f545658c16091c42143258bea1594420834d277a205c3f787470bea18fc058881f2a6e178419281f3105d20062fa88008acb182c1a693bd102e1fbc2fa85650bea210e13f88428b531b742d44845831e26e2420c84113c120fe41f93b090871b8c8194841a74e275241fd43d0f251e562988794902328941ec883f108205c42a88377142a0aac299928324f603c40d2834d1dde204408786110c964612420ca1513de15f4512483f93be10ac512483d934a0c244d5483b90760c0c8b1483b93820c244f94215996a1dcc1b38214903b2074921483781a218c47384831a0c60f946fa481d91f22072417d3a5139920b605789a490572bb44df481d8b7a4344138480193ce4e9c4f847fd816202bc4d34571815e033c1e343d9900215c41ec8a250ffa20461a68eef0d0a536a3fec5090bea28241b2896e87b315c440086dd07b2108c2a78a050dc627aca7689c68b531b8c0668c2b0a2616a2155c35f05550f6636e834d277a206c3be915b297620443fe83d913c920461ec89d28ffb0d349de88190e4e17d4284860912de0d9464389ac8ae3200450a8a0f0ffa20342b889d4901b10ac50745718a560dec2b89212900320044068a31142e289c1a693bd10361df48ad89f10c1252ec4f0480d900252a450a8a0f0a1217d440288078a26182485990cf13cd201621589d490032004513958913712006a548a0f0ffb56244d745a98a660dec35885a88fb317dc52845bf8d0a3c2c45385bf05160dd435887d88ff72b145ba47f9841a006a3fbc94514891fb609f83da8fd7051439ec4bd01d116ee299837b0e7a49ea15ec5770b760af23c8c4bd0f791e2686295ee8b9f0d241a38b248b3f0d6c10388672b190ca61a381ab103a0ca415044458772173a0ccc6310b3d05160a28199141e01344ec819b122d06660a28445033201341a693ff0f120c1463495c08f1302ac59446c586d20d945ef4445828a01340cb84448bcf59848864445922e2cd2175c9d927da26ca0a2c14505d610ac02682e285d714d4231804d05d50b8e0cd89d4828b065c17187910bce184493d80cf0a3e0514a4a43d986ca1262171c3d90332111436282e30332013427e94310f111b160cc84fd2ac6033c3f580b10d8a038a3f5d563019e0664026851f0fd6281a222c3d909fa066422243d9832e0f623f2d3b5164d0f6602685350c1655741ec804d167a14843f2811309862cda1ecc04d0c1603243f680b107b11fb60268a4d035e2cf23f5c08115790bae30582ea8fcb23fc37f8b188fc7187c3af41458f8e1d640a247d78c36187c4f8424d860609323eac30b181d1efe0c794fa8f7b013407447bb80c61fc2241c4f3090517861a485e085730f8c15c47af86ce0d945b447a386ce2d4a3cfcabb14d51e7632085e48f2b024c0c14793869246da3c8c04d0f22065c0cd89d5141e4f3c4f34791809a14d43c6c27f27291e264f090a516610f9e1f3890a8e771a64256468d828e1a34af646718ce2) (ReplayFast.packedGroup 6 0xda42b54267a5761ffc2dc8406841f083c93d423d850609ba11bc28326f5083e06a80d70af903e603c80f902730a2c189813927f2050e06a857c81f301e40a180f9021205842eb414380f20ddc18c816901f2042409981a505061fe2080c66f06da399a062d2bb29c6170c25740c385be096a03cc535052e01b41bb80790186050c0a287eb0202031406b825d08c6083c3de8c9f1e861c5434c8e9b092e002a107d281022608dc11e8e21105a271a062c0790226030c14b806d028605140d183770a6a05fc2318cbd21da47ec0628f868203068c1ad82070cce0ddc10780d501ae040445c823b04b608de08a91de8203035c06a8101022221aa080c35b040e5664a118100841f068c11b4143852e01b403c81150562199c1bb853524f6061437284eb2b020aba080c2b1046d031e4158aed13022592061c0c3028a03a428e8565022601e2061c07902260a0c03c829700da0ddc29a8143062a040408a85d7034a031c8fd818508ba030c27584ed041e16b43039606828701e4333829700da0ddc29a811504ce0a2c08081430bae069414e801b0dca0834136814d0d51099e03c8115052e01b4133833308ba0ac608081a484cf0a5c03680790a6a0454063866706ee04042eb81a5053a0eac19e86e52a460914a9040c786ee14c41e4810100b6069424e8d7680f301e43f581450a3e031c14b806d04ce0d6c0d187bd09fe14dc3e387d121861df415886b10ed90ac636b834d05ba21dc1c1426780f214d423187eb0562147c201835d09fe200429b87c90fa20d3416e90c50efa0e0c35f836504ce366417542678fd6099a201c7eb10cd0bae2fa8a0485630a5c03680c7040e0a0a133c9e10fd623fc5134237840e1172063c0790fd60514074886900f2051411b8315052e01b40638267050b00ec3f44267a1da4b32063c079028a08dc14b806d06ee14d406380d501ae118c13382731e861a8c20342678a6a05143f58463019e081c13393fb1fd6096c44c8860818f08dc18a8079028a0a5c036853508c60a14063845c850b0ddc65e817e846f01e43f58145046e21a4074423780f21fac0a2829700da14d411b80d501ae118c28f82850fd2200c158886b23be167c17587fd1c710ac6afb93fa850b00ec03c8535052e01b411b846301ae051402493fa84e745349684237852e01b41bb823700764a5c046423780f2051414b806d06ee14d41428463018e09cc13691390562184429a84630fd6100c7f583bb046e164c85e8870818f081c10680c71cfd0a1603c853508c6010473f415189ca4e2203cc07902a20a5c142806c82a30a5c03681510346153421d415182a201e43138cb1052e01b41bb94e082a312940a890b50505054625280791e3a32c414b806d06ee13fc31387bd21d2013428e864f019e035406b825d10f2016477d8ea11dce0b1c0f281511381193e1bb817f197a4622313c283094b01e4787445d86ee53d40bf443b8a6a007421d82dd08b9110681586871b9110ee29a801d087612d425e836908810cf63479523067a0a3caaf8272848b53fca914079852e01b429a80790dca14cc93d88a704d6201203cc29700da0914358853324f64a0c0d3877f019e21e403c86a310ca0a0c338886280f30a5c03682450a66069c14b806d0d624a0c299877f10f249ec067837710ca0a0c43184a510a23aec313928110de01e498186f90c9e32f243cc377009a1c52306c17f15961832431c86310c121de1b28a0a8daf1b5c50b48738c363002438c75f137521a625a84bb1431218e261886290cf032417587fd1c411fe63fc937a8acb1fac2b287eb09fe14dc3e490c5277a245c4ec476d8a660ddc0c2877f2506035412c95af0ed9218643089a487570cf41d5486584d6555ca80449d882a1272431c9171571218646589ba90bf01cc30b482786ee03f408781a52b861272347c5590aaa1a3a220c44113b520064b389d48db71b6c7e2462f800205a2059d4ff0d5502a64b38b1680db02a403680b30c5e2d7a3c8c4b501d118be0828a5f03221404317873d8f7a1474617462fa7de2c3a054c06d0166279c054873d009a064c587935f0c224862054c9e701522df20a8c151140d02a60cb873d0a4201344b38b0e80db1e44317806d0166200432187bd029629bc28e8501032214dc3e587ef0e1a1f1c3ac874b01a2187ca7c8a0704a218f431d845b015215d40f790da8c8714cc1bd86b101db040c1af80f721b2568432e864306863c2c84c80ec90031e44059806d009a2ea49fe893d1002209c53787a50a02064429b4801a16a1d8c5d0479180da02cc3f18b188c9b193414a462f80da02cc4fa879100da02cc40089f5163248d40cb84ff12ce17dc28e90c90c5e2e92400c06d0166200242dd1f51c5d216642592e31f7520064fa879117522c642fb89008c2f0e3c9438f0a80db02cc30b806d021a22dc074810509fe147425a8a89032230ba252cfbb109653bc847406d8c2e02cc299837b050220042a7927b25065684b0691f5094a0524026814503b6478c28f88590ce201b4981886e90b3259c55947178fc62d5233dc1c715c1185e30b80b310b219ec0a593ef167a01342df93fd179a064428085370f961fbc38687c70eb21d2c38b94f90c3e0944503845b015218f431d81c724e9216642c867a8b8317043474859832205f233dc105151e19ec0268a8b096a))) (q (ReplayFast.packedGroup 6 0x2f604e855b017a03fc14e43218a661ac4155811101fe06941908327051a10bcb24416581d2147407685ff0c4e145c29986b102ca259c4b089d5161e131c3e387cb16661d6438687ef0b590596074851d01da17fc3138535018213fc1a98537289e1f1c3e485e90eb24314b0386bd0816104c328855b075a05947858611097a10cc4f345ad874a16b2313c0e90a3a03b42ff90b5096a1272303c967166d03b61bd8533052e1ac400881a101d917fe18986ff141d177685a80108b9f297c2809316828b051402680108b8703e448b89d085230a443f645ad8c3e53e4219863b014e102c2f4948309ed15f6084829c8adb14742908a2e8ad7125c6b18eab03de3a8a2add6432c0d136e0688203045308a426d4503a2aa4cec037817e89bb09540c0438f871e51fa229c4dd08a513ee37f89b289bf14cc402447f8e5e2fea22ec7fb17f50c7e6008b77063e2fd2188c28706211106358852f08de211c09d83c881f71f243e890c50efa076407d44338a3e5502153c373054d030e08980c283ff010c0ff4403832a52d21e6c4ff04150d860368b62865b052c03c432781ea1932104c0b904110c4e0a587ea858b10cc1e642a7862619d214ac61b058908e630f8a6a83b30d1c0ec420d864e07661b29634822f0b7459240fba73a29f2050c47f28ae0a9a03ed21d023d004608b8107080603ec1bd85330d62045c07c807d24f604dc653846f09560044af6806f0c960364050883080fb03a407c836100fa100c07d837b0d6214d4231860b04fe409493d960d03b21b3c1969023026a125c75c41d990a2407204ec09d04723c2a03ec117020e01f204ec23918b101f603e80fb013a03e41b0928306f61ac40ec8bba80fb027407c836101f60dec3588117250604cc0ec8343041a01f204ec0fb022e03e429a84031e160d841bd86b110ae426404e8411243e58349e48294882304d4aba409d86861bac04e9606880703ec08b83cb821609f21e4c51509ee105403e43ab8a2a14c409b846f095649742ee86b508264af21c3c3cb0a6d04e62fa8b3481f7045c0838139169203ea09cc19101f70e1c09c83ab026a045c29a810b01f6566a1d5ca831496461c53c43878272045c0cd8a79080604d408580fa83671b840d9423781aa01f209cc1390a6a08dc13f86e503223c3a09cc387046e0b0409c8402846f045c085823701f703ec2eb4237822e042c1bb82c1026604bc12a81a5041a08da1c3c0f914ee571c524431185fe1d72145c46f0ad105b61a383c8822f0e1c08b816d116e0b2c18893c901d2147427f83ab09f60a2c1a9843a87572f6446f8bf4870f0c4408b816d059603e42204311875605b2165c2f1059505b626f841102da11740cd838709fe0c4226fc41102da1c5c5c6445d96ee525c59b441182da045c1788c4301d203e427f841108820d4c13d845d0a3e14dc0cd84df09f64d443c4882089f710ac595428b88560a2a26fc2f117e911763e387c9218643149a886bf17b217fc5954441963e10ac5d9441196aa10ac60d416d82da10442ad84b501d2045c9fb93f5065e47f427293ff0e0e01b429092390cda140c364427b820609ea208c11701f21464178879127ee4fd4b06832f02f20024031806f026e052c40884af27561a6c13c933f20563dfc6e4946b20310bc608184df025e104412a416d82da0bc43c88c4317f62cf49e78b7c85e303e42e784b501d24fd4621836300da066c43f838282db045c081851901f21e449fb813727ea310cb06832f02f200245ad806300de0bec25793ab04f206ec0b684411e1e066c575427b826a137a134c347171a0f245b5411785e203e4134851d022e03a2134c26908ba09ec59b445d85e203e422e8117822e49ea13dc27b12cd1176074851d04d20bc413d93c908aa4fb43538b2a88ab259c52942698f220bc493d80f9022f0dec341819306c248e413493c9022d10ee1b2913685e30bc427d82f504da4fbc59b438782fa2c4217ad3ef16a90bc627d827b14a62a9c1788a8906d22d4c3b9877b21861d643d2856d0cda10ec09b837722c2033c1c384d50d6e1152178c4fb151213ec5518aa714a603e4538827b06d211745a98a7d0ee60c5c861856d026a19b417a8aa3227228fc18482f089f709ec27d856b0afa32dc07c93ef163115f62b5827b04da13ec07c96612b965224592456b8ad6156c201c403151d15ae2ad856500da0d1c27d827b18dd15961b3836914d5156e621879089d723cc52244a5951e4d4453c449d922e2cda22ed351216e18d221dd49714c9100e526949714bd0f2617e881e84f713fc0c882eb04f60eae45b879084f709ec5538a530c360ac213dc4b501d2310c9ff827a874f066c53743558fc62cf2196d0990ab509ee28f827b149a2a3c52f82030c3612d40b983a7151509ee0368139868e0d5413d8139065a20a43be837f06120bf451b432d958a1e7a09cc63114b229145418a6b0c3e080c674832c81f304e407c83ab0fd60b8c0cd880c8757478c089829700da209c074819b032e12d45084357a76a2f0a19ec7e5167904e6082829700da0434107813885d706440cd8a88827303e414b806d06ee4fd409c82ea862b4b646cb840485d703a417580e90a3a18b440790c3096a4fb4553935114f90bae25a819114a50ac61ab920c81f30a5c07c806c855f17d45a7428b966e12d459c426d8a42) (q (ReplayFast.packedGroup 6 0x167c02c823a80db02f403c81990a3a03fc0368369072101b607f80bd00f2066427f810101fe03ec29a80ab017a03e403c806d0dca06bc27f820706ee16fc0cc851d06b62f141cf85370bd21f1c3e486b921861c8486294771d52029c3288243008622e4a9481a5041209541ed84e309da4e448888a1b2add03ee27f80ff017a03e403c85bf033203ec0808a7881ff02f403c81990a3a13fc07f834d087602ac05e80f900f216fc0cc810d096a2f8a07fc4ff017a03e403c806d040e0ddc0cc851d06b603ec0558535151e11fc1cf85370bd21f2435c872128ee029c12180432a520694104825507b613b425a9607180102f605e80ff028902f607d80ab017a29dc5d494b3022e08dc3de4145817a03ec16e8a6e817b051405e80ff8a4203fa05ec165028a14840a48353017a1ef407480fb0492130c1368291098e259c527429189fe56b4328887484db03ec22a424981f6259c4d340bd897a13fc07d80bd135d05960a2814902ca148413685fe82cb0c4c29080fb09f505160a480fb01560514124911d046e1ef4074816505aa4fbc9464249828a03ec05594f3137212f426384ff06a603a454c95ad0ca21eb44b042378a3a03fa0a4c249029202ac29a86e506a613fc05e84ff0332147407d80ab0a6e1f1c3e490c3218a129435e83170ca2105c8884149815603ec54784ff0332147429b87d10efa13aa0a2c0fb0626051207dc0fb05ba08da07dc14901f60cb411b8521097a1ef44b38b18846f052407d832d01560c4c85a8917164905f606a95c2829303ec1918353029203ec26184ff0a420c4c25e84c70f7a03a4303846f0a6e1f1c3e490c3218a503c35e845106ad052605581490f7a245c59e4149897a03ee0a482dd01f605242908801216a052429080fb00f20f3429b87c9218a05f407d807913ea03ec0a485210bfd05f605e940113ed052605580fb029242d448b89e0829302ac07d8079029227fa07dc06d03420042054d5170ca2255a036c0ab0a6a18c44b480fb0156147c03687bd015101b625e806d01f605f40cc89e7068e02ac2ae41998f7a00420bec23705ba08dc0cc817c846f066428e80fb015603fc535419981f601b40558199020e08dc4f84225896a2dda0ccc0fb00da08940cc85dd046f579c4f34199844a14d423180ab0331089607d80ab096a2e320bec0fb00da148427f85370f921c842e740bd8a420da405e40fb82fa03ea0efc135248d059605582f5154d03ee036835309fe02ac07d87bd0ed20d5207dc4bd00da03ec1a981de81f703ec0558b49151d05160b280ab028a26e4513856d070d0596055850109fa2a8207dc06d06a603ec083816503bf13fc3b441658156285a0a4c145144e15b437f40fb80da02ac07d85dd14564e7440d877d142e1e8c85a89e081f701b4055814501d2147425a86ff183502f61a39136815702f435880ab01f603e4299837b00da4a0c93d877f2a5243ac0d2804d0212052207dc19b017a03ec0b28011032e27d20b2c0bd00da0dec29990b5009a0d7c0d0831301d20a6425a89f881f706441d340ab81f602ac1078078815702f427f816503be004493d85c3019e02ac28f8a0701022ac20efc7bd097a02f40ef84ff0f7a14740b285370f921c8411290a9135508960b280bd03be13fc3de851d0a6e1f24390913f06ca4f248548a6c83bf059405e82250022077c29985c3046e03a414680ab09862c7a146c6b1053908de1128011017a12f42e1422582ca03ec05e87bd0a3a42d418981a10d0227da0efc3130022274434589f682cb02f44b087c90e4205943398a6e82cb02f407d8165122e42d458c4165817a0c4c5d089f52b1200440d08a6e81f701b405ec0bd01f6052c0b291e30645059605e80fb0296478c27f85e7017a03ec0a5927b019e478c4b087cb0e1a251451c40fb817a03ec8f180fb033603ec0c880bd01f60d4c45b80e90a660decad0927b096a0bac11b853514be53c49e9861f0e0a028c0ef8225150d03ee5a480fb017a059414b89610fa21df441e838482cb03ec05e878b135d03ee0b280fb0493140439e801081f709249e480110f7a13fc28e80bd0a6e0f2c07d424980221ef427f83470a3a02f489b846706ca4f2452e4165802205943de84ff0a3a14dc3e48721217d059600887bd096a02f41a9851d0a6a2a2437f944f150e17a4076810b0b2d03fe27f8c2e81db082404d9610817b03fc0cd80ff064614cc3588249017a03a414e8144817b147412480ed02ca03fc27f83470dfe259c89b846713b20d944e780bd13a509260768165049203a40c986110ebe1dbc4ed42498a3a12d44b389da817b027429a868509be4b143088249075a02f42f485890c761fcc3be94b10d5505960b281110f7a1474076853301fe0d1c29a84ff097a0b8c06085370f921f44862877d0d7a1afc2b186510bd2581c2ad8415074a0c84155829105190c8625d89e885c71ef425e84ff0a3a14dc3e8877d0dfe0e1418489c682cb03b43de851d096a42d418986ff144103fe07f8165009a49ec0c98611019e00440cb86f105c5059607f853306f603b493d95a129d20a641af819705c6564c19289e681ff1ac429980ff028a059414ecd770daa211a0b2c0ff01da013424e84ff0326184415884c313a903fe31380e90a3a03b414b85350bfe059404e832106a6259ca2789d50bd202f41d284c71665) (ReplayFast.packedGroup 6 0x293423389a7052230ac3718a55019a18441a68eef14a2109c25f8a4e86fb0d94182819506f9119e148852d06f6061406793f514aa1b8c9d680cd0a221844528840d0a461164a4887a0804717dc0118747102e43bc3a2834488bb1a5c44544558a22524a228c5552a3510ee56080ad15410abe2fb82ae886717a4864442fa16a05c220bc29d031e083220ac04907750fee1a6938c869f0fec01f91ba802300441a7420b8022082a177c01105dd0e4e0088392879b004456e4131802204c21d3c01113bd0e7e00889ee87230044265438f8022133a1c3c01109910d8600884d086ab00445b7434580222a0219ec01117350cc60088bd4865b00445e5432b80223042193c01114510c8e0088be0864300445ff431f80222852189c01117f10be60088bf085eb00444fe42f380222e9a178c01114590bae0088a0885c7004451842dd802226da16ac01114390b2e0088b3a854b00444e542a380222b4a14ec01115d10a460088a5684f70044546426d80222ab2135c011152d09a600888928493004454f423b802229d211bc011154908ce0088b08844b0044580420d8022290a104c01115e508160088a6883bf00445bd41dd8022301a0ecc011182d06e60088c0a835f00445d741a180222e020cfc0111689066e0088ae915f650040ca938e8333018ca814197813657920bdc52908d905b62969213280e0a7a0a4c16d0dba174c0a486e3084e065c62f837b185603340748611238e0e3c140819902f62b8c0e386da82f7034429188c503361e9c51c875302f5066e057850b0a4623143d087970bea4ea20ccc28116ea297c2fa8509081a148c0b580af2026123c99941978dc624d40b684270ba6052436e86e30a560dec06691c7050229e49e98bc50bea02bc71e4191832228cc0588a3c832302b40578ab682db1b742e885d302920774371828102da468400883fd07e2372417c876120321a6c1c9903a82db109c0b685c9130e39b451e416d8ba6052436e842702da063cac4834b0f5e1b44a3b416d8ba6052436e8427069617240c780af0f5e2b0c1c187790fde429a0a4c6e3029205961bc92fc82930d149ed4145865e4bd209cc011184104d634d8f7c823701bc943411790860fcc9444107809a03a429485190a824fdc09b93f51886583419781072679040e02680e9020614a42898541004a4fdc09b93f518865834197933d23fa041e004806f27562d6a081c04d01d222dc08040ff80222cec5fc93cf16f5009602680e901fe1a0c08190b50202144c91d8025002e006429485410aa61182080c0110aa103fe02685fb01d103de1a3820c809b041402640ab8a0a58da044c52d0afd01360268089020603dc0d2899281130224026801103420bc4591842b176d02260558089009a0bc40088551009a068493d860b0bbe118c06780ff08562f7417e86f1208e1844aa540ff8022177c1a98b2f169a0bf41b2880681f30d4c1bf87ab09ae0a8a044c089009a0bc4076c0112b7a2cea055c27b009902260d0804d8156041402680ed16be261c5b28089275e2c2a076c0ab020a01340768525011203e407f81070bfa1494a4085f7163e12dc58d40ff86de08cc9b440f986de2c642fb936881db02ac4c38105009a0224ac98b2481570134055810506c102ae08280aa817b567435e40ab8022013405580bd17822e6c1b580ed00222c8ca4b8bc081db004485a8bb701a2394205ec0110596190c5db93cf164502ae008804d279203b43368105174e0d9c0088bc10a4a034431286cd104a1d3c37a92210fa619fc591404d817a4d9402680ab130e041c1348b768157013405e93650cb603e44c3939d101e2054861875701560a945b893af161902ae5b3935116f9013605e9365091a02ac07c804d01fe041c080816d275e2caa080d59316a903fe02680f9091a02f40559365273a577440790c32aca564c598404d81f2123405e80ab01fe041c6008525009903fe05e80f9091a02ac9b2852d273a203c861833d096e03fc236835717e503fe9e7845c81f749140c1832f23f903e605e8297011102f600880bd16f603e45b780fb02da2e4a07dc011017a0a5c3218b1501f6041c5c540fb8022196c28282cb170e489c360832b08f503e600893c90aa103b686c84e3062e4fe409a837303be0bcc983833123fe05e205ec01101da154416593c9250649ec09180cf017a57740ec87730eb61f143368f0b0c2208140088107183103b6008855100220b2c3828bf8817b00443828bdc8113483c28994930a5a0d7c0129145020e040c05a80bd003204cc26e80890cba01bc0b486a30502067a05ed0b508c102ae941812f06f649ec35885130a5a53c408381b8810f0f5404340a58c62319203cc5f7027101b6052801180da066c036819100f200448f1806c80f301b40cb80110156285c30d84ff00f242d415889d480f3004429a80ab0dca285c50784630bea585c08d404d966e4fcc5bb40118022013407484ff00da02ac29a8079151e02f407c80fb222212d441082eb218a043453783530d7e17a4076810b096103ee03c8011009a03a40558a8f017a186c29a86e50cda19bc53c93f903be0974135903681f302ac547861b0a6a1b948488a86817b01e429a80ab151e1b9452f861d0c620a0481b40798022068400890b5020e0134074807901a2089203cc0ab096a0c7a02cc20706b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c30f80d1214e094407281ef15e902ae0cf80f701e202c40dc81c3034209ac1ec93ff1826140405541a1837203dc0e1837727ea287c0cf81a1061e2bd20d0c0f110d9067e0cf81a1035206e605880f1084506a6135837701ee070c9fa8a1f01ee016c1a580f10a1a22ec5d890eb066255c41be41a1816203dc5a3819f04d603c4ac49659167d067e05880f701e2040c30489d7168e25444c9847b01aa2c6c3ea80291681057e8fa953e824b0a04304828281ef0d3485c80f1816203c407b856908fe118408384b281ef02c40788c2b01ee065450f40f18182070c07880f782ae065410590b5275e275a078c51f01d1030662980b18162063c1a9810304d502c617781d903420cc41b2849903720bbc09880f102060b543ea832b068e55ec3bb871d0ef21fbc058853301820a34074812509122f443368f0b0c2203dc27c815f0d4a18f2060c1a106620d9424c81b905de04c4078810305aa0d1cabd87790fde1dd43aa828701620a6c0cf835f01820a84068861f045218ec0d482012735068607884030262040c05882ef070a1dcc3ba87790eb243143f795ef0d0a06e4104829303410826177813101e2040c05883850eea4314af781b90eaa1d0c060819f0bee0ca410441a188ca137c346861101d218ec29185e9088e581c314840b2bb20682201c0f102060b5417787d506550766af381d881e3100c1b2836906ce0cc40ec81a101e249ea201c2ef04d60d1cab94353832a0b520e1c40304d614d40e181131761070e0ec840304d614d429081c3143e0d4c5f9830b070a1dd486293bd181a42d45a3829b170605f44a880288a6b30540e18a1f0972304a201cbf30a42070c50f948f0eea100c57a45218386287c0ca8bf2838730545f981c30a3f0134259c18f04d5070e5f981d926ca1404026826b0932143433c896f181a2d1c2f484b30502070a259c1d90112081c08586b9096514766d984971ac90c1e1838b948a17142c187830d05e5142e14e830b054509ae542850b04d6055c9ff88b727ee310c1988a99019e29842c381c7147509aea548a990a1630ac135450b952a142c54c94a90a3a2a64285c26b0a165964548451d82ae09ac29690d906620d3428e8303147514760ab826b0a5a436440f83308a171b8c542834d19010cc65e1834d0a160cc428e852b0dc6147c36f8bce8a3f0cc4288850b275a1476a548bd68a1706540c78a03020629ea280c36506d22f5a12dc01f04b513e60ca95a888430d140e38204883f4a0c035927a85570aac179834b04750aae1a3835104f505be0c7829082873fd424a8eb481e314cc21093ff01d2035c246861709be1a141328f010926002a011c0230596050c13d8101003a0aac29992830efe42cc078838882870404358802305960ddc0b78143026254a42be817082870404286816f05e6050c07f83cb063e4c5c93d8725019e1c344a2829c8287050c081827b05e604049e4827d065a0a1c0858321079a57220a1c31f02e213e49ff841f09720c840a1810089f30c7c0d784f90a66040227cc37705320d7c219c0230595108686c81708483103421040a1826203fa00ec4e30202007405085170a32090418f82ff06eb0c4c08082f3035e0d4c1ba850085ff0c4c08787050282077a120c101003a040c050c0a1025f22dc0b840a18262147200ec101083e02841798131003a146413d817106b2008c94182cb025e0d6c2be802305960dec27c84e303be0a042dd93d30c3e10cc120401d883e0bfc026851700390bfe18981d704f50286080850b020609ec9e48023065a02840eb831281430a1c1a984f908361454190865b273a11acae4881505fe1d5c3d484b70141147613d958901fe1454189450b863e12e419085170a2a09ec0b88509ab120c4a280c1010d06539c77744ffa29a454a233c5f90fb1105e2fb85f5156d04e609c8309082d10ee109843a86d716842d285a71fbd0c960ca86f684a70c14185833c835f0bcc1908623065902c616a81af06160be2057c0af01620a42090c131032a05c4233820a81ff0bcc13d911d064103b61a5818f0242158a061d3510c3a4462011c1010a6649ec01180cf015a2012011c37b0a665684011831f04260cb43b2827b01fe0c8431182f3018603b207fc53306f61ac428b814301fe509c6bb8c7482870dec29995a1064a49ea056c6110de1008e08088b701d2094c0ef927b009a4f241bd85332b42050c179827b015a008c14e42538c3e04049e4832d06d6080c45b80e9009a09ec056927b019e094c404874c81970d9c10180cb0f2513f60ac8dc089f705348a791848493500412444ed89da3f740f38f9689db07d40f78f6089d7015c7f296331b55134642983e907be41da267cd8702a63a720aace9d02aa3c62265c15b029e3b02264c83b245e27d2263c32f2a9d10562c984148987130c18783071789130e571830515b112f630d861f171112ee30d861f16f912d6273925089631cfc91d44a5a812512a24ec13f2bc6006a247c61b04d911fe27291e0838718c40e18f0888f70414295837b0b52119ead080c28523293423d8821104a20a486286f50efa50045288a4d08ce29641a68369052214b42368a4f0c3642e40ca837f134e11fc52a898f019e03444c98a4688ff0a449b28a4b08ce296430d8c43026e4fdc523863104fe033c72f858688f7119c55d8a5888cf) (ReplayFast.packedGroup 6 0x75623c847d1ef60aec260412f87723dc412d8f751efe04bc3518f6c825f0ee47b8825b1eea094c7b7858d1efe1a5c7be8057007e488c7ad85b100c20b2409781d52a7e4a641258e74825f0ee47b8825b1eea094c7b78f7f0d2e3df4249812f08f21ce48ab83910787056c76a43c18a5235da1dcc3cf00ae31fc7bc85b71eea0a847b794210c6e3dda1c7c1591da907460e8826a86c31a6c7ba41d180ae0e3c7b783f707721254752836100aa01dc0a58f750b4a0f047b681f7029a3d6c1e187db0fc218cc92581d1010e00b40688e2b0c5e39d21e1c7e724fe3dea1e0c3b9092a058c75243bf8d2a3dea1dcc361071e3dbc02a807702960ee41fb83aa87733dfc1de869701990eae7ba85a505da0e8694582b086c3052c1b0438f82960d841de8077073210140a586931ef60e1e23e9293059744bc165437d85ca3a921bac69700d90d861c98f7c86af004c16792ac86a706a40558f7501523dba1a8c08501060a921a7c513009a4d3c074433988be4572198c4af07e612c2195c3392b9e0512194c35b29490c5e18b8f2f04a63c8a18bc25b05423c7a188c5290a8a15041f9935c861f14a425593ab09ca1502186ce15092a38da185d00704a6404217fc25b20050be6312858726c2071c5e242ef8c1638c47158e3d1c7607a420b42ed87aa0e3a175c3d507410b5e1ea91b085ab0f541c342cb87aa0d82158c3d5078502ae1f280aa855f173405542a187c602aa042c085015501fe03f80aa853712fc0554293896e02aa146c3e1015509ae1ef80aa84b70f74055425387ae02aa0d7c3c1015506a61f480aa8337006412d418786e612720b6c187099d0446088816c8327128416b412f8b1a0d3a082c365105d03de187830b060a2b1a06dc83b0992270a054c58d109d028661580a9020a036c37d831b020a02a406d80a10df603dc2978683032611bc25485bd0ae604bc12b8487281104be3da86ab2b5a0bb41fa915f041645d420e819a81ff116c26c845681530284467837b032604149fa927b27fe4a0c06780f701fe02a41058463032a0c947818f1300ee09943518099087247d41dd40ff820a151a054d3ff01ee51bc16f90b501264b2401d804706363bf43b5819505490286082852f0142040c18f80a9035e0c841ba85810a0a184485a82b1059502a600e852f0d061ac423781a90326008c25240a184f604bc05480a108821422054c12f020a03fc082827b025e14bc341925d08de007405440f784a603da082cc2b04d60412059c665016509ae297826b06f656840ed4105820a30ac105826b0262065417f428ba4ba11bc1e2410598560414135c12f0261094626280aa848311bc2b983c8847308fc7d3841703220ffa114c3170ffd082633e86ee83fb12542498ebc83df3adc24b901683b3065425d41d3880a033422f92b28397186c11c41c38c362c0a041c083015506e64c780aa815f182c1578e23015e10ec5a741a988de152c27b41a18c6212ec6e1419fa37e55e20c3c159029e35c204cc099081202aa0b9c0430e323b3c2148d7682d70efc055415786ee453427f881d1f1e07f208ac131034e05c207bc2eb05fa0bd2078c68f2a49033620384d10155032e0399286818f031c05540c383be06541cf40bd81461672058c5f7019502ae05580c30162562413540ab81562fac17c8511017a4eb45f940c381560be405e8bf30dc602ac17c80bd17e614aca4280cf016209ac286816b019a1844b2c949317d6143c5f6840d018603dc5f740c388d615ba05ec05b015602f45cf85270c3603c459980c316e603440b985870402074c33d833081e3186c058911504d5030e05580bd173e016c1bb952905f203c408a81a5242502f606180ab02ae02f40d08bef0a4e030c05582f9016209ac30d9365141a42fc38f872321861d6438e9111030e0c34570418781560be49b28a0d06e614b4249845b019e061c09195a915c102f629380b104d6143405e865101560be4078850f02d62faca3a899f081a1c9439484e10f3211a49cb824082af067c0d080ab06620db4058826b17de19bc06185272bd21b22061c0b104d60d4405e80ab05f203c449b816b02ae4d94145833117de0db49a882871042209438990c50e9e196432a943f0bb2042c044861b16e60c4406880c304a247542d383b8817b02ac17c80b104d60d64286819f03422fbc0d4815726ca02f419841a98156067c0d08bef0a4a02c4135850d06b23aa405e94d5101e20641988b3321861c9c05580b104d642fca4d8b9f03462dca0d0c0f1015602c4135846f281e0eac0ab948f10420d5a0cfc0ab01622fac0eb826a81e302ac17c80b104d62fb428380f117de0d640cf9365066202f4055819f05f22fb432d8b9f021202245b986570ca603c45f79365066219bc1b689372b8a563c14a85eb038e072c222419f815628340558bed01e212e45f740f781560be40588157292613942b440f1815602c4078815727fe310c1988b73158a20943a7867b12b903c6058826b01560d645f694cb0e3e430c88e8b9f0a9a0d5a060d5f32bfd02c605580b1018202ac0788bf305f2486c2fb80cf274a0d8c90940f181560be4295837b1ece531c05580b10c221bc4060d0b5166502c605880ab05f102c60558beb01621c145b940b181562fac055860908562cca055c0ab01e203dc0608b8322b61de43f7870d0ee6)) (q (ReplayFast.packedGroup 6 0xd941ca87790fde1dcc3ad8269091e3c2c33686130c320b4c31f828705120af2058c27b0bee0d941ca87790fde1dcc86183fb09a6084c13481c50162081408282010b96069c24781c50241069e365826d02430de411e410584d209ec2fb8365072a1de43f7962706921dd486286bb0e861dcc1fd850509ae135411081050ece087401982890b0a048430985e48243589c3e086390dce07a496540b18bee0d941ca87790fde589c1a48775218a1aec3a183fb09ae13543b9883f0162080c47681c700661d9c2c2828903621cac37386150bb5045642f838d0c2d03e63a0806c81c7115403640ad8d86005203fc42909090056002807f000a531c056820b0a66045417a8015085e0c7c1528309070a1bdc387877506a2029c862939d064e0e9404e9649099a11c43008603092102b62f0820b073e034405082f10a460054299837b0c3e0c7c217812122b60d9c45782f50ee61de44b7936f0eb21c342f4865b08b2038c39b8326802b005403f83a6802b02941bd8533030649ec0508805197a47ec00a40a5a4f6033c056407facb2082a002c20b05c6285c29680a5000a0dcc03f818f01f101fe0028373014a0b8c296820b00fe03e64dc90b513c24ffcad09593145e27c406a8029145617f4149407faae2285c03f89ff070a0c244e6407f942e0b8c00281fb13720d2c03f89e1034627c4a4783ee80ff0b8c00281fb296626e2002c0a5000a035c06a8a1714160d94171852d041601fc0c780f880ff02940028a1701ae0354505836505c614b4105807f01f326e485a81a713c227fc37680f90cb600a4515407f942e282c1b28838800b282c05280cf142e27c418580051372063c03f87730ef21d6438687ef01ca27c405280cf0fae429c14680fe80ff456c50b40058616285c4f88365014a033c42e820b216a216c3eb863113c209fc9108dc3069233a4784874d0ea2136c070807f010a4c9c3a1879b05124ec410d80ff0be617b40d881af00090c2e171820b08be285c3eb8631203e09fc85a89b9031e3cf2052ca17041602944f090b51372063c171899313e21f5c41b40a584260b8c4c989f104fe1f5c05242ff84d6094c6dc422f86160a8417f4227810230d46bc822b045e089c4198c66860f06540b8801d216507760ee831286033e6c04340358af200d417541dd8ec60772147c28f0cc2091216bc0db05ae2b541808ac885af48bc18342d59c020a846f242cd854235f2164c16b01d108c66bf82531af907de02680e8825f027c0974045808a10dc8ef40bd8a1e11bc9b880bd09ed07466f984931c1d04f63718164826b0cf488e8322825f10b420c405790161ee2028cdbd04d6403a01ec6cf28c500b60978d8f005a3a940a98051007a3db402b8f75035204d416082c71eb64aec7b88495075504d60978d8f007a3db402b8f7503ee06a40168ea500a2054c09a80870dfa1c043199157094e0bb47ad848d092a44e47b84135825e363c02b8f75035200b4752805102a6000c0188f6f025212541be412982520bb202bc12f1b1e00b475281531d5a3df41c98f71059204bc6c7802d1d4a054c7568f7d07263dc405590971edd00f609a8f71025e363c0168ea502a600f47ba81a900ae0fac7b780310af20f9c7ad80750b8a04f493082ed0f6644d416b841b0452082a09ec03d1eea04bc6c7802d1d4a054c09a8f710352015c1f58f6f070e0efa01ec1351ee204bc6c7802d1d4a054c63b813d01560d4c02b8f6f0b1a00f402484291ef64cb48dd8f5b08f212142518f7d24c219042d782cf07220b3433b413d826a3dc40978d8f005a3a940a983ed1ede0e1c1184135825e363c0168ea500a2054c135849507260bb47be87b1235e0ac42d28360805b04bc6c7802d02ba04d47b6402d825e363c16a8f7103a204f47b780ab080200b47ba839304163df422f8374826b04bc6c782d51ee2015409e8f6f015600b47ba8d971eb616c409a82b10f1e0c540ea413585aa3dc40168f75092604d216ac12f1b1e04f47b780ab005a3dd4164c3f100ad04f60168f75025e363c09e802d1eea0fdc02b413d84d64ca47b8402d825e363c2e4802d1f4e07dc0a683151eda3df496c83931ee100b6164813d071e1f8401682d4871f0b241c7812f1b1e06a409e91170aea3ddc21a8056871f169c2d18f5b029a3df2016c12f1b1e00b4715843700ad0b563db924b025e363c0d482d51eb60c541768087091a44e402a8f70862b04bc1c78d8e85ab04bc6c781a900a60e3c04342c9827a106c0978d8f03523dbc1d08315006215e48cc912905ad04f60978d8f0352172416a8f6f080a04f47ad838f07cd04f60978d8f05923db40ae92bb041604f489c42c9825e0b246c74315825e363c0d485c91f4e07dc18a8f6c874317240978d8f035210142d186e11ef90b560978d8f03520b541becf7107d6015a164c16305910b560978d8f03a20b261c7820a8497026c0a080d883ab455c176412f80ae04bc1f98f7103aa12540f08ea483ab04bc1fe8f7503aa3db41fc8f6f07e63dc42d2824b21e23d6c01d878303c2052c75282ed00be0e82125c12f03aa3db43ef915707860bb20eac12f07e63dc412582c9025e0fcc0ea8f708593123424a82c8849704bc1f98f71049607560b383fd1eea16941fc8f6f00761e0c7ad806105621e3c8ab81d505a90b26a328ea48497124c24a837d1ef9) (q (ReplayFast.packedGroup 6 0x2de2bd81ac81630354a8440ad82020014058406b8142040201cc4cb02a9002655d861b2231001600280ad02620022014c1430d3200460fe81ee801300140148103015a42d4004850b00da0a0c77e831b0d324ffc00580e9092e124c74b8f0100e6185c0804009805242d4002810300220c7a002c029020e00a428c91e1005242d4002819b0226076c28c80390f9a4cf405b829f02ee05d474a845f086e0cdc29685410012491403780c70d461a7412240098a5a150427b809300e611dc06386a3051d001601490b50a3200e43e6933d016e0ab413c829f06f605dc1cb81750a5a0c6c9078e9508be10dc90e84f70012047423780e90a8200149228073047a0a6c06d400580de031c0028230807300a4296832f2b42060c0be852d065e060c1ae9215066a00a485a851901d606ac907845f024a00e416f80a3049a35dc22891e503c100e60148175065e0ccc90a835d0a5a060c07581ab241e117cad080d900720a7c08884fb04de059408d40398a5a568427f82308053040c0148039015a04c201cc06b007204940ba820b1dfa05746bc406b807204940ba81a1041500e60928175005207ec1ae8513041600e406180fb23fa264c9dd860b050e105c27e40398052483c09281750416089415b810f01fa044c1ae933d0a2614b41c4865d217a105423085410d4610140cc8073248900a6035820b005200e405d831b024a057477e40bb841601ac0148175089a089201cc1751af200e4226828280730c6c6bd80f705ad00a6105850b00d600a418d95528053082c285802900d600e477e80bb1af602040bf40bb8f764fc43f8403986e600a4035820b007208bc0bf80bb0506020461a93ff01d20dcc05a82db044e04fc306417f853a0a8c1a3823302fe02ee05d828282ff04fc0bf4233816a0a0a0bfc29d250642e411940398f7600e4974817e845f01ac9ca4029805245140ba806b04160896141860b1af23c1c0408416805301ac105850b020249ec20f80a1019e03a425c82250a2e00a485980d50f190896112832101021bda0bbc33b053d01ae0568987018602b407d8513045e01ac8fe8177022108be06180ad02ea082c90a8993072e09e418d81a081f7144c29680fa82fb03ac004411181d605f40888c5f01590446056933d065e06ac19a83330a5a144c47d817501864cfc141822f000a04441e9422f815a030c14181ab02ea14b40d280050237030c056828302ea046c27f80c6823702b40ba80c3080a117c8fa8283041609cc0d093ff06350446056933d065e14b428988fb02ea030c088802909e211bc06a827903c2101419c811b2272082c30581d91f4e105c81641e18a0608ba0d5d19509020442002d0a10d460684105800508be05940d581dd8852012424294f68357186c13441a182b60a220bed20f015905d60f08285248902b60d08103032a02b40804011820602b4002836904160e9c1a482a5267e0bd418481ab110a0dfc01683270ee609e4861837702fa149c365939f0c22077414c81750a6200a49f8801083bb082c0be833300520ddc00c800d01ae56e42eb401d803a0a340bc41a18866030e85a81a1004a082c183819504fe030c0ee828da4f60004941427fa16a082c0ca802283430a348a280b501760a7c1bd80250a5a09fc85a820b0c120654040828103410a368a280b501760a7c1bd8025216a082c304819515c62afc3b18aea851305646db42878a2614b418d82b71f4e1a8c2a0427f8f7607840c0427d80460a0213dc189032a2a1a136c08f00d232f20b2c5b30baa4d2c8e583a302c908c611880ab04d63c7a134d01504a6402a126c0a30136112a124c24904d602ac83042499be6094c6f2423d9fe6094c7fa423b8b5e0d5a11bc2371bb609ac82a42378156094c6f3422181c238da10ed2bd26c5086e29d864482cb1b640b28438842b213c24281a78aaa069c00b9152841f3aac6b681e71d65083682d826b1bc1081629493b708de058c39d42038406096c0d48dea80cf14a495d806718e1080e6fd826b20f508061008ddf054237ea100c0ab035241a20e2c1c51bd6094c6ef41c5815609ac82c41afa5c64cdc0789330834f155c1d6841882e3119c148413984b635fa090c2cd1b05041627184e5272502c69e480a581620294361850b0029029604e81712506048c052831f0e36020414e40a5aae20e1204ec10104f60294098823b041a0c241c287790e1a02741a2927b019e25149e482dc813b029413d8131047602842998105040a0de431a8775218a0bf41b282c10d6209244428237013a0f2c28a8c75250613c44ab410584f60294098823b0c6a1dcc3a580d1041a09ec12382c1014a04c415582150842103a052c171020a0aac080927b019e4a0c09193c9068a0294102827b049a0832082c27b02e202941028367041a0a9c1a683450606041416c826c820b05c405282a7068a09ec1a6820d040a4a0c93d8123019e0932052c27b014a0d14082820d069a0c0c090820f04d9041613d80a5068a0d9411d82ab05fa0484082826c82434e8c13d410584f609f4442810b046d02960528291279216fc13d826d055604e49d140a5814a0402058c131279205c2052c0b1068a029426f40b184f602c4181820c816317dc13d836506920e541fd87750a0a431435d80b104f60d941ca87790fde172c13d8365072a1de43f7863b04f6) (ReplayFast.packedGroup 6 0xde09f81e10069003e09f813722f9000e09f800f000604740fe803508ba04740698161047a00dc94e8281203900de0458088806b4b9c007c16716b64fda001c03b026e003c04883fd07e6059c246814b006e41bc02e807900ae40f48208ebf208611f41c887b30f6244d42a482eb006a000c721924904963a1a03cc0c50121017602e90570b0641fa02ec5790aee417202bc48d00ae3f747f08eb11faa11f417687b30f6244d42a482eb006a000c7199249049639ea02bc05720ae3b2c83f805d058e11f417681290f66000c89a82ea80af169c0f68078806f024412683f3095e0ff40b3848d0296041401b90411d96015c0628fdc80af079402e82c700ae4c440e685ab048e4a7483e4037849a0fcc257800f02ce052c0628117207a3f2401b81e90b4e0ae43489042822f04fc246917d03e615ec1b58078820b0fcc1fe8167091a052c7cb8f831d4e04147b080c5822e0312007c13f19b600fc0b0823903fa0fe4007953f09b901e603c82ec820b129c02bc05705d9039e1e88257042d00f609f84f109ce088c2f184ab007a043a00bc697095d003e00780170121034e0cc815904d20474073826d013205841128691020a05840b3813f007605040c080d32c1a047a082c19902b209a4136809902c204741128691020a059c05a838b044e10f42ca94e3238e09bc810901f200a09ce23e81c284df3fdc324901a84db047434b81fd247109a60248f7284af162c1d186a882cb2b941498ae6803b059400e421b84360072033c06700390816102801c849b0c4400e4245869e0072121c30f003908f6198801c847331c400e42338782007205ec0bd003904f609e801c83a7074c00e417b82f600720cfc19f003908be937801c81cf039c00e4227a3420072112c4b1003907f623f801c83f712d400e414982920072044c089003907e69ed801c825704ac00e41ef884e00720f0c46d0039077e635801c83b7524c00e41c785ee00720d8c951003906b64c9801c8357150c00e419dac7e00720cdcfb10039066691d801c82ff4cf400e417da69e00720bcd34d003905de9d6801c82eb4d9400e4171a48a00720aed20f0039056691e801c82ab48dc00e4153a3c200720a7d22b003904fe294801c826b143c00e41318a5a0072096c45f00390496371801c823b151400e411b8a820072089c53f0039043e29e801c820f14ec00e40fd8a720072060c513003902d6288801c816706a41508db8815f007429489830d2e0a2a019c5552375007e00e84ef09d2150427a84f3025600cc00f91fd0676484a03cd159222d00ce00e84e9003e05e402080b502ed007e00f803302c64112019c01d003e13bc27a84f309d2150410d812b067601e46c8801d04ea1acc35a86f909de13a4279920100860cec01980af01124f4c1408238806700740b482750d661ad437c8043021a1aac0a68d8d006602241408598815f10fc2e2825680f3007400f84ef09ea13cc2748541043604ac02186b50d660cec19f86f900f205a405780730dc21aac0608109016618146428d8d0112484c9e9828123de146c557829115661efc55b40c18d660cec335855527ea44f2057c16901d6031c21f8049057e047a03cc19d003d00ce51a81d71599007e277833b003e00cc03c803b109a010c19f8667057d01e600e84ef09ea13cc2748541043600cc1fc801f299a0aec24593588067007400f829709ea13cc27784e90a8204ac10580790182041c0a782bb1862312c01986a3188900ce00e8c3709e600cc0f480af187100ce00e8c370b0a13bc27a84f3043604ac07e8c390b4e445c3ee9167016e06c41098033019230b207ec01d186e13bc27a84f3043601c4170869925463134254864107d61e1461f40c1803a13d427984ef09d21504095820b003e056403c40af80e20b8403392a280f3007414b84ef09ea13cc2748541043630d409680fd02a60aec6368ca900f207d40f38ca31b2e323203cc12d0b0a00bc0d8873122ce1e1c3ee9293192e0fdc1f58ca30fce326a00fc01d09ea13cc27784e90a8204ac105804306821ac400f80c1012e4804121810f015e3294a548078821f06240ac810e803f007419d95970076007c14f4111892603a2087c1710c16311a063c405018d040601b82b881db30dc1cd8c448177109400e406d80da0bfc80140ada1061a8c035c02d00d61daa04ec6a32bf601b617f80ab1b7501ae0f281f11b4501466de81a900a258b480d40238352404200ec06b003a008c0ef401d803a0dec080401d8202091c056854f0a6601ac196801d063e027414b806d053a0f3413e81c71f66479c34f86a32b4a3f047d380852ab60e1c7da409d80d601b404e86e5004610cc1bd86b10a6616ec140835b27a607e41a1409d85e601ae00e806d0dca01ac3618015015a07dc04e834b031e04c405d9615067902ee036806b003a1b94361801503ee02740c78131015a043c09a850d079603b405d410f80da01ac00e86e50d8600540fb809d0696063c17e95712b810076002801c814b45ac88b401d803a04c4035814b020202944249282803b062404e819508660d7c00e8100820f30d40ad8c3c81fb057464940fb8e5a021a07bc32101ee4d945e380fb18020db414a82af15c903ee1908c5301ef0c840818a890a5a11b40eb8bf481b706a46de40c3835202ac835406580ca09b205dc0ad06a9)))) (q (q (ReplayFast.packedGroup 6 0x3e9c2bd802f00a63ee2033d55b021a3faa003c00702ea4aea02ac06700c6001c02783eb00aa003c0a58fc507ce4032033c063000e013c1f58055001e004c0a580870b7a0e2c033863720160f9c7df4087800e021c89e92d100e605c2043c07506321a64102801f01fa041c91c84f1000a310c9fb91f500f901d6031881080cf40241f38fbc801f001c031800f00ab4aec03a85c5227208a495c400f80c6368c2d3804f0b92001c02a8db9001e370403385950b2200b47d381011b89003e03186371b8637242de81250c62003c0d8913c80cf018c6d185a7000e004c02780551b7215e42e4860b0426019c0168fa7014a5162033d32f20de210202ac3eb1b79013e009806308c2036a009c063033e013c06d84350026001c33190d1086e172402a8c3b1aaa05cc033955b0e064c02033c063005a08fc7d3821915662af4081834d02de42e202ac19f0351014e2d380530602445a027c5c9016604b404c4045825a054a003c00700c601144088137275501160039289027e123403185c90046031c0a580450632556c016857b05da1edc3f0804f1f4e019c272811a809f445c2d29018808b018c2e48023019a04b4101400780c6172406680c7000e556c086819a800f03a42e48063005a001c7d381f51b7612542498d67029a371a003c02d03ee018c2e48023018e03340a580c1042601546dd802f0f9e1cc49258087000e013c71b80451cf901562bd80e900c61724011814b092a01546b380c9016e058c0e989b11b6d03262d280a480ab00bc02a80fb0f9d03060fb802d00c6172401180cd025a052c06481911aaa51ac71b406382c200ea030c3290505017e10784971bfe3fa40f38fa8807700ec09881e102e2315c0af403b82e204c40c1832f0076030401291fc8077017c01d953f02e1017e9418171032e04c462b818302ea0a04a56917d00be12340ed80f080bf018c0a580e9047a000c34b83bd00be0184158861906d6409a030c1d50f1d017e030805f1d5d03c6a56828102ce045c078817d065e05140da9341071641bcb09417d835e072208bd4ad050200ec0b3811702fa0bbc42c819083b703a403192290d2e08320bed06f0d561a3c0e0406380c604c462b406383b605c4031813103060cbc0ba94ad25060a040b3817d01d2091405a8197023a4b9c1f983fd041a1a3c357906f036a212c0c881fe841b0a04008417d800605f41de8668841302d40894203887e1aba005c00b1b8e038406f8e3f2b323a0a0ecc1352052401c1c38dbe8393212c0c882ee824f049c6c1826b1e5d06de9418c5703b1067e09881e0811f04c4717808f030200640cf401f866a007a084c09902120332062c0b50235030e2b08621041102fe09a944500d900de01b80b50186080c0be80b187a200740ce80a1006e04fc3518281050642d4106823101c60ddc0ee80b10f2a02fc0db822d03920312106d0a126520602101c03701cf030c0ce805b018e0a040738c4304030a0c85a8281040e0ddc10040e78d5639dc30781708187039c06380c321a21a7c8378d8c81cf1a8434e80e72652092201bc037012907ee0fd822e83cb07943184201856a025a0ffc279061907160e281a9041d07ae27681ea83e708dc04c816900e644ca0f6c0b502a507ae41a8d9483cb09940d641dd84ba06b20e6c18103060ddc8fa41c59ad20a846b6415982b2270c0c4800514710566002818f032a2692087c2810269041609f810e81530a0c13b8280802704141358013015241e2082cdf70153004c10180a900260712054c0a9002609ac68d80ef01fa4212054c013038a080c0548429188e37ac082814184660b22077c1dd015102be02480ef21be56aa009c0af00260e6410040af8b6e3e3c9948170802707940a081cd21a202bc0ac801304221a240f54013a1a23f9c05a9089085205cc11a8013267603a424b8ecc802716bc09f84f7093e3b3416780130e721f0c16190d72129056605781e502820734b168733001a53dc119842902b102be0a090690b6e4ca4763962d091a02bc8688fd703ca02d40e681ed257a08d42ea858f20da3e4432081e7047507b609f82090826088c1d1802083cb05040e681e508c241920e6cd331a1a163413140af8282377c6fd858d0b6e02bca3083b6815f1634623962d0e6600348dd8233085202ba0a0c1a91bbe050486b8e02828337dc6238141046a128c0e68173816a10a410e41419bee311c2e481ed016a10a48688daf03e6123409f817309ee084424f81411add07ce074933b092e35ba0f6cc4703cb18ac09f81cd842a1ba2019c0331f1d069e0d38df104b637fa0d3c26b035242020a0c641047504e609886a30235008e09c826b004504e66dd825b1b7d030e06182d481c7038c129820c826b02cc80380ab1b7d04a66ec84931bc5048609081a901563c8a093c1a90271045e197832a821301ec315805b08de04fc09a84f7034e213a03dc07b0766049c1da855528c20332034c13f00d1024608b8461016a076c351869d022e03f41418025050216cc2da8f0b0b7215841bb80891886060c085810901d2041420881ff02d6015e044810b02c208c407180570392024407b4117850204c41bb814f030604140b08236820b0124a7b40e3841a02ac6f640d3853603a2062c8730123063c30d8aa680f3038c2304057826e015c02ec29301d1015e0e1810b0111) (q (ReplayFast.packedGroup 6 0x82c2308075029e01ec0f9405f8006017c072948f0e15017e09883590a1a033c0c283630c36017c3394057a952015c4d7807914f24ffc03880e880f304c41b695c5052a17d454381e1055e28e2038c1310c3612340388373030a034c06781e107022a1a038c13114f2571425c85f515122a1c0aa829a80af04c4293861b02ea29e49da95c5104620942fa86f30dea00340f08003005a01d4091805701d101ae6e480e11c81003e0078dbe80cf04c405a811300b6049c090849f10250186098849906c615942b8818480bf1c7c392872921861fbc40d86c70c7a1af433685c92989015e337816b08a6126a02ac18f110d014e09282e880a30e1c055404f803e327a026c01f03550116500818914f1010e30d85f5274a0c7477740338e0a297a016c03b02d100360168bfb024a047423081491a5e0032016c02d16ea05d45e2836d01a20be4571402d82ea2f141b69379104a1bd40d680891886033c074861b052a03fc0dc85c9077a022c0248404804f382c2498dee804b06540164023a3ea583405e8032804312141dd400d800e40aa001c0270006003410f80cc801b087c00680428037096c0d48dec801b06b42308003004e031c21b8435001a012caad859b037e06341308998801b000c01380c7086e10d400d8025001a01542ac8567008a529412e804d03d6046442a81a7028e044200dc003004e031c2148435016a016c09380230262046c34c80b504ba098413282590506171c96990b501ae035487d801b075e0ec4010961f01d20594149818f147d0136030831a802304c400840438006009c0214045886a11ca021c2810045000e001802f91f24cec0b8402d83122a22001c02d0d3200bc001831900b604fc2308241020604fc09b81cd08ea047a001c02d005e016c34f8699077a000c01384610086067410081348087118408384370852010c09f84ad2bda02ba021c13f093e086a01bc13f01860034230402f827e082401383bd00060422016c3bd000604fc01380c508c20422013c6a300f2047200ec13100da008c0778050803311f42c182ea802f018c04c4011886e05fc1ae807f05890036026800d003a04b4066802f0b1a174405a802d006e03e435180190172009c37c8c830c620ea405d813106ee1b4c00880e90126005a008c0cd0df21ad4246847701e603d493c8010806f0334017828325e202b2016c01d005a05ec074402d801a0074026812d019a00bc01b83a9008605340388c8b008a0a0c01e802d03e23fda022c01d025a01340388267001a03342e8814d005e163401b83a9003202e40c34043801a0074026812d019a00bc01b86f9004e02d40228c830c62097c008c0cd005e010c00881a32ab5011614192f1008500de35180f8804f07bc00ec053003a01340138045001a02140278015006e03a40b5861b1bd9013e069804d00a6009c006803780ae013c006804d00a6009c8f584f3027e03bc026800d006e01b202bc04d016a066421a8037017d013e027802e80a70abc042800d008a013400280cd018e10d421b805500a610a462281411bd10156141802280a7031c066819b294a0d6c04b404f838e47acaac8150809b01140f6812d0129011605a80450069004600b80e90b82004200bc017020900d601a800d009a373c02780c70b1e3d8c2ea8053013a0922029c091018d013601a804d009f5904aad404d806a0034026804f00c6031c2c78f630baa0244138404f801a007403180c6809b0a04031806c806b018c01a4043805a050c0f88dbb092a359a01ecdbb0926371a01ac1ed006a0034096803d008601340748749027646940968249006e0272026c035025a009c006803d0086013c094804d003a3c2c12486a30d3a05d409991a5013a0a041298056809f05ac0558f8d03e2079c81e8d971fa9010e05a813902d100f605a8139025a16342ea85b9012201aa01ac00d006a018c0668437018d00d60068063004b0094066812d004607741404025819a04b4063843503d6008c14194a506b605ac066812d00460a0c0128035018e10a405a80e9027e08cc024807c806b03b43fa8c7d03ce334a00cc0b500421cd4744400d833e00d4027803d008643447b28fbb0132043c141822d04560e7401b91552676006400683da808700d47b2804f007a026408780530086015401b810f040e055a02ac1bd0bde06ea021c10f00860aa4ac682830269014e02190d122aa23e47d19243103a00341738555050656340e040038006025201ac04f007a434401a923f26c64cec07481c500be125c15081a91bc500d6027803d006a039c01a804f007a04d201ac0350129013e01e90d12c5a4afc2db85d50b1e013c056858b027e02d4058811a809f00f4a2281fa807b425c029804f00aa019c05a84490f6a01cc01e8fa280cf016c2188fa3027e02d40fe84f680ab421c21487b5001a3e8c11991bb0142447a029c05319b6434402a8067010e4d8c99d80e900be06a428e81e90ad6367a043d0d1086e10d42148283098e02a4a528cd70aaa0cd411980492375019e02a842900a6010c0cd823311f24344140837701510156029805500ce166c97781de80cf336c86884ea80ab336c868944709d5014e66d90d11f761a2466d90d11f4d013e2c982b2805f100411b4013849e4722007c0e11c75001e2e4814b00c6004c027800f00aa02640038067005a) (ReplayFast.packedGroup 5 0x78410581cd030245f40db87e902d9005e09880170006078400f81810306315c03780d9065e026c0bf8023041606540c4803304f5008e0988183065e06040378c5701b2026c0bf80a3067658340e6814b00760c6408f8281029e05e4242800722be008a00fc131002e000c0f0801f02c6082a011c69f03b1007e09886e1002e000c0f08036802f008c3708017003e00de002802f8312065413d8033008604f4547401f8262052c05a81e1022600dc99d40178046001409880730dc200fc1058075005e032c08a913d00c6157c2e888410d5a4acc2418017003e041c27b8781025e06b406e81cb031e12ea01fc131016a0784089933b026e00de01b81588073486c4ea4023826200b40e681810306315c009806f0676082c0f0802f1c5e1ccc011810e802704c48be81b7007100360028131001a004c02a804b2b122fec0f08003007e052c02e403f8262012c02a958917f607840278015007e0164069813103c201a492e828b00cd01661288c0080ab012c547401382620034009804b00aa00540ba8a8306ca126455081e10006017202ac1310096015455081e10106017c5418305064a197c06781ad14d50156a008061102e06b438680cf0fed012e0928d2f1e1d004e006804b0262004c0f080590502013c0d680cf04b2099402a81f90a1a52cc45d8b4f17720d6ca5384c315fa020419240598262004c0f08f0f024a01dc0d6877f019e035402a850d29660f1c45d8b4f014e01645dc404b8262003400981e1069600540ba806300ca3c3c6bc812500ee06b404480cf00aa1b1428694b326de0e0c5a780510eea1dc40258efe80ef18c403084bd1e110196140813102ea07841a581ad019e099402a81f90d8a55ca009c0030026005402ec063026201d4017804f00e2049c11880b500af03bc08940138262000c027814b0106004c23080b5007e05dc02b8d7b05360944182844f01d24ffc033828b17c5015e09880830296015c62b81ad019e0c9407283050e161c840c5805d00bf4ffc069405d826201945f140578262020c0a5834b10b606140c0836306e601941c187750ef21c84386818b01ca03445c640138262020c0a780131b0100fe09880b50236078434b803f0c1e56fa01fc131016a044c0f08127062e10a401f84f71c5e023c2508180801b04c402b82d100ba07840eb800d127e082c02f8077128a2b8a03bc0cf01a206b45ba405f8a1a0d6430d90c90bd617c4384870b0e22430c39090c50fe64444a4593171d5218f42d1879c80bb04c4168804f0006017c03b8085010601c405a811300ba01e403a802f00fe08c203cc083010a270a02ec9c300ea017407b40718262))) (q (ReplayFast.packedGroup 4 0x54361801100da079430d800a800b001c002400b82ba118400880e2800b04c400980eb0312065400281590342020414081ad0efe09940298a8f02b6186c6e940078262001c0028095011a53340f081cd00a6082c0ca818904f6010c54740078262078a000c063000601d4074814b001a005c000805b00e2007405a828102ee02240f2810b0092031c0718371006a0a4c0e140018262000c03a80e9005a04cc0ba81030296003400b81e1000200ac02482750082011c06385c90292469400781e5000e002c34e801f0252009c23e82cb0031007e070801f0926391c0288e4c803f39640288e48801707440708c78800f003400b80c7029200b40a581b30d26073c0038e091c1a09cc6f24007801a038401140018262078403a80e9005a05d408180170112095414093bb000e003c00093d3013e49ec19d8631001619b4347801f0366403480088451b92406449480310885007e09880208017002c01e849301be39f2007c06b001e1a5c005803d09260882001c131001a005c17d800303c2007c0818167004a07340c08c570486477c14080e9005201aa012c00d02c6007a011ce5b00a2392a00fc0050262007c00181e1041606240ca802f04f61a641728043006610ac0bc804d008a2a3c1bb877f0522009402986232a5229ba00fc1310006) (q (ReplayFast.packedGroup 2 0x3e30d836f00360a52004c131000a005400b80070c36082c36181e1035a033c0048039001e00449a580e2802304c410580b503c2016c02b400f8262081c1bb81ad18ae078402d80b50226046c0638435085204ac87d81a5075e0ec435c81930c8e1aaa004c009055e0562005c1310416078402d80b50226) (ReplayFast.packedGroup 1 0x131001a005c0018001000e0014105801503c21b0c00580090c62003c4d4818f13cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37659 : (runProg 6 (evenMask 217) (s37659,get4 s37659 0) p37659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h39 h44 h56 h62 h64 h72 h74 h79 h80 h84 h96 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37659 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3852,(R (R Z7642 u24 24) u64 64),(R u1 Z3 1)⟩,⟨Z1042,(R Z4991 u96 96),Z1042,Z1042⟩,⟨(R Z1866 u108 108),(R Z5737 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2770,(R Z6873 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z158 8),Z4154,Z7785,(R u8 Z158 8)⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),Z5133,(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u74 Z2171 74),Z6280,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u124 Z3030 124),(R Z7114 u24 24),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u74 Z495 74),Z4436,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1416,(R Z5398 u84 84),Z1416,Z1416⟩,⟨(R u45 Z2333 45),Z6524,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3355,(R (R Z7425 u24 24) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4604,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R Z1629 u64 64),Z5546,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z6785 u40 40) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,Z7512,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R (R Z7664 u24 24) u40 40),(R u65 Z29 65)⟩,⟨(R Z1119 u24 24),Z5022,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1946 u40 40),Z5810,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2802,(R (R Z6938 u40 40) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z232 65),(R Z4254 u84 84),(R Z7848 u64 64),(R u65 Z232 65)⟩,⟨(R Z1328 u10 10),Z5164,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2231,(R Z6325 u80 80),Z2231,Z2231⟩,⟨(R u124 Z3093 124),(R (R Z7306 u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u74 Z511 74),Z4475,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u29 Z1471 29),Z5437,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2385 45),Z6596,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,(R (R Z7445 u40 40) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4707,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R Z5599 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R Z6805 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3682,(R Z7543 u40 40),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4075,Z7699,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1145,(R Z5082 u84 84),Z1145,Z1145⟩,⟨Z1970,Z5996,Z1970,Z1970⟩,⟨(R u49 Z2895 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z293,(R Z4292 u84 84),Z293,Z293⟩,⟨Z1360,(R Z5330 u84 84),Z1360,Z1360⟩,⟨(R u44 Z2253 44),Z6388,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7349,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4518 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1497 93),Z5466,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6680,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3527,(R (R Z7466 u40 40) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z933 u84 84),(R Z4940 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1771 39),Z5646,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2615 113),(R Z6824 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3739,(R Z7575 u24 24),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4119,(R Z7740 u64 64),(R u1 Z104 1)⟩,⟨Z1182,Z5105,Z1182,Z1182⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6116,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2976 124),(R Z7068 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u8 Z364 8),Z4366,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1394,(R (R Z5363 u84 84) u96 96),Z1394,Z1394⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6460 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3263,(R Z7406 u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u74 Z593 74),Z4561,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R Z1552 u96 96) u126 126),Z5515,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u113 Z2512 113),(R Z6764 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3581,Z7492,Z3581,Z3581⟩⟩,⟨⟨(R Z986 u84 84),Z4965,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1828,Z5688,Z1828,Z1828⟩,⟨(R u113 Z2714 113),Z6844,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3799,Z7602,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R Z7647 u24 24),(R u1 Z11 1)⟩,⟨(R u93 Z1076 93),Z4997,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),Z5754,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2783 u120 120),(R Z6880 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z176,Z4163,(R Z7803 u40 40),Z176⟩,⟨(R u29 Z1267 29),(R Z5141 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u74 Z2182 74),(R Z6293 u80 80),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u124 Z3034 124),(R Z7127 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u74 Z499 74),Z4448,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1424,(R Z5411 u84 84),Z1424,Z1424⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6540 u40 40),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3392,(R (R Z7430 u24 24) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R u8 Z788 8),Z4651,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5558,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6791 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,Z7519,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R Z7675 u24 24),(R u65 Z34 65)⟩,⟨Z1132,Z5037,Z1132,Z1132⟩,⟨Z1951,Z5856,Z1951,Z1951⟩,⟨Z2831,(R (R Z6945 u64 64) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u8 Z258 8),(R Z4266 u84 84),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1335,Z5178,Z1335,Z1335⟩,⟨(R Z2236 u108 108),(R Z6340 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7312 u40 40),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z536,Z4488,Z536,Z536⟩,⟨(R u29 Z1477 29),Z5445,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R Z6616 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,(R Z7451 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z883,Z4907,Z883,Z883⟩,⟨Z1751,(R Z5607 u96 96),Z1751,Z1751⟩,⟨(R u49 Z2587 49),Z6809,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3710,Z7555,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4083,(R (R Z7711 u40 40) u64 64),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1165,Z5089,Z1165,Z1165⟩,⟨Z1974,Z6016,Z1974,Z1974⟩,⟨(R u113 Z2933 113),Z6999,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4311 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1369,(R (R Z5341 u84 84) u96 96),Z1369,Z1369⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6404 u24 24),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7361 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z562,(R Z4527 u96 96),Z562,Z562⟩,⟨(R u29 Z1502 29),Z5474,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z6692,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3534,(R (R Z7478 u64 64) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z945,(R Z4946 u84 84),Z945,Z945⟩,⟨Z1801,(R Z5657 u96 96),Z1801,Z1801⟩,⟨Z2628,(R (R Z6828 u24 24) u64 64),Z2628,Z2628⟩,⟨Z3759,Z7579,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,Z7754,(R u65 Z118 65)⟩,⟨Z1190,Z5110,Z1190,Z1190⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨Z2992,(R Z7073 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z429 u10 10),Z4395,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1402,(R (R Z5368 u84 84) u96 96),Z1402,Z1402⟩,⟨(R u109 Z2316 109),(R Z6477 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3319,(R (R Z7411 u24 24) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4567,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1557 29),Z5523,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6769,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3591,Z7498,Z3591,Z3591⟩⟩,⟨⟨Z993,Z4969,Z993,Z993⟩,⟨(R u44 Z1838 44),Z5701,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2734,Z6850,Z2734,Z2734⟩,⟨Z3823,Z7621,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R Z7654 u24 24),(R u65 Z21 65)⟩,⟨Z1091,(R Z5005 u96 96),Z1091,Z1091⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5769,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2787,Z6896,Z2787,Z2787⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4168,(R (R Z7814 u40 40) u64 64),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1292 93),Z5148,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2194 44),(R (R Z6304 u24 24) u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3079 124),Z7165,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u74 Z503 74),Z4452,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1437 u60 60),Z5424,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3399,(R Z7435 u80 80),Z3399,Z3399⟩⟩,⟨⟨(R u8 Z792 8),Z4671,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5576,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6795,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,Z7526,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4058 u84 84),(R Z7680 u24 24),(R u1 Z39 1)⟩,⟨Z1136,Z5050,Z1136,Z1136⟩,⟨Z1957,Z5968,Z1957,Z1957⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6959 u24 24),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4275 u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u74 Z1343 74),(R Z5314 u84 84),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2240 u108 108),(R (R Z6348 u64 64) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7323,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z541,Z4510,Z541,Z541⟩,⟨(R u93 Z1485 93),Z5453,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z6628 u40 40) u64 64),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3495,(R Z7456 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z907,Z4911,Z907,Z907⟩,⟨Z1757,Z5616,Z1757,Z1757⟩,⟨(R u49 Z2591 49),Z6815,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3725,(R Z7565 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4088,(R Z7729 u64 64),(R u1 Z90 1)⟩,⟨(R Z1171 u24 24),Z5093,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1996 39),(R Z6044 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2946,(R (R Z7015 u40 40) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z4326 u96 96),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1381,(R Z5346 u84 84),Z1381,Z1381⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6420 u40 40),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3243,(R Z7391 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z573,(R Z4532 u96 96),Z573,Z573⟩,⟨(R u29 Z1506 29),Z5488,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),(R Z6708 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3542,(R Z7483 u80 80),Z3542,Z3542⟩⟩,⟨⟨Z959,Z4953,Z959,Z959⟩,⟨Z1815,Z5665,Z1815,Z1815⟩,⟨(R u124 Z2662 124),Z6834,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3764,Z7585,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R Z7762 u64 64),(R u65 Z128 65)⟩,⟨Z1197,Z5120,Z1197,Z1197⟩,⟨(R u109 Z2115 109),Z6244,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3020 u60 60),(R Z7078 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z5376 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R (R Z6489 u24 24) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3331,(R (R Z7415 u40 40) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z694 u10 10),Z4587,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u93 Z1590 93),Z5531,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z6775,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,(R Z7503 u24 24),Z3613,Z3613⟩⟩,⟨⟨Z1003,Z4978,Z1003,Z1003⟩,⟨Z1850,(R Z5712 u96 96),Z1850,Z1850⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6854,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩,⟨Z3830,(R Z7631 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R (R Z7659 u24 24) u64 64),(R u65 Z25 65)⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨(R Z1920 u103 103),Z5797,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z6933 u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z194,Z4172,Z7844,Z194⟩,⟨Z1309,Z5156,Z1309,Z1309⟩,⟨Z2209,(R Z6313 u80 80),Z2209,Z2209⟩,⟨(R u124 Z3085 124),(R Z7298 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4470 u96 96),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u124 Z1455 124),(R Z5432 u96 96),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2364 109),Z6580,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3430,(R Z7440 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z796,Z4690,Z796,Z796⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6800,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3675,(R Z7538 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,(R (R Z7686 u24 24) u64 64),(R u65 Z62 65)⟩,⟨Z1141,(R (R Z5077 u84 84) u96 96),Z1141,Z1141⟩,⟨Z1964,Z5980,Z1964,Z1964⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z6974 u24 24) u40 40),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z283,(R Z4286 u84 84),Z283,Z283⟩,⟨Z1348,(R Z5320 u84 84),Z1348,Z1348⟩,⟨(R u44 Z2246 44),Z6364,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7335 u24 24) u40 40),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z546,(R Z4514 u96 96),Z546,Z546⟩,⟨(R u93 Z1490 93),(R Z5458 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2469,Z6668,Z2469,Z2469⟩,⟨Z3503,(R (R Z7462 u40 40) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z928,Z4920,Z928,Z928⟩,⟨Z1762,Z5624,Z1762,Z1762⟩,⟨(R u113 Z2605 113),(R Z6819 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3732,(R (R Z7570 u24 24) u40 40),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4103,Z7736,(R u1 Z100 1)⟩,⟨Z1177,Z5101,Z1177,Z1177⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z6072 u40 40),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u62 Z2964 62),Z7034,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4349,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1389,(R Z5354 u84 84),Z1389,Z1389⟩,⟨(R u45 Z2303 45),Z6444,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3258,(R Z7401 u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u44 Z583 44),(R Z4550 u96 96),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5498,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2508 113),Z6727,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3570,(R (R Z7488 u64 64) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z980,Z4957,Z980,Z980⟩,⟨Z1821,Z5673,Z1821,Z1821⟩,⟨(R u49 Z2688 49),Z6839,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3774,(R Z7596 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4147 u96 96),(R Z7771 u40 40),(R u8 Z146 8)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z5127 u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨(R Z3024 u60 60),(R Z7094 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4428 u96 96),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1412,(R Z5384 u84 84),Z1412,Z1412⟩,⟨Z2329,(R Z6504 u40 40),Z2329,Z2329⟩,⟨Z3339,(R Z7421 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4599,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1594 93),(R Z5536 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),(R (R Z6781 u24 24) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3617,(R Z7508 u24 24),Z3617,Z3617⟩⟩,⟨⟨(R Z1010 u24 24),Z4984,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1857,(R Z5720 u96 96),Z1857,Z1857⟩,⟨(R u56 Z2750 56),(R (R Z6862 u40 40) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3843,(R Z7637 u24 24),Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3855,(R Z7643 u24 24),(R u1 Z5 1)⟩,⟨(R u29 Z1044 29),Z4992,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,(R Z5738 u96 96),Z1867,Z1867⟩,⟨Z2779,Z6875,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z159 8),Z4155,Z7789,(R u8 Z159 8)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),Z5137,(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u74 Z2172 74),Z6284,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u124 Z3031 124),(R Z7116 u24 24),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u74 Z496 74),Z4443,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1418,(R Z5402 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2334 45),Z6528,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,(R (R (R Z7426 u24 24) u40 40) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4618,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5550,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6787 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,Z7513,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R (R Z7665 u24 24) u40 40),(R u65 Z30 65)⟩,⟨(R Z1121 u24 24),Z5023,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1947 u40 40),Z5838,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u39 Z2804 39),(R Z6941 u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4258 u84 84),(R Z7850 u64 64),(R u65 Z233 65)⟩,⟨Z1329,Z5172,Z1329,Z1329⟩,⟨Z2232,(R Z6328 u80 80),Z2232,Z2232⟩,⟨(R u124 Z3096 124),Z7307,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z512,Z4479,Z512,Z512⟩,⟨(R u29 Z1473 29),Z5438,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6600 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3454,(R Z7447 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4708,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R Z5601 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2577 49),(R Z6806 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3684,(R Z7544 u40 40),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4078 u96 96),Z7702,(R u65 Z67 65)⟩,⟨Z1146,(R Z5083 u84 84),Z1146,Z1146⟩,⟨Z1971,(R Z6000 u40 40),Z1971,Z1971⟩,⟨(R u49 Z2907 49),Z6983,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4294 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1362,(R Z5331 u84 84),Z1362,Z1362⟩,⟨(R u44 Z2255 44),Z6392,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3211,(R Z7352 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z555 79),(R Z4519 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5467,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R Z2485 u80 80),Z6684,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3528,(R (R (R Z7467 u40 40) u64 64) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z934,(R (R Z4941 u84 84) u96 96),Z934,Z934⟩,⟨Z1789,(R Z5653 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z6825 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3741,(R Z7576 u24 24),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R Z7742 u40 40),(R u65 Z115 65)⟩,⟨Z1183,Z5106,Z1183,Z1183⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6128,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2986 124),(R Z7069 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u24 24) u40 40),Z4368,(R (R (R u8 Z377 8) u24 24) u40 40),(R (R (R u8 Z377 8) u24 24) u40 40)⟩,⟨Z1395,(R (R Z5364 u84 84) u96 96),Z1395,Z1395⟩,⟨(R u109 Z2313 109),(R (R Z6464 u24 24) u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3296 124),(R Z7407 u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u74 Z594 74),Z4563,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1553,Z5516,Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6765,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3582,(R Z7493 u40 40),Z3582,Z3582⟩⟩,⟨⟨Z988,Z4966,Z988,Z988⟩,⟨(R u44 Z1832 44),Z5692,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),Z6846,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3800,(R Z7604 u64 64),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7648 u24 24),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),Z5001,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z5756,Z1871,Z1871⟩,⟨(R (R Z2784 u120 120) u126 126),Z6881,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z182,Z4164,(R Z7809 u40 40),Z182⟩,⟨(R u93 Z1281 93),(R Z5142 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),(R Z6296 u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3035 124),Z7128,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u74 Z500 74),Z4449,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1425,Z5418,Z1425,Z1425⟩,⟨(R u45 Z2338 45),Z6548,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3393,(R (R Z7431 u24 24) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z789,Z4652,Z789,Z789⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5567,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3642,(R Z7521 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z4050,(R (R Z7677 u24 24) u64 64),Z35⟩,⟨Z1133,Z5041,Z1133,Z1133⟩,⟨Z1953,Z5890,Z1953,Z1953⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6947 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z259 8),(R (R Z4270 u84 84) u96 96),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u74 Z1336 74),Z5182,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2237 u108 108),(R Z6341 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7314,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z537 u15 15),Z4494,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u29 Z1480 29),Z5447,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2411 109),(R Z6620 u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3488,(R (R Z7452 u64 64) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z894,Z4908,Z894,Z894⟩,⟨Z1754,Z5610,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R Z6810 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3715,Z7559,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,Z7718,(R u65 Z71 65)⟩,⟨Z1167,Z5090,Z1167,Z1167⟩,⟨Z1975,Z6020,Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R Z7000 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z298,(R Z4312 u84 84),Z298,Z298⟩,⟨Z1370,(R Z5342 u84 84),Z1370,Z1370⟩,⟨(R (R u44 Z2265 44) u60 60),Z6408,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7364,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z565,(R Z4528 u96 96),Z565,Z565⟩,⟨(R u29 Z1503 29),Z5475,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2492 49),Z6696,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3536,(R Z7479 u80 80),Z3536,Z3536⟩⟩,⟨⟨Z954,(R Z4947 u84 84),Z954,Z954⟩,⟨(R Z1812 u103 103),(R Z5658 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2635 56),Z6829,(R u56 Z2635 56),(R u56 Z2635 56)⟩,⟨Z3761,(R Z7580 u40 40),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4136,(R Z7758 u64 64),(R u65 Z125 65)⟩,⟨Z1193,Z5114,Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R Z6168 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2997 u126 126),(R (R Z7074 u40 40) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4403,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1403,(R (R Z5372 u84 84) u96 96),Z1403,Z1403⟩,⟨(R u109 Z2318 109),(R Z6480 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R Z7412 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4568,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z5525,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6770,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3594,(R Z7500 u64 64),Z3594,Z3594⟩⟩,⟨⟨Z997,Z4970,Z997,Z997⟩,⟨Z1845,(R Z5708 u96 96),Z1845,Z1845⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6851,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩,⟨Z3826,Z7625,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R Z7655 u24 24),(R u65 Z22 65)⟩,⟨Z1095,(R Z5006 u96 96),Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5773,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6897,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z191 u84 84),Z4169,(R (R Z7816 u40 40) u64 64),(R Z191 u84 84)⟩,⟨(R u93 Z1293 93),Z5150,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2197 44),(R Z6308 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3080 124),(R Z7169 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u74 Z504 74),Z4466,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1442,Z5425,Z1442,Z1442⟩,⟨(R u109 Z2359 109),Z6564,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3410,(R (R Z7436 u40 40) u80 80),Z3410,Z3410⟩⟩,⟨⟨Z793,Z4672,Z793,Z793⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5580,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6796,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3651,(R Z7530 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4060 u84 84),(R (R Z7681 u24 24) u64 64),(R u1 Z41 1)⟩,⟨Z1137,(R Z5073 u84 84),Z1137,Z1137⟩,⟨Z1961,(R Z5969 u80 80),Z1961,Z1961⟩,⟨(R (R Z2838 u103 103) u120 120),Z6962,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z272,(R Z4276 u84 84),Z272,Z272⟩,⟨Z1344,(R (R Z5316 u84 84) u96 96),Z1344,Z1344⟩,⟨Z2241,Z6352,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7326,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u79 Z543 79),Z4511,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1486 93),(R Z5454 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6656,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3496,(R Z7457 u80 80),Z3496,Z3496⟩⟩,⟨⟨Z908,Z4912,Z908,Z908⟩,⟨Z1759,Z5618,Z1759,Z1759⟩,⟨(R u113 Z2602 113),Z6816,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3726,(R Z7567 u24 24),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4095,(R Z7731 u64 64),(R u1 Z91 1)⟩,⟨(R Z1172 u24 24),Z5095,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6056 u24 24),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u62 Z2952 62),Z7029,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u39 Z316 39),Z4334,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1382,(R Z5347 u84 84),Z1382,Z1382⟩,⟨(R u45 Z2297 45),Z6428,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3244,(R Z7398 u80 80),Z3244,Z3244⟩⟩,⟨⟨(R u44 Z574 44),(R Z4534 u96 96),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5489,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2505 49),(R Z6712 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3543,(R Z7484 u80 80),Z3543,Z3543⟩⟩,⟨⟨Z960,Z4954,Z960,Z960⟩,⟨(R Z1817 u103 103),Z5666,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2668 124),Z6835,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3765,(R Z7587 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R Z7765 u64 64),(R u65 Z129 65)⟩,⟨Z1198,Z5121,Z1198,Z1198⟩,⟨(R u109 Z2121 109),(R Z6248 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3021 u60 60),(R Z7080 u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4424,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R Z5377 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R (R Z6492 u24 24) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,(R Z7417 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z695,Z4588,Z695,Z695⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5532 u96 96),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2522,(R Z6778 u64 64),Z2522,Z2522⟩,⟨Z3614,(R (R Z7504 u24 24) u40 40),Z3614,Z3614⟩⟩,⟨⟨Z1004,Z4979,Z1004,Z1004⟩,⟨Z1851,(R Z5716 u96 96),Z1851,Z1851⟩,⟨(R u56 Z2747 56),(R Z6855 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z3832,(R Z7633 u24 24),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R (R Z7661 u24 24) u40 40),(R u65 Z26 65)⟩,⟨(R Z1116 u24 24),Z5015,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1924,Z5801,Z1924,Z1924⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6934 u24 24) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4186,(R Z7845 u64 64),(R u65 Z221 65)⟩,⟨Z1316,Z5158,Z1316,Z1316⟩,⟨Z2215,(R Z6316 u80 80),Z2215,Z2215⟩,⟨(R u124 Z3087 124),(R (R Z7299 u40 40) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4471 u96 96),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R (R Z1460 u84 84) u96 96),Z5433,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨Z2382,Z6584,Z2382,Z2382⟩,⟨Z3433,(R Z7442 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u8 Z797 8),Z4691,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1723,Z5593,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3677,(R Z7540 u40 40),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4070,(R (R Z7687 u24 24) u64 64),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1142,(R Z5078 u84 84),Z1142,Z1142⟩,⟨Z1966,(R Z5984 u24 24),Z1966,Z1966⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z6976 u24 24),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z290,(R Z4288 u84 84),Z290,Z290⟩,⟨(R u74 Z1349 74),(R Z5322 u84 84),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u44 Z2247 44),Z6368,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7339 u24 24),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z547,(R Z4515 u96 96),Z547,Z547⟩,⟨(R u93 Z1492 93),(R Z5459 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2475,(R Z6672 u64 64),Z2475,Z2475⟩,⟨Z3505,(R (R Z7463 u40 40) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z930 u84 84),(R Z4937 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1763,Z5633,Z1763,Z1763⟩,⟨(R u113 Z2612 113),(R Z6820 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3733,(R Z7572 u24 24),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4104,Z7737,(R u1 Z101 1)⟩,⟨Z1179,Z5102,Z1179,Z1179⟩,⟨(R (R u39 Z2002 39) u40 40),Z6080,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u62 Z2965 62),(R Z7035 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u8 Z354 8),Z4350,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1390,(R Z5357 u84 84),Z1390,Z1390⟩,⟨(R u45 Z2305 45),(R Z6448 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3259,(R Z7402 u80 80),Z3259,Z3259⟩⟩,⟨⟨(R u44 Z584 44),(R Z4551 u96 96),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1531 93),Z5502,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6743,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,(R Z7489 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R Z983 u84 84),Z4959,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1822,Z5674,Z1822,Z1822⟩,⟨(R Z2705 u61 61),(R Z6840 u40 40),(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3793,(R Z7597 u40 40),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),(R Z4148 u96 96),Z7782,(R u8 Z147 8)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z5128,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z2144,(R Z6264 u40 40),Z2144,Z2144⟩,⟨(R u124 Z3026 124),Z7098,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u74 Z489 74),Z4430,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1413,(R Z5385 u84 84),Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z6512,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3341,(R (R Z7422 u64 64) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z767 79),Z4600,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5537 u96 96),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2526 49),(R Z6782 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3618,(R Z7509 u24 24),Z3618,Z3618⟩⟩,⟨⟨(R Z1011 u24 24),Z4985,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1860,(R Z5724 u96 96),Z1860,Z1860⟩,⟨(R u62 Z2751 62),Z6869,(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3847,(R Z7638 u24 24),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3856,(R (R Z7644 u24 24) u40 40),(R u1 Z7 1)⟩,⟨(R u29 Z1057 29),Z4993,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1868 u108 108),(R Z5742 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6876,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u8 Z160 8),Z4156,(R Z7790 u64 64),(R u8 Z160 8)⟩,⟨Z1254,(R Z5138 u96 96),Z1254,Z1254⟩,⟨(R u74 Z2180 74),Z6288,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u124 Z3032 124),(R (R Z7117 u24 24) u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u74 Z497 74),Z4446,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1419,(R Z5403 u84 84),Z1419,Z1419⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6532 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3359,(R (R Z7428 u24 24) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4619,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5553,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6788 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3637,(R Z7514 u40 40),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R (R (R Z7666 u24 24) u40 40) u64 64),(R u65 Z31 65)⟩,⟨Z1122,Z5024,Z1122,Z1122⟩,⟨(R Z1948 u40 40),Z5842,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u39 Z2807 39),(R Z6943 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4262 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1330 u10 10),Z5173,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2233,(R Z6332 u80 80),Z2233,Z2233⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7308 u24 24),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z522,Z4480,Z522,Z522⟩,⟨(R u29 Z1474 29),Z5442,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),(R Z6608 u40 40),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3455,(R Z7448 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4905 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R Z5602 u96 96),Z1749,Z1749⟩,⟨(R u49 Z2578 49),Z6807,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3686,(R (R Z7545 u40 40) u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4079 u96 96),(R Z7704 u64 64),(R u65 Z68 65)⟩,⟨Z1147,(R Z5087 u84 84),Z1147,Z1147⟩,⟨Z1972,Z6008,Z1972,Z1972⟩,⟨(R Z2916 u61 61),(R Z6991 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4296 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1365,(R Z5335 u84 84),Z1365,Z1365⟩,⟨(R u44 Z2257 44),Z6396,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7353,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4520 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,Z5468,Z1500,Z1500⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6685 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3530,(R Z7475 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z936,(R Z4942 u84 84),Z936,Z936⟩,⟨Z1799,(R Z5654 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R Z6826 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,(R (R Z7577 u24 24) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4126 u84 84),(R Z7743 u40 40),(R u65 Z116 65)⟩,⟨Z1184,Z5108,Z1184,Z1184⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6136,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2987 124),(R (R Z7070 u24 24) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u24 24) u40 40),(R Z4378 u96 96),(R (R (R u8 Z378 8) u24 24) u40 40),(R (R (R u8 Z378 8) u24 24) u40 40)⟩,⟨Z1396,(R (R Z5366 u84 84) u96 96),Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z6472 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z7409 u80 80),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z599,Z4564,Z599,Z599⟩,⟨(R u29 Z1554 29),Z5520,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6766,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3585,Z7495,Z3585,Z3585⟩⟩,⟨⟨Z991,Z4967,Z991,Z991⟩,⟨(R u44 Z1833 44),Z5693,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2720 113),(R Z6847 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3803,(R Z7606 u40 40),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R (R Z7651 u24 24) u64 64),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R Z5002 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5760,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2785 u126 126),(R Z6882 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4166,(R Z7810 u40 40),(R (R Z188 u72 72) u84 84)⟩,⟨(R u93 Z1286 93),(R Z5143 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,(R Z6300 u80 80),Z2189,Z2189⟩,⟨Z3044,(R Z7136 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u74 Z501 74),Z4450,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1427,Z5419,Z1427,Z1427⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6552,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3395,(R (R Z7432 u24 24) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z790,Z4655,Z790,Z790⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5571,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6793,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3644,Z7522,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4051,(R Z7678 u24 24),(R u1 Z36 1)⟩,⟨Z1134,Z5042,Z1134,Z1134⟩,⟨Z1954,Z5956,Z1954,Z1954⟩,⟨(R Z2835 u120 120),(R Z6951 u40 40),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4272 u84 84) u96 96),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u74 Z1341 74),Z5186,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2238 u108 108),(R Z6344 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7319 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z538 u15 15),Z4495,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5448,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6624 u40 40),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3489,(R (R Z7453 u40 40) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z905,Z4909,Z905,Z905⟩,⟨Z1755,Z5611,Z1755,Z1755⟩,⟨(R u49 Z2589 49),Z6812,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3719,(R Z7560 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4086,Z7725,Z88⟩,⟨(R Z1169 u24 24),(R Z5091 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1976,Z6024,Z1976,Z1976⟩,⟨(R u113 Z2939 113),Z7006,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z299 u72 72),Z4318,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1375,(R Z5343 u84 84),Z1375,Z1375⟩,⟨(R (R u44 Z2266 44) u60 60),Z6412,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z3237 u61 61),Z7383,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z570,(R Z4530 u96 96),Z570,Z570⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5476,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2493 49),(R Z6700 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3538,(R Z7481 u80 80),Z3538,Z3538⟩⟩,⟨⟨Z957,(R Z4951 u84 84),Z957,Z957⟩,⟨(R Z1813 u103 103),(R Z5662 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2647 56),(R Z6831 u40 40),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3762,Z7582,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4138,Z7760,(R u65 Z126 65)⟩,⟨Z1195,Z5115,Z1195,Z1195⟩,⟨(R u45 Z2090 45),(R Z6236 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2999,(R Z7076 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4418,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1406,(R Z5373 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R Z6484 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3324,(R Z7413 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4571,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1566 29),Z5526,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z6773,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3595,(R Z7501 u24 24),Z3595,Z3595⟩⟩,⟨⟨Z998,Z4973,Z998,Z998⟩,⟨Z1847,(R Z5710 u96 96),Z1847,Z1847⟩,⟨(R u56 Z2738 56),Z6852,(R u56 Z2738 56),(R u56 Z2738 56)⟩,⟨Z3827,(R Z7626 u64 64),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R Z7656 u24 24),(R u65 Z23 65)⟩,⟨Z1101,(R Z5007 u96 96),Z1101,Z1101⟩,⟨(R u109 Z1906 109),Z5778,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2791 56),(R Z6920 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4170,Z7834,(R (R Z192 u72 72) u84 84)⟩,⟨Z1304,Z5151,Z1304,Z1304⟩,⟨(R u44 Z2198 44),(R Z6309 u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3082 124),(R Z7294 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u74 Z505 74),Z4467,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u124 Z1443 124),Z5426,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2360 109),(R Z6568 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3422,(R Z7438 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u8 Z794 8),Z4673,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5587 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6797,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3671,(R Z7531 u40 40),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4062,(R Z7683 u24 24),(R u1 Z42 1)⟩,⟨Z1138,(R Z5075 u84 84),Z1138,Z1138⟩,⟨Z1962,(R Z5972 u80 80),Z1962,Z1962⟩,⟨(R Z2839 u103 103),(R Z6971 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z281,(R Z4278 u84 84),Z281,Z281⟩,⟨(R u74 Z1345 74),(R Z5317 u84 84),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2243 44),(R Z6356 u24 24),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7332 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u79 Z544 79),Z4512,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 Z1488 93),(R Z5455 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,Z6660,Z2435,Z2435⟩,⟨Z3498,(R Z7459 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z926,Z4915,Z926,Z926⟩,⟨Z1760,Z5619,Z1760,Z1760⟩,⟨(R u113 Z2603 113),(R Z6817 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3729,(R Z7568 u24 24),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4098,(R Z7733 u40 40),(R u1 Z92 1)⟩,⟨(R Z1173 u24 24),Z5096,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u39 Z1999 39) u40 40),Z6060,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u62 Z2953 62),(R Z7030 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u79 Z340 79),Z4343,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1383,(R (R Z5352 u84 84) u96 96),Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z6432,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3245,(R (R Z7399 u24 24) u80 80),Z3245,Z3245⟩⟩,⟨⟨(R u44 Z575 44),(R Z4535 u96 96),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1508 29),Z5493,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),(R Z6719 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,(R (R Z7485 u64 64) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z962,(R Z4955 u96 96),Z962,Z962⟩,⟨Z1818,Z5667,Z1818,Z1818⟩,⟨(R (R Z2677 u84 84) u120 120),Z6836,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3767,Z7588,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R Z7767 u64 64),(R u65 Z130 65)⟩,⟨Z1199,Z5122,Z1199,Z1199⟩,⟨(R u109 Z2122 109),Z6252,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3022 u60 60),(R Z7083 u24 24),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4426 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R Z5381 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z6496,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,(R Z7418 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z696 u10 10),Z4595,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u93 Z1592 93),(R Z5533 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),(R Z6779 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3615,(R Z7506 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z1005,(R Z4980 u96 96),Z1005,Z1005⟩,⟨Z1854,(R Z5718 u96 96),Z1854,Z1854⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6857 u40 40),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩,⟨Z3841,(R Z7634 u24 24),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R (R Z7662 u24 24) u40 40),(R u65 Z27 65)⟩,⟨(R Z1117 u24 24),Z5016,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,Z5802,Z1943,Z1943⟩,⟨(R u56 Z2796 56),(R Z6935 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4187,Z7846,(R u65 Z226 65)⟩,⟨Z1318,Z5159,Z1318,Z1318⟩,⟨Z2229,(R (R Z6317 u40 40) u80 80),Z2229,Z2229⟩,⟨(R u124 Z3089 124),(R Z7303 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4472 u96 96),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u29 Z1468 29),Z5434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z6588,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,(R (R Z7443 u64 64) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5597,Z1733,Z1733⟩,⟨Z2574,Z6803,Z2574,Z2574⟩,⟨Z3679,(R Z7541 u40 40),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,Z7688,(R u65 Z64 65)⟩,⟨Z1143,(R Z5079 u84 84),Z1143,Z1143⟩,⟨Z1967,Z5988,Z1967,Z1967⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z6977 u24 24),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z291,(R Z4290 u84 84),Z291,Z291⟩,⟨(R u74 Z1353 74),(R Z5326 u84 84),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2249 44),(R Z6372 u40 40),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7341 u24 24),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z548,(R Z4516 u96 96),Z548,Z548⟩,⟨(R u93 Z1493 93),(R Z5463 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u108 108),Z6673,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3506,(R (R Z7464 u40 40) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R Z931 u84 84),(R Z4938 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,Z5638,Z1765,Z1765⟩,⟨(R u113 Z2613 113),(R (R Z6821 u24 24) u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3735,(R Z7573 u24 24),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,Z7738,(R u1 Z102 1)⟩,⟨Z1180,Z5103,Z1180,Z1180⟩,⟨(R u39 Z2003 39),(R Z6100 u64 64),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R Z2970 u60 60),(R Z7036 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u8 Z355 8),Z4351,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1391,(R Z5358 u84 84),Z1391,Z1391⟩,⟨(R u45 Z2306 45),(R Z6452 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3260,(R (R Z7403 u40 40) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u44 Z585 44),(R Z4552 u96 96),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1532 93),Z5509,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6744,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,Z7490,Z3575,Z3575⟩⟩,⟨⟨(R Z984 u84 84),Z4960,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1826 44),Z5675,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2708 113),Z6842,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3794,Z7599,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4150,Z7783,(R u8 Z148 8)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5131,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u44 Z2150 44),Z6272,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3028 124),(R Z7109 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u74 Z491 74),Z4431,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1414,(R Z5389 u84 84),Z1414,Z1414⟩,⟨(R u45 Z2331 45),Z6516,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,(R (R Z7423 u24 24) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z768 79),Z4602,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R Z1627 u24 24),(R Z5541 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2527 49),(R Z6783 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3619,(R Z7510 u24 24),Z3619,Z3619⟩⟩,⟨⟨(R Z1014 u24 24),Z4986,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1863,(R Z5732 u96 96),Z1863,Z1863⟩,⟨(R u62 Z2752 62),Z6870,(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3849,(R Z7640 u24 24),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3857,(R Z7646 u24 24),(R u1 Z10 1)⟩,⟨(R u93 Z1070 93),Z4996,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),(R Z5746 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6877 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z165,Z4162,(R Z7795 u64 64),Z165⟩,⟨(R u29 Z1255 29),(R Z5139 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u74 Z2181 74),(R Z6292 u64 64),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u124 Z3033 124),Z7119,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u74 Z498 74),Z4447,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1421,(R Z5407 u84 84),Z1421,Z1421⟩,⟨(R u45 Z2336 45),Z6536,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3373,(R (R Z7429 u24 24) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4620,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5554,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6789 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,Z7516,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7674 u24 24),(R u65 Z32 65)⟩,⟨Z1124,Z5028,Z1124,Z1124⟩,⟨(R Z1950 u40 40),Z5846,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2828,(R Z6944 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z247,(R Z4264 u84 84),Z247,Z247⟩,⟨(R Z1332 u10 10),Z5177,(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨Z2235,(R Z6336 u80 80),Z2235,Z2235⟩,⟨(R u124 Z3100 124),Z7311,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z534 u15 15),Z4487,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1475 29),(R Z5443 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6612 u40 40),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3456,(R Z7449 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4906,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,(R Z5603 u96 96),Z1750,Z1750⟩,⟨(R u49 Z2579 49),Z6808,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3688,Z7552,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4080 u96 96),(R Z7707 u40 40),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1148,Z5088,Z1148,Z1148⟩,⟨Z1973,Z6012,Z1973,Z1973⟩,⟨(R u113 Z2927 113),Z6992,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4310 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1368,(R Z5340 u84 84),Z1368,Z1368⟩,⟨(R u44 Z2260 44),(R Z6400 u64 64),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7357,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4526 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1501 29),Z5472,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6688 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3531,(R Z7477 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z941,(R Z4943 u84 84),Z941,Z941⟩,⟨Z1800,(R Z5656 u96 96),Z1800,Z1800⟩,⟨Z2626,(R Z6827 u24 24),Z2626,Z2626⟩,⟨Z3758,Z7578,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4128 u84 84),(R (R Z7747 u40 40) u64 64),(R u65 Z117 65)⟩,⟨Z1186,Z5109,Z1186,Z1186⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6140 u40 40),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2988 124),(R Z7072 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u24 24) u40 40),Z4388,(R (R (R u8 Z379 8) u24 24) u40 40),(R (R (R u8 Z379 8) u24 24) u40 40)⟩,⟨Z1400,(R (R Z5367 u84 84) u96 96),Z1400,Z1400⟩,⟨(R u109 Z2315 109),(R Z6476 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3318,(R (R Z7410 u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u74 Z605 74),Z4565,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u29 Z1555 29),(R Z5521 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R Z6767 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3589,Z7496,Z3589,Z3589⟩⟩,⟨⟨Z992,(R Z4968 u96 96),Z992,Z992⟩,⟨Z1834,Z5697,Z1834,Z1834⟩,⟨Z2731,(R Z6848 u40 40),Z2731,Z2731⟩,⟨Z3806,Z7618,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R (R Z7652 u24 24) u40 40),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R Z5003 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5768,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6883 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z189 u72 72),Z4167,(R (R Z7811 u40 40) u64 64),(R Z189 u72 72)⟩,⟨(R u93 Z1287 93),(R Z5147 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2191 44),(R (R Z6301 u24 24) u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3051,Z7141,Z3051,Z3051⟩⟩,⟨⟨(R u74 Z502 74),Z4451,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1430,(R Z5420 u96 96),Z1430,Z1430⟩,⟨(R u109 Z2356 109),Z6556,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3397,(R (R (R Z7433 u24 24) u64 64) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R u8 Z791 8),Z4656,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5572,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6794 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3647,(R Z7523 u40 40),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4052,(R Z7679 u24 24),(R u1 Z38 1)⟩,⟨Z1135,Z5046,Z1135,Z1135⟩,⟨Z1956,Z5960,Z1956,Z1956⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6958 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4274 u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1342,(R Z5313 u84 84),Z1342,Z1342⟩,⟨(R Z2239 u108 108),(R (R Z6345 u64 64) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7320 u24 24),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u79 Z539 79),Z4496,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),(R (R Z6625 u40 40) u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3493,(R Z7455 u80 80),Z3493,Z3493⟩⟩,⟨⟨Z906,(R Z4910 u96 96),Z906,Z906⟩,⟨Z1756,Z5612,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z6813,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3722,(R Z7563 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4087,(R Z7726 u64 64),(R u1 Z89 1)⟩,⟨(R Z1170 u24 24),Z5092,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1994 39),(R Z6028 u64 64),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2942,(R Z7008 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z300,Z4320,Z300,Z300⟩,⟨Z1380,(R Z5345 u84 84),Z1380,Z1380⟩,⟨(R (R u44 Z2267 44) u60 60),Z6416,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3242,Z7390,Z3242,Z3242⟩⟩,⟨⟨(R u44 Z572 44),(R Z4531 u96 96),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1505 29),Z5480,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2494 49),Z6704,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3540,(R (R Z7482 u64 64) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z958,Z4952,Z958,Z958⟩,⟨(R Z1814 u103 103),Z5663,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2652 u60 60),Z6833,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3763,Z7583,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,Z7761,(R u65 Z127 65)⟩,⟨Z1196,(R Z5116 u96 96),Z1196,Z1196⟩,⟨(R u109 Z2110 109),Z6240,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3018,(R Z7077 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4419,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1407,(R Z5375 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R Z6488 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,(R Z7414 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z671,Z4572,Z671,Z671⟩,⟨(R u29 Z1568 29),Z5527,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6774,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3596,(R Z7502 u24 24),Z3596,Z3596⟩⟩,⟨⟨Z999,Z4974,Z999,Z999⟩,⟨Z1848,(R Z5711 u96 96),Z1848,Z1848⟩,⟨Z2744,Z6853,Z2744,Z2744⟩,⟨Z3829,(R Z7629 u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R Z7658 u24 24),(R u65 Z24 65)⟩,⟨Z1102,(R Z5011 u96 96),Z1102,Z1102⟩,⟨(R u109 Z1917 109),Z5782,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2792 56),(R Z6932 u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4171,Z7835,(R (R Z193 u72 72) u84 84)⟩,⟨Z1307,Z5152,Z1307,Z1307⟩,⟨(R u44 Z2199 44),(R Z6312 u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3083 124),(R (R Z7295 u24 24) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u74 Z506 74),Z4468,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u124 Z1449 124),Z5430,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2362 109),(R Z6572 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3427,(R Z7439 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u8 Z795 8),Z4675,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6798 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,Z7533,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,(R (R Z7684 u24 24) u64 64),(R u1 Z45 1)⟩,⟨Z1140,(R Z5076 u84 84),Z1140,Z1140⟩,⟨Z1963,Z5976,Z1963,Z1963⟩,⟨(R u56 Z2841 56),(R Z6973 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z282,(R Z4280 u84 84),Z282,Z282⟩,⟨(R u74 Z1347 74),(R Z5318 u84 84),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2244 44),Z6360,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u62 Z3175 62),(R Z7334 u24 24),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4513 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 Z1489 93),(R Z5457 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6664,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3500,(R (R Z7460 u64 64) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z927,Z4916,Z927,Z927⟩,⟨Z1761,Z5620,Z1761,Z1761⟩,⟨(R u113 Z2604 113),(R Z6818 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3730,(R Z7569 u24 24),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4099,Z7735,(R u1 Z99 1)⟩,⟨Z1175,Z5097,Z1175,Z1175⟩,⟨(R (R u39 Z2000 39) u40 40),Z6068,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u62 Z2963 62),(R Z7033 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u79 Z343 79),Z4347,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,(R Z5353 u84 84),Z1388,Z1388⟩,⟨(R u45 Z2301 45),Z6440,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3246,(R Z7400 u80 80),Z3246,Z3246⟩⟩,⟨⟨Z582,(R Z4536 u96 96),Z582,Z582⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5494,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2507 113),Z6726,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,(R Z7486 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z979,Z4956,Z979,Z979⟩,⟨(R u44 Z1820 44),Z5671,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2682 49),(R Z6838 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3771,Z7592,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z141,(R Z4146 u96 96),(R Z7770 u40 40),Z141⟩,⟨Z1200,Z5126,Z1200,Z1200⟩,⟨Z2133,Z6256,Z2133,Z2133⟩,⟨(R Z3023 u60 60),(R Z7087 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4427 u96 96),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1411,(R Z5383 u84 84),Z1411,Z1411⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6500,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3337,(R Z7419 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u74 Z714 74),Z4596,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5535 u96 96),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2524 49),(R Z6780 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,(R Z7507 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z1009,Z4982,Z1009,Z1009⟩,⟨Z1856,(R Z5719 u96 96),Z1856,Z1856⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6858 u40 40),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩,⟨Z3842,(R (R Z7635 u24 24) u40 40),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R (R Z7663 u24 24) u40 40),(R u65 Z28 65)⟩,⟨(R Z1118 u24 24),Z5020,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1945 u40 40),Z5806,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6937 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4188,(R Z7847 u64 64),(R u65 Z227 65)⟩,⟨Z1322,Z5160,Z1322,Z1322⟩,⟨Z2230,(R (R Z6320 u40 40) u80 80),Z2230,Z2230⟩,⟨(R u124 Z3091 124),(R Z7305 u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u74 Z510 74),Z4474,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u29 Z1470 29),Z5436,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6592,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3451,(R Z7444 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4706,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R Z5598 u96 96),Z1735,Z1735⟩,⟨Z2575,Z6804,Z2575,Z2575⟩,⟨Z3680,(R Z7542 u40 40),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R Z7696 u64 64),(R u65 Z65 65)⟩,⟨Z1144,(R Z5081 u84 84),Z1144,Z1144⟩,⟨Z1969,Z5992,Z1969,Z1969⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z6980 u24 24),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z292,(R Z4291 u84 84),Z292,Z292⟩,⟨Z1355,(R (R Z5329 u84 84) u96 96),Z1355,Z1355⟩,⟨(R u44 Z2251 44),Z6380,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7344,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4517 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1495 93),Z5464,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6676,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3512,(R (R Z7465 u40 40) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R Z932 u84 84),(R Z4939 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u39 Z1770 39),Z5642,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2614 113),(R Z6823 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3738,(R Z7574 u24 24),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4118,Z7739,(R u1 Z103 1)⟩,⟨Z1181,(R Z5104 u96 96),Z1181,Z1181⟩,⟨Z2067,Z6108,Z2067,Z2067⟩,⟨(R u124 Z2975 124),(R Z7053 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u8 Z358 8),Z4352,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1393,(R Z5362 u84 84),Z1393,Z1393⟩,⟨(R u45 Z2310 45),(R Z6456 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3261,(R Z7405 u80 80),Z3261,Z3261⟩⟩,⟨⟨(R Z586 u10 10),Z4556,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u93 Z1534 93),(R Z5510 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6747 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3578,Z7491,Z3578,Z3578⟩⟩,⟨⟨(R Z985 u84 84),Z4961,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 Z1827 44),Z5679,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2713 113),Z6843,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3797,Z7601,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4152,Z7784,(R u8 Z154 8)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z5132,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨(R Z2161 u10 10),Z6276,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u124 Z3029 124),(R (R Z7110 u24 24) u40 40),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u74 Z492 74),Z4434,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1415,(R Z5397 u84 84),Z1415,Z1415⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6520,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3352,(R (R Z7424 u24 24) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4603,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5545,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6784 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,(R (R Z7511 u24 24) u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z1015 u24 24),Z4990,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1865 u108 108),(R Z5733 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2754 62),Z6872,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3850,(R Z7641 u24 24),Z3850,Z3850⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37659 ok37659)
