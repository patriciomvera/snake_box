import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s30547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 9371846796239801221150) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 138001863180344) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 135253218738246) (lf 16040927463) (lf 16040927463))) (node (node (lf 13356032135) (lf 810742501865848876) (lf 13356032135) (lf 13356032135)) (node (lf 11879669903) (lf 8265105215404137693238) (lf 11879669903) (lf 11879669903)) (node (lf 663625) (lf 82472499068936) (lf 663625) (lf 663625)) (node (lf 2023543) (lf 1153029268558086192) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1144024267454660680) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 698140415144149006) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 1153051256375050252) (lf 53332287234073) (lf 53332287234073)) (lf 3482023)) (node (node (lf 48929945346057) (lf 123155503644696) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581247) (lf 13288128539) (lf 1581247) (lf 1581247)) (node (lf 141302345474257) (lf 1153030366324899862) (lf 141302345474257) (lf 141302345474257)) (lf 3522881))) (node (node (node (lf 1597575) (lf 774708756306296856) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 7084369473998944649260) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 107762542116932) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 134155988795496) (lf 15638257865) (lf 15638257865))) (node (node (lf 2885787659) (lf 963869287243235380) (lf 2885787659) (lf 2885787659)) (node (lf 12953460909) (lf 139650862661696) (lf 12953460909) (lf 12953460909)) (node (lf 64327403610181) (lf 17180983304) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783927) (lf 1062963868517138488) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516071190661) (lf 1144031966183538774) (lf 99516071190661) (lf 99516071190661)) (node (lf 516157) (lf 9932333076) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 135249460641806) (lf 1810587) (lf 1810587)) (lf 3326231)) (node (node (lf 237595) (lf 94568469331996) (lf 237595) (lf 237595)) (node (lf 1441187618913452080) (lf 2097179) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 134151425392676) (lf 1892581) (lf 1892581)) (lf 3408215))) (node (node (node (lf 4630683653) (lf 10939990040) (lf 4630683653) (lf 4630683653)) (node (lf 7181017131) (lf 116559775957036) (lf 7181017131) (lf 7181017131)) (node (lf 14027415749) (lf 1071965573368102982) (lf 14027415749) (lf 14027415749)) (node (lf 15906726061) (lf 140748494667812) (lf 15906726061) (lf 15906726061))) (node (node (lf 11611119757) (lf 12214255651) (lf 11611119757) (lf 11611119757)) (node (lf 64324987412501) (lf 9127026696) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653250196) (lf 1153055654153191432) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17181868264) (lf 1044949469739286608) (lf 17181868264) (lf 17181868264))) (node (node (lf 47832447000599) (lf 86871619387416) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466523) (lf 1071941933398343700) (lf 1466523) (lf 1466523)) (node (lf 761885) (lf 9932832788) (lf 761885) (lf 761885)) (lf 3227941)) (node (node (lf 990895282651873420) (lf 105563585773596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1728707) (lf 1071946881670430756) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 108863462883376) (lf 1876069) (lf 1876069)) (lf 3440993))) (node (node (node (lf 4764803079) (lf 810737553727979550) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 9371846808334429126708) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472298741900) (lf 138005084799064) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 9224480056519836713138) (lf 882796792335859750) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435924489) (lf 1008913531800387648) (lf 5435924489) (lf 5435924489)) (node (lf 1098981675319574676) (lf 1130484879725854732) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 17181016076) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099734106302)) (node (node (lf 118209782145171) (lf 7896026202248525037592) (lf 118209782145171) (lf 118209782145171)) (node (lf 499741) (lf 1130533258909286422) (lf 499741) (lf 499741)) (node (lf 778271) (lf 127553416003606) (lf 778271) (lf 778271)) (lf 3359031)) (node (node (lf 417827) (lf 8264916051025648255006) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 1130534359494672422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 16509747256) (lf 15906676901) (lf 15906676901)) (lf 3244397)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 117658348077086) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 16845045816) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 130855843250256) (lf 16040911047) (lf 16040911047))) (node (node (lf 4899151881) (lf 954857684640227372) (lf 4899151881) (lf 4899151881)) (node (lf 11476983951) (lf 139650191573046) (lf 11476983951) (lf 11476983951)) (node (lf 15034097864) (lf 90169080578056) (lf 15034097864) (lf 15034097864)) (node (lf 69826975162423) (lf 9076734929752535203888) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 46732801187861) (lf 14228414548) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 792718756098211854) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210304249880) (lf 675618015336906766) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211529)) (node (node (lf 48932092846101) (lf 6715326497336932417564) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819292319) (lf 720923) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 1098960780235833366) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293509))) (node (node (node (lf 1335443) (lf 819738699561877528) (lf 1335443) (lf 1335443)) (node (lf 15637733513) (lf 100067101294636) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035269) (lf 1130533261996294212) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908937) (lf 135255768875116) (lf 1908937) (lf 1908937))) (node (node (lf 7453250302387237781643) (lf 12080021539) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 123158724870216) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 1153018270757289992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421719) (lf 1153030369411907652) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117108525670533) (lf 1144037461594194016) (lf 117108525670533) (lf 117108525670533)) (node (lf 516123) (lf 747682760227078164) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 936826793187803150) (lf 1826971) (lf 1826971)) (lf 3391773)) (node (node (lf 1269907) (lf 7896017197248293535772) (lf 1269907) (lf 1269907)) (node (lf 140750441922748) (lf 1130494776941264932) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 11140530214) (lf 1876131) (lf 1876131)) (lf 3178841))) (node (node (node (lf 11074084997) (lf 1143997876692082712) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 123156845821996) (lf 15772000427) (lf 15772000427)) (node (lf 14832771269) (lf 140754334302278) (lf 14832771269) (lf 14832771269)) (node (lf 8523735147) (lf 1153030367264423972) (lf 8523735147) (lf 8523735147))) (node (node (lf 2080497671) (lf 1144014371850010678) (lf 2080497671) (lf 2080497671)) (node (lf 64324987297813) (lf 1130494775062216712) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 90169349013516) (lf 65426915254295) (lf 65426915254295)) (node (lf 208914994790460) (lf 1153052360450097232) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84023517546404981246148614) (lf 7084324427007554584600) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056347) (lf 10403102742) (lf 2056347) (lf 2056347)) (node (lf 1810645) (lf 17181081620) (lf 1810645) (lf 1810645)) (lf 3162407)) (node (node (lf 10551960965571011592206) (lf 9371846795140289593372) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115941660810297348) (lf 140754334023716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 129754184122416) (lf 7047258149) (lf 7047258149)) (lf 3539297))) (node (node (node (lf 2617434119) (lf 900809546275553310) (lf 2617434119) (lf 2617434119)) (node (lf 97318390243469) (lf 117659824472116) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747471) (lf 1130537662458789992) (lf 7449747471) (lf 7449747471)) (node (lf 7852564565) (lf 1062940778773020710) (lf 7852564565) (lf 7852564565))) (node (node (lf 10035389090457404407816) (lf 13087801408) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1499191) (lf 1130493675819008012) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 1153011673955860492) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249067233)) (node (node (lf 118209782145159) (lf 7822284261949826400280) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 140747891458070) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 738672808166719510) (lf 15101321375) (lf 15101321375)) (lf 3211577)) (node (node (lf 1466531) (lf 98966650126366) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 140754334040102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 13154058308) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 6715425585324827770924) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 130852286480440) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 15570108504) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004103) (lf 864790095440904244) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176731369638) (lf 7896161332227578953792) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 16309199059) (lf 107761266884616) (lf 16309199059) (lf 16309199059)) (node (lf 13798732086116386258998) (lf 1098975073886994480) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 99516071190675) (lf 1144030862041055299) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220062870) (lf 936833944174329870) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778323) (lf 96766553096206) (lf 778323) (lf 778323)) (lf 3408145)) (node (node (lf 10330573028832560988168) (lf 8264852999531353325596) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325151) (lf 15570526312) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 11006312484) (lf 942181) (lf 942181)) (lf 3293511))) (node (node (node (lf 872488965) (lf 900809545872900120) (lf 872488965) (lf 872488965)) (node (lf 15637815433) (lf 8265006130714777223212) (lf 15637815433) (lf 15637815433)) (node (lf 1044949476249747652) (lf 1130538759554515012) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 17181884534) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020005381) (lf 1144013272338382900) (lf 3020005381) (lf 3020005381)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 8560181037701221892104) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001717) (lf 140750642413636) (lf 17249001717) (lf 17249001717))) (node (node (lf 7822122132367603810436) (lf 6715317487938654404632) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548459) (lf 85222083723284) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1071934784022446094) (lf 2056395) (lf 2056395)) (lf 3359007)) (node (node (lf 10478164980977407000588) (lf 7896026204447548293148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 137999715598372) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 11140792358) (lf 1892515) (lf 1892515)) (lf 3359067))) (node (node (node (lf 13221601413) (lf 900805692213452828) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 9371765743541136310324) (lf 1417261) (lf 1417261)) (node (lf 15906513037) (lf 1130537660848177232) (lf 15906513037) (lf 15906513037)) (node (lf 139654017663206) (lf 1107975676206186532) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 86871016292486) (lf 900825483422752832) (lf 86871016292486) (lf 86871016292486)) (node (lf 99517816152213) (lf 137997836812296) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 107761535320076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089087) (lf 1099008059235991640) (lf 2089087) (lf 2089087))) (node (node (lf 87421443301511) (lf 94568200896536) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575917) (lf 1130494776001740822) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1153035863748902932) (lf 6510338135) (lf 6510338135)) (lf 3326247)) (node (node (lf 855771350710796430) (lf 8265105201110486532124) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490495621) (lf 891803996086911014) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 17181311024) (lf 7852564549) (lf 7852564549)) (lf 3260771))) (node (node (node (lf 10134560903) (lf 963857187447791646) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 7822284278442500816950) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449665551) (lf 1130538762775740532) (lf 7449665551) (lf 7449665551)) (node (lf 16443662549) (lf 1153055656166457382) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675923) (lf 954873077803057219) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 85221547114508) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 9002803818478277361676) (lf 48934106603593) (lf 48934106603593)) (lf 141304291655872)) (node (node (lf 7896026202252887867526) (lf 9371810764144247308312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 11141341222) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 747680007421476886) (lf 1843297) (lf 1843297)) (lf 3506491)) (node (node (lf 10773348927599370608674) (lf 8264961087021922041886) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1646665) (lf 1130512369932877872) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 135253084520516) (lf 7047274567) (lf 7047274567)) (lf 3162487)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 7896017206044386557996) (lf 12282290311) (lf 12282290311)) (node (lf 57730333745161) (lf 138005219033144) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621353597059760200) (lf 16509747288) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13490135177) (lf 900818892459933748) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176328683662) (lf 8265105220901695832128) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 16309182611) (lf 127552476479496) (lf 16309182611) (lf 16309182611)) (node (lf 16577880279) (lf 1153056756349190192) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136283283) (lf 14362001475) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558553) (lf 1130534357884059662) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 114358739402766) (lf 1827037) (lf 1827037)) (lf 3195157)) (node (node (lf 10268885140) (lf 6715389547731715719196) (lf 10268885140) (lf 10268885140)) (node (lf 11806208975238779568176) (lf 16375832692) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843843) (lf 11006574628) (lf 843843) (lf 843843)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 963859940656201752) (lf 1409392645) (lf 1409392645)) (node (lf 127555161342088) (lf 109962706092076) (lf 127555161342088) (lf 127555161342088)) (node (lf 1663051) (lf 108862053744710) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 792723700276658212) (lf 1941613) (lf 1941613))) (node (node (lf 11610988683) (lf 900827140072210486) (lf 11610988683) (lf 11610988683)) (node (lf 16308920467) (lf 139652339056726) (lf 16308920467) (lf 16308920467)) (node (lf 990909030104334484) (lf 1153035862943596552) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753999134952) (lf 1153035867104346182) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7822230220957885309060) (lf 85772107743256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564843) (lf 1130517865612050452) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 9932570644) (lf 794717) (lf 794717)) (lf 3490079)) (node (node (lf 103914386137229) (lf 7379562406379015110684) (lf 103914386137229) (lf 103914386137229)) (node (lf 680003) (lf 90170356072484) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 135251071254566) (lf 1990851) (lf 1990851)) (lf 3539291))) (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 9371810779537410097204) (lf 59926403964965) (lf 59926403964965)) (node (lf 990906280788394124) (lf 140754334384208) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16443662547) (lf 792724799788285990) (lf 16443662547) (lf 16443662547))) (node (node (lf 3288457225) (lf 954870336271843392) (lf 3288457225) (lf 3288457225)) (node (lf 134702859460757) (lf 1130538755527983112) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 127552744914956) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884026638398)) (node (node (lf 118207768879239) (lf 98966247473176) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094074909) (lf 1130512368188047382) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 96767089967126) (lf 778327) (lf 778327)) (lf 3326251)) (node (node (lf 8191210140077751713934) (lf 139648446742556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 91265370996763) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 720952) (lf 15638241477) (lf 15638241477)) (lf 3211625))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 7896107283534492270646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879407054862) (lf 9076428662987640897544) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443547829) (lf 96762929283120) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 1008916280780783688) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 1130538755796418572) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106505241) (lf 1153035863212032012) (lf 48934106505241) (lf 48934106505241)) (lf 3293443)) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 2056248) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 82469278122006) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408193)) (node (node (lf 11611185285) (lf 8265006123018195828766) (lf 11611185285) (lf 11611185285)) (node (lf 40136939708425) (lf 1130533260654116912) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 127556637229126) (lf 7449927719) (lf 7449927719)) (lf 3342711))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 116558836432926) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 138001997414456) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 17181491270) (lf 16577798375) (lf 16577798375))) (node (node (lf 1122313) (lf 819749701120606252) (lf 1122313) (lf 1122313)) (node (lf 11879637135) (lf 117659958689846) (lf 11879637135) (lf 11879637135)) (node (lf 794705) (lf 6124994647185017716744) (lf 794705) (lf 794705)) (node (lf 69826975260759) (lf 891809489148756016) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29139004497941) (lf 1144024264971190339) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 10403037198) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438565912) (lf 1153055654421626892) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3514795)) (node (node (lf 48932092846103) (lf 9371954879332323426328) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575583) (lf 13288824902) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 936831191771381782) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567))) (node (node (node (lf 1204363) (lf 810731499300347928) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 7822239236948668891180) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035271) (lf 138001863344196) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908967) (lf 135255500439656) (lf 1908967) (lf 1908967))) (node (node (lf 9597722763) (lf 963869282075697204) (lf 9597722763) (lf 9597722763)) (node (lf 1581233) (lf 7896161336625625464904) (lf 1581233) (lf 1581233)) (node (lf 48933972254741) (lf 1153011673687425032) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 140751447654456) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235077) (lf 15033720928) (lf 117108257235077) (lf 117108257235077)) (node (lf 499739) (lf 10403086356) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 738668410120208398) (lf 1827027) (lf 1827027)) (lf 3408153)) (node (node (lf 253979) (lf 9371720694350722990108) (lf 253979) (lf 253979)) (node (lf 141300197744817) (lf 2097307) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 135250937036836) (lf 1925349) (lf 1925349)) (lf 3424599))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (node (lf 10994736873683535806474) (lf 9371900847131911159852) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15906513099) (lf 1130534361642156102) (lf 15906513099) (lf 15906513099)) (node (lf 15906676909) (lf 882795692824231972) (lf 15906676909) (lf 15906676909))) (node (node (lf 774704907278172292) (lf 12215148598) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638464533) (lf 10402988040) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 81373255860236) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 1098992666073038928) (lf 2089211) (lf 2089211))) (node (node (lf 30238650327059) (lf 9371657641756916432920) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056371) (lf 1130534358286712852) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 127553281785876) (lf 15101305045) (lf 15101305045)) (lf 3260709)) (node (node (lf 8117414155484147122316) (lf 9371810766343270563868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 1130537657895387172) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 114361021104176) (lf 7315726437) (lf 7315726437)) (lf 3473761))) (node (node (node (lf 1543626759) (lf 810734798842003486) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 116560312827956) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436432455) (lf 138005219033176) (lf 5436432455) (lf 5436432455)) (node (lf 2007157) (lf 1153029267886997542) (lf 2007157) (lf 2007157))) (node (node (lf 5436219405) (lf 12885426211) (lf 5436219405) (lf 5436219405)) (node (lf 1098977826827436180) (lf 1130485979237498892) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108007568553951430) (lf 7305649320498383061004) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445881521099733975230)) (node (node (lf 100615985488007) (lf 100065759117336) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 1130534358420930582) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 134150485868566) (lf 8523603999) (lf 8523603999)) (lf 3408183)) (node (node (lf 1351843) (lf 94568603549726) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 1130537658029604902) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 2097208) (lf 16443547845) (lf 16443547845)) (lf 3342701)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 1324087979878400006) (lf 9371909846634584522782) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 44535120437257) (lf 127553751547960) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 134154378182736) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205143286557491204) (lf 11544059948) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040419471) (lf 7822320312737077985344) (lf 16040419471) (lf 16040419471)) (node (lf 1728595) (lf 91268592222216) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 1153035865627951152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 83418980732527781374738436) (lf 14227767363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974220161190) (lf 85221681070094) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778333) (lf 1153003977508569102) (lf 778333) (lf 778333)) (lf 3293449)) (node (node (lf 48932092846089) (lf 7084261378811794538524) (lf 48932092846089) (lf 48932092846089)) (node (lf 17114325175) (lf 1269848) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668560) (lf 140747555405846) (lf 140752589668560) (lf 140752589668560)) (lf 3342661))) (node (node (node (lf 1597587) (lf 864780748853870616) (lf 1597587) (lf 1597587)) (node (lf 11879620745) (lf 9371765739143089799212) (lf 11879620745) (lf 11879620745)) (node (lf 114912455598217) (lf 1071964473856475204) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 135255903092846) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 12080930868) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 139651399532616) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 1153029265873731592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310323415) (lf 1153035866970128452) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136348821) (lf 17046986878) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584834534455200006170) (lf 1130494775867523092) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 1153029266276384782) (lf 1728715) (lf 1728715)) (lf 3440925)) (node (node (lf 1269899) (lf 98966515908636) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151792) (lf 792723704772952100) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925351) (lf 107763280150566) (lf 1925351) (lf 1925351)) (lf 3211609))) (node (node (node (lf 13221568645) (lf 810737553593761820) (lf 13221568645) (lf 13221568645)) (node (lf 1400971) (lf 139649520484396) (lf 1400971) (lf 1400971)) (node (lf 15906513093) (lf 114359611883600) (lf 15906513093) (lf 15906513093)) (node (lf 8523735143) (lf 1062939679261392932) (lf 8523735143) (lf 8523735143))) (node (node (lf 253967) (lf 1144014369366499382) (lf 253967) (lf 253967)) (node (lf 93089501971846011145191444) (lf 137997836550152) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003799) (lf 91268860657676) (lf 65426781003799) (lf 65426781003799)) (node (lf 208914994659388) (lf 1153055658985029712) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 87421443301523) (lf 7379472332187444281368) (lf 87421443301523) (lf 87421443301523)) (node (lf 9224227824150015983770) (lf 16845553686) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 747678907909849108) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 10551960982613777399830) (lf 8265096193911231774748) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565910645915652) (lf 91269867438118) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 130853695766576) (lf 7852630117) (lf 7852630117)) (lf 3162467))) (node (node (node (lf 4764917767) (lf 900806791725080606) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577765) (lf 9371909858729212428340) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449698375) (lf 1130538761970434152) (lf 7449698375) (lf 7449698375)) (node (lf 7852564533) (lf 1098969576328855590) (lf 7852564533) (lf 7852564533))) (node (node (lf 1225023082331226124) (lf 1144019869408149568) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 31339772796967) (lf 1130494775330652172) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 1153012773467504652) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249067201)) (node (node (lf 6715326495144419672198) (lf 7896071238244798824472) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058205) (lf 140754333909014) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 6494001593950499291158) (lf 17114587351) (lf 17114587351)) (lf 3277113)) (node (node (lf 1351717) (lf 9371756724247253647390) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 96767425577008) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 127556503011396) (lf 1892455) (lf 1892455)) (lf 3195253)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 1499303) (lf 7084360466799689891884) (lf 1499303) (lf 1499303)) (node (lf 57730333810761) (lf 134150821412920) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 15838576728) (lf 1908841) (lf 1908841))) (node (node (lf 10268778629) (lf 864790088998453300) (lf 10268778629) (lf 10268778629)) (node (lf 1071953479747289230) (lf 8265096213702441074752) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14295916691) (lf 108860778528776) (lf 14295916691) (lf 14295916691)) (node (lf 13798700558169410289718) (lf 1107982273275953200) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108257235091) (lf 1008923970718318627) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 85221681332238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 9529917454) (lf 778315) (lf 778315)) (lf 3457297)) (node (node (lf 10330573028832560971784) (lf 86871887822876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1581121) (lf 16846225512) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 107763145932836) (lf 827459) (lf 827459)) (lf 3457353))) (node (node (node (lf 1409359877) (lf 900803493190197272) (lf 1409359877) (lf 1409359877)) (node (lf 96768164659336) (lf 105564659515436) (lf 96768164659336) (lf 96768164659336)) (node (lf 1044945627757707400) (lf 140754334285892) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 747687704002871332) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020136461) (lf 1144013269854871604) (lf 3020136461) (lf 3020136461)) (node (lf 16308936883) (lf 139652204838996) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 1153030365385375752) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 1153055658179723332) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822230220957885309074) (lf 7084252369413516525592) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548443) (lf 137998641856532) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 140747018534926) (lf 1663131) (lf 1663131)) (lf 3408159)) (node (node (lf 10478164998020038606868) (lf 8264961085922410414108) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 565315) (lf 1130511269615927332) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 127554489745446) (lf 1990891) (lf 1990891)) (lf 3391835))) (node (node (node (lf 11074183301) (lf 900827138327379996) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 7822284277342989189172) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832672909) (lf 1130538760359821392) (lf 14832672909) (lf 14832672909)) (node (lf 7986913395) (lf 140748494929956) (lf 7986913395) (lf 7986913395))) (node (node (lf 1006739465) (lf 954868679756480547) (lf 1006739465) (lf 1006739465)) (node (lf 134702322573461) (lf 1130531058946473992) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 108861046964236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640414) (lf 140753326932056) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615985504407) (lf 9371720692151699734552) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362575901) (lf 85222217941014) (lf 4362575901) (lf 4362575901)) (node (lf 794719) (lf 140747421188116) (lf 794719) (lf 794719)) (lf 3162411)) (node (node (lf 999886538786652302) (lf 117658213859356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111478853765) (lf 1130512369261789222) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 13153894456) (lf 7852564517) (lf 7852564517)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 1008895937332641822) (lf 11208302727) (lf 11208302727)) (node (lf 6936768500368374268044) (lf 8265006136212335362102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879407054918) (lf 140753864188020) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443662517) (lf 882802288551723056) (lf 16443662517) (lf 16443662517))) (node (node (lf 10134659219) (lf 963880282359513160) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 137998105247756) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603545) (lf 1153018271025725452) (lf 48934106603545) (lf 48934106603545)) (lf 3187075)) (node (node (lf 7896026205551489900678) (lf 7822320290746845429784) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362592311) (lf 16845684774) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 792716001547780118) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522875)) (node (node (lf 10773348923200854310916) (lf 100066161770526) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 936845489918836784) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 17181474884) (lf 7047274535) (lf 7047274535)) (lf 3211639)))) (node (node (node (node (lf 1138823) (lf 734172511369134104) (lf 1138823) (lf 1138823)) (node (lf 12282290311) (lf 8264952087519248678956) (lf 12282290311) (lf 12282290311)) (node (lf 99135164195684672269221896) (lf 891820488761327684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621353597059760200) (lf 2097240) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 900803497552822404) (lf 900818886352986164) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 117660629778496) (lf 1450033) (lf 1450033)) (node (lf 8929188018558074372242) (lf 129751499767816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 107758045659192) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542169) (lf 140747891392526) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 9530179598) (lf 1810643) (lf 1810643)) (lf 3277077)) (node (node (lf 84122707067016) (lf 7379472334386467536924) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047702584) (lf 16846323828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942187) (lf 127554355527716) (lf 942187) (lf 942187)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 963853888912908312) (lf 2483134469) (lf 2483134469)) (node (lf 127555161325704) (lf 9371846803936382615596) (lf 127555161325704) (lf 127555161325704)) (node (lf 876619) (lf 138001997561926) (lf 876619) (lf 876619)) (node (lf 7315742765) (lf 9002803831672416895012) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293049477) (lf 963870386754863158) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 139653010145376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 1044909887320686600) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17181884660) (lf 1044943972181147718) (lf 17181884660) (lf 17181884660))) (node (node (lf 1237015) (lf 9371648634557661675544) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 137998642118676) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 107762072190996) (lf 6510321693) (lf 6510321693)) (lf 3522847)) (node (node (lf 846763051944411276) (lf 7822284264148849655836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1614019) (lf 137999715860516) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 17181229094) (lf 1990819) (lf 1990819)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 10469531676) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 7822320306140008218676) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062963874826322060) (lf 127553751547992) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16443662515) (lf 9076590809066900946982) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435940873) (lf 963875879145463872) (lf 5435940873) (lf 5435940873)) (node (lf 134702322458773) (lf 140746615382024) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 129751768203276) (lf 135804116164759) (lf 135804116164759)) (lf 141304358953199)) (node (node (lf 118209782161559) (lf 9371756720948718764056) (lf 118209782161559) (lf 118209782161559)) (node (lf 499765) (lf 1130517865746268182) (lf 499765) (lf 499765)) (node (lf 8523604055) (lf 10066788374) (lf 8523604055) (lf 8523604055)) (lf 3391789)) (node (node (lf 303139) (lf 6715389548831227346974) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 137999850078246) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 15570108472) (lf 15638241445) (lf 15638241445)) (lf 3260777))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 109963377180726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407022094) (lf 1152998479547695112) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 16443416757) (lf 1107982273275691056) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161207443) (lf 13423108168) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 140747891376140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332425) (lf 1062926485121859596) (lf 53332287332425) (lf 53332287332425)) (lf 3350935)) (node (node (lf 31337759301653) (lf 9371900836136794882072) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341879) (lf 13153894427) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 882787996242837526) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440961)) (node (node (lf 15369347237) (lf 105563719991326) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852103) (lf 1071953478740197424) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 129755660517446) (lf 7986798663) (lf 7986798663)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 9371900839435329765406) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 114359611818040) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 13959364688) (lf 15638257863) (lf 15638257863))) (node (node (lf 1677795335) (lf 864785690951942188) (lf 1677795335) (lf 1677795335)) (node (lf 16040468647) (lf 9371909859828724056118) (lf 16040468647) (lf 16040468647)) (node (lf 6510223433) (lf 7305586267904576503816) (lf 6510223433) (lf 6510223433)) (node (lf 69826975260727) (lf 8707755012281399296048) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 46731190542357) (lf 1144024269602144328) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322647) (lf 738675560569667598) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691760790363645214744) (lf 81373390077966) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3547567)) (node (node (lf 31337759285257) (lf 139648178307096) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114341567) (lf 16845946950) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 1153035863883120662) (lf 123709958095056) (lf 123709958095056)) (lf 3178821))) (node (node (node (lf 1335435) (lf 810737553325326360) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 7896026213243641315372) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614601) (lf 1044942876092203076) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 17181769832) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624254603) (lf 1008905283517022260) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 116561655005256) (lf 12953460909) (lf 12953460909)) (node (lf 64327403610133) (lf 7305658325498614562824) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 129749620555832) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (node (lf 516147) (lf 16845537300) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 7674593210272011567118) (lf 1827019) (lf 1827019)) (lf 3424537)) (node (node (lf 1286299) (lf 6715425576528734748700) (lf 1286299) (lf 1286299)) (node (lf 106115624304816) (lf 2097403) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990885) (lf 17181212708) (lf 1990885) (lf 1990885)) (lf 3473751))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (node (lf 1417387) (lf 117659287601196) (lf 1417387) (lf 1417387)) (node (lf 14027415693) (lf 1130537660177088582) (lf 14027415693) (lf 14027415693)) (node (lf 130307833233580) (lf 1153029267752779812) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 16845438984) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 675616915825278988) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056435) (lf 140751447720016) (lf 2056435) (lf 2056435))) (node (node (lf 30238650327047) (lf 6641602569237720039448) (lf 30238650327047) (lf 30238650327047)) (node (lf 1400987) (lf 1130537656821645332) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 134150351650836) (lf 1843421) (lf 1843421)) (lf 3309861)) (node (node (lf 1302559) (lf 7822320292945868685340) (lf 1302559) (lf 1302559)) (node (lf 11953940565910847266882) (lf 1130538757407031332) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7852597349) (lf 11811881008) (lf 7852597349) (lf 7852597349)) (lf 3490145))) (node (node (node (lf 2617368583) (lf 864780749256523806) (lf 2617368583) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 9371900851529957670964) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449747527) (lf 17181139032) (lf 7449747527) (lf 7449747527)) (node (lf 7852679253) (lf 1153030367398641702) (lf 7852679253) (lf 7852679253))) (node (node (lf 5436219401) (lf 12886237248) (lf 5436219401) (lf 5436219401)) (node (lf 9002857884217955877012) (lf 10403020812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 738667310608580620) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445881521099197104318)) (node (node (lf 118208171532423) (lf 9371765728147973521432) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 1130537656955863062) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 135249997512726) (lf 15101321431) (lf 15101321431)) (lf 3424567)) (node (node (lf 1368227) (lf 9371720695450234617886) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 1130538757541249062) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 108864805060676) (lf 16443547813) (lf 16443547813)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 1324114369164140578) (lf 123155906297886) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 57730333745221) (lf 138004279394360) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 135253889826896) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268778631) (lf 13087637548) (lf 10268778631) (lf 10268778631)) (node (lf 16040386703) (lf 8265042170506912530496) (lf 16040386703) (lf 16040386703)) (node (lf 5839167571) (lf 96766150443016) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386390102) (lf 1062946276331159600) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 83418980840614172431630340) (lf 14228676692) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974220161174) (lf 882790748645785614) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761939) (lf 90169483231246) (lf 761939) (lf 761939)) (lf 3326217)) (node (node (lf 10330573011789929414664) (lf 7379409283991684235292) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564831) (lf 2056280) (lf 1564831) (lf 1564831)) (node (lf 140752589652176) (lf 91270471270436) (lf 140752589652176) (lf 140752589652176)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 864774695835664408) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815461) (lf 7822284272944942678060) (lf 15637815461) (lf 15637815461)) (node (lf 128106595131529) (lf 1130534361507938372) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 135256305746036) (lf 7315742795) (lf 7315742795))) (node (node (lf 1946263563) (lf 12080144436) (lf 1946263563) (lf 1946263563)) (node (lf 7717969971) (lf 8265105231896812109908) (lf 7717969971) (lf 7717969971)) (node (lf 134704470319301) (lf 7674737322161552801800) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 1062957271447437380) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136283269) (lf 17046683715) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 792718756500865044) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 9076734911060837531662) (lf 2056403) (lf 2056403)) (lf 3490077)) (node (node (lf 1286173) (lf 9371756723147742019612) (lf 1286173) (lf 1286173)) (node (lf 140750441922736) (lf 1130500274499485732) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990887) (lf 108862791794726) (lf 1990887) (lf 1990887)) (lf 3277145))) (node (node (node (lf 10000375941) (lf 819744752848519196) (lf 10000375941) (lf 10000375941)) (node (lf 1925291) (lf 7379517383576880857140) (lf 1925291) (lf 1925291)) (node (lf 14027366541) (lf 138002668650576) (lf 14027366541) (lf 14027366541)) (node (lf 17114718443) (lf 1071946878650351652) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480971) (lf 1144021519950659638) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337380) (lf 1130511267736879112) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426780905495) (lf 96766418878476) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914457788476) (lf 1153056758496673872) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 100615582834835) (lf 7822194189957278826520) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548349) (lf 738675561106538518) (lf 1548349) (lf 1548349)) (node (lf 1810589) (lf 7674638249566820237332) (lf 1810589) (lf 1810589)) (lf 3260711)) (node (node (lf 10551960982613777399822) (lf 116558702215196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14295834821) (lf 137999849816102) (lf 14295834821) (lf 14295834821)) (node (lf 7315693637) (lf 134152230699056) (lf 7315693637) (lf 7315693637)) (lf 3195235))) (node (node (node (lf 4765048839) (lf 954849988058832926) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577741) (lf 123157382692916) (lf 130304007577741) (lf 130304007577741)) (node (lf 5033746447) (lf 1130537662727225452) (lf 5033746447) (lf 5033746447)) (node (lf 7852433461) (lf 140748629147686) (lf 7852433461) (lf 7852433461))) (node (node (lf 1225023082331226120) (lf 1144019866924638272) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 34638441930791) (lf 1130500272888872972) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798001593970114710) (lf 7305703363693911605260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304358772929)) (node (node (lf 7895918115861830975622) (lf 8265006119719660945432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12684992669) (lf 11006148635) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 7231871356900223533078) (lf 14967038111) (lf 14967038111)) (lf 3359035)) (node (node (lf 29140078338053) (lf 7822239229252087496734) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486466154191170060422) (lf 882802294390292528) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 129755526299716) (lf 7449944167) (lf 7449944167)) (lf 3228021)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 1368199) (lf 7379508371979579588652) (lf 1368199) (lf 1368199)) (node (lf 48933703852041) (lf 138005084799032) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 15972810840) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 110511187370117) (lf 878307492533633076) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176731369614) (lf 116561118134336) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 16309215443) (lf 114358336749576) (lf 16309215443) (lf 16309215443)) (node (lf 13798732086115580952630) (lf 140749300236336) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 99516339626131) (lf 14362001443) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 137998239465486) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 107761669537806) (lf 680011) (lf 680011)) (lf 3490065)) (node (node (lf 84122774184073) (lf 9371657643955939688476) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222010417) (lf 15838961772) (lf 35738222010417) (lf 35738222010417)) (node (lf 827427) (lf 108862657576996) (lf 827427) (lf 827427)) (lf 3359055))) (node (node (node (lf 2483101701) (lf 954852741401444376) (lf 2483101701) (lf 2483101701)) (node (lf 127555161342116) (lf 9371810775139363586092) (lf 127555161342116) (lf 127555161342116)) (node (lf 1044949476249747592) (lf 936857584546742342) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 1153012775078117412) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 900819991971561526) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 123159664394326) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 936823495189987336) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001705) (lf 936857580050448454) (lf 17249001705) (lf 17249001705))) (node (node (lf 7822230218758660702340) (lf 7379400274593406222360) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056381) (lf 1130512368053829652) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 82473304375316) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 10478164998020038606860) (lf 100066027552796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 581699) (lf 891802896575283236) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 129753513033766) (lf 1925315) (lf 1925315)) (lf 3473755))) (node (node (node (lf 13221666949) (lf 954852741669879836) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416811) (lf 8265006135112823734324) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906414733) (lf 140751447654427) (lf 15906414733) (lf 15906414733)) (node (lf 13651122103080490516530) (lf 792724797640802342) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 3288457229) (lf 954868685058244672) (lf 3288457229) (lf 3288457229)) (node (lf 103915996881045) (lf 1130533257969762312) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215052822) (lf 114358605185036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1720444884563640382) (lf 140753461166168) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118208171548823) (lf 7084360455804573614104) (lf 118208171548823) (lf 118208171548823)) (node (lf 532541) (lf 137998776074262) (lf 532541) (lf 532541)) (node (lf 8523620447) (lf 1153055654958497812) (lf 8523620447) (lf 8523620447)) (lf 3244331)) (node (node (lf 999903581552459926) (lf 9371909845535072895004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369674949) (lf 936839992360697894) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 13288128568) (lf 6778560549) (lf 6778560549)) (lf 3342691))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (node (lf 8707709976289488486564) (lf 105565330604086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322848423588385046542) (lf 140754334679156) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 134706483601589) (lf 891809487940681776) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 963880277192015939) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 1130533258238197772) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348809) (lf 8707754992490189996044) (lf 53332287348809) (lf 53332287348809)) (lf 3260675)) (node (node (lf 7896026205551422750854) (lf 109961363914776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 11812429872) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 792716003695263766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 10773348927598900822020) (lf 9371765731446508404766) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 96767425839152) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 114362497499206) (lf 7986864231) (lf 7986864231)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 734173610880778264) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 98967589650476) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 1130512371275055172) (lf 114912455614661) (lf 114912455614661)) (node (lf 197919140266056) (lf 129757942218856) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 1138699) (lf 954862082686615587) (lf 1138699) (lf 1138699)) (node (lf 4362477613) (lf 123158187999296) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 134149546344456) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 140750642249784) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339658901) (lf 1144031964036055126) (lf 99516339658901) (lf 99516339658901)) (node (lf 1405154423445291032) (lf 698140415546802196) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810635) (lf 127552879132686) (lf 1810635) (lf 1810635)) (lf 3162391)) (node (node (lf 10268885128) (lf 7822194192156302082076) (lf 10268885128) (lf 10268885128)) (node (lf 1441187619047702576) (lf 16510050422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942147) (lf 129753378816036) (lf 942147) (lf 942147)) (lf 3539285))) (node (node (node (lf 4630618117) (lf 1008913529116033048) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 7896161321232462676012) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 1130531063107223622) (lf 1925323) (lf 1925323)) (node (lf 7315693613) (lf 1153018272636338212) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537246853) (lf 963870381587324982) (lf 10537246853) (lf 10537246853)) (node (lf 1482805) (lf 2056219) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 140746615881736) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16510779624) (lf 140750776631366) (lf 16510779624) (lf 16510779624))) (node (node (lf 30238650343447) (lf 7822131139562495524888) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056383) (lf 1130531059751780372) (lf 2056383) (lf 2056383)) (node (lf 761941) (lf 108861583835156) (lf 761941) (lf 761941)) (lf 3178789)) (node (node (lf 990878240020267148) (lf 7896071240443822080028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630403) (lf 1044925283906158628) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 11811618864) (lf 1597603) (lf 1597603)) (lf 3375457))) (node (node (node (lf 1543577607) (lf 13087506460) (lf 1543577607) (lf 1543577607)) (node (lf 26941055082509) (lf 7896107282434980642868) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472298791052) (lf 138004279394392) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16577880275) (lf 1153018272770555942) (lf 16577880275) (lf 16577880275))) (node (node (lf 5436219407) (lf 963877535526600768) (lf 5436219407) (lf 5436219407)) (node (lf 846776247694688404) (lf 140747891343368) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653068487) (lf 134149814779916) (lf 135804653068487) (lf 135804653068487)) (lf 140204310388959)) (node (node (lf 100615985488019) (lf 7084369463003828371480) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 137998776336406) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 108861718052886) (lf 6376054815) (lf 6376054815)) (lf 3391797)) (node (node (lf 319523) (lf 7084324430306089467934) (lf 319523) (lf 319523)) (node (lf 5839069255) (lf 1130531060959739942) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 15838576696) (lf 16443613413) (lf 16443613413)) (lf 3309929))) (node (node (node (lf 11208417415) (lf 1144003926154002462) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 116560447045686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 81372987424776) (lf 1712209) (lf 1712209)) (node (lf 134705544077493) (lf 140749299974192) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161436819) (lf 13422362691) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 140754333827084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 1071933684510818316) (lf 53332287332377) (lf 53332287332377)) (lf 3416479)) (node (node (lf 48929945346069) (lf 8265105198911463276568) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341855) (lf 13154607172) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401323098192) (lf 1153029266813255702) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473729)) (node (node (lf 12148056197) (lf 9371810767442782191646) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874311) (lf 140749300785200) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 130855172161606) (lf 7986798631) (lf 7986798631)) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 8265105202209998159902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 10402594872) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 127557308317776) (lf 16577847527) (lf 16577847527))) (node (node (lf 4899020807) (lf 900814488306475052) (lf 4899020807) (lf 4899020807)) (node (lf 16040468623) (lf 123157516910646) (lf 16040468623) (lf 16040468623)) (node (lf 15101206729) (lf 1153003977105915912) (lf 15101206729) (lf 15101206729)) (node (lf 69826975162455) (lf 1153030368069730352) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 46732801155093) (lf 1008922877850550356) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 1130493675953225742) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438467608) (lf 82472901722126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178761)) (node (node (lf 48929945329673) (lf 6641539521041959993372) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564855) (lf 16846028880) (lf 1564855) (lf 1564855)) (node (lf 140752589668572) (lf 1062931982679998486) (lf 140752589668572) (lf 140752589668572)) (lf 3195205))) (node (node (node (lf 1597579) (lf 819744752580083736) (lf 1597579) (lf 1597579)) (node (lf 15637815463) (lf 8264961094718503436332) (lf 15637815463) (lf 15637815463)) (node (lf 128106595147913) (lf 1130531062973005892) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908965) (lf 134156257230956) (lf 1908965) (lf 1908965))) (node (node (lf 13624270987) (lf 1008913530995081268) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 117661166649416) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1153012773199069192) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 17180590136) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 1130493676355878932) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 7674638246268285353998) (lf 2056415) (lf 2056415)) (lf 3375389)) (node (node (lf 1302683) (lf 7379508363183486566428) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151792) (lf 747687708499165220) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876163) (lf 96768163708966) (lf 1876163) (lf 1876163)) (lf 3490135))) (node (node (node (lf 10000343173) (lf 1144003925751349272) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 9371909854331165917228) (lf 11611234443) (lf 11611234443)) (node (lf 13624713357) (lf 1130538759688732742) (lf 13624713357) (lf 13624713357)) (node (lf 1957999) (lf 8707755005684329529380) (lf 1957999) (lf 1957999))) (node (node (lf 2080497675) (lf 13087719478) (lf 2080497675) (lf 2080497675)) (node (lf 64325255864341) (lf 1130493675550572552) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 1153003977374351372) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056427) (lf 1153049061915164752) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 6715389545532692463640) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 1130538756333289492) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 135249863294996) (lf 15101304989) (lf 15101304989)) (lf 3326245)) (node (node (lf 10551816850382935736334) (lf 109961632350236) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11953940559313576148996) (lf 140748495478820) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 127555160834096) (lf 7047258181) (lf 7047258181)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 864777994370547742) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 8265105214304626065460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436399631) (lf 17181925464) (lf 5436399631) (lf 5436399631)) (node (lf 7852679221) (lf 1153035864956862502) (lf 7852679221) (lf 7852679221))) (node (node (lf 1225023080049508360) (lf 12885450816) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1098981675319459988) (lf 16845471756) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108007568553951382) (lf 9002749775282748817420) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9408965512754617893054)) (node (node (lf 118209782210711) (lf 7379562404179991855128) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 1130538756467507222) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 17181098006) (lf 17114603743) (lf 17114603743)) (lf 3178809)) (node (node (lf 1400995) (lf 7084360459103108497438) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 140748629696550) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 114362363281476) (lf 15369543845) (lf 15369543845)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 139648580960286) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 48933166948361) (lf 138004547862584) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 17181573200) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370119) (lf 819754099167117364) (lf 110511187370119) (lf 110511187370119)) (node (lf 855780697633505422) (lf 109964048269376) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14430150867) (lf 9127264264) (lf 14430150867) (lf 14430150867)) (node (lf 13798732086116386390070) (lf 1071953475720118320) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 86321931657363) (lf 1144030864524427348) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986125593821334) (lf 891797947900542990) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 91268994875406) (lf 761883) (lf 761883)) (lf 3375377)) (node (node (lf 10330573028832560988180) (lf 7895918118056491204636) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2089151) (lf 15570108443) (lf 2089151) (lf 2089151)) (node (lf 843877) (lf 96768029491236) (lf 843877) (lf 843877)) (lf 3211591))) (node (node (node (lf 1089541) (lf 878307490654584856) (lf 1089541) (lf 1089541)) (node (lf 15637717129) (lf 7896071249239915102252) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035209) (lf 1130537660042870852) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 17181868148) (lf 7315742763) (lf 7315742763))) (node (node (lf 1946263557) (lf 13087703092) (lf 1946263557) (lf 1946263557)) (node (lf 12282405043) (lf 117661971955796) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 891787498916200456) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372058511608756486326) (lf 1098986069003272260) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6641530511650192507012) (lf 17047249022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548467) (lf 1130500273425743892) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1153035863346249742) (lf 1728667) (lf 1728667)) (lf 3522845)) (node (node (lf 10478020865789331144716) (lf 7084369465202851627036) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140750441906352) (lf 90170355810340) (lf 140750441906352) (lf 140750441906352)) (node (lf 1892547) (lf 114360350015526) (lf 1892547) (lf 1892547)) (lf 3293529))) (node (node (node (lf 11074117765) (lf 878307490923020316) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 100067638165556) (lf 15771984011) (lf 15771984011)) (node (lf 15906611409) (lf 1071971070926241872) (lf 15906611409) (lf 15906611409)) (node (lf 17114718439) (lf 1098968476817227812) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480967) (lf 900825489529700416) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 1130512367248523272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 9395699724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711431637323710524) (lf 1071984262045827160) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 118207768879251) (lf 8264916047727113371672) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575925) (lf 1130493676490096662) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 8707800032884510294036) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 86441664369572064459407374) (lf 9371900838335818137628) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15369576645) (lf 1130511269750145062) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 135251742343216) (lf 7315693605) (lf 7315693605)) (lf 3228003))) (node (node (node (lf 9597689991) (lf 963859941058854942) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 139650057355316) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449698319) (lf 1130537662861443182) (lf 7449698319) (lf 7449698319)) (node (lf 13724904574675183108148) (lf 1153051258119880742) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1225023082331209736) (lf 1144021520621748288) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 34638441930775) (lf 1130512367516958732) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 792710506137124876) (lf 53332287348821) (lf 53332287348821)) (lf 17248821441)) (node (node (lf 7896026205551489900690) (lf 105563317338136) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 864795044384964764) (lf 16845668388) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587295) (lf 7305658333195195957270) (lf 17114587295) (lf 17114587295)) (lf 3391803)) (node (node (lf 55528894341157) (lf 7896026205547059920926) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 891809493645049904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 134153572876356) (lf 7986815079) (lf 7986815079)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 1892519) (lf 7822230229749414133804) (lf 1892519) (lf 1892519)) (node (lf 57729796874249) (lf 135250333057080) (lf 57729796874249) (lf 57729796874249)) (node (lf 197919140266084) (lf 16375513176) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 13490004101) (lf 900818886352863267) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176731336846) (lf 9371900858127027437632) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14430134419) (lf 9127526408) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 1153055656837546032) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525670547) (lf 14362632278) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813337) (lf 1071941932995690510) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765570287955020955674) (lf 108861181181966) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3522833)) (node (node (lf 84122707067016) (lf 6641602571436743295004) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806208975238779568176) (lf 16846258284) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942183) (lf 114360215797796) (lf 942183) (lf 942183)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 954846689523949592) (lf 4630585349) (lf 4630585349)) (node (lf 127554490237064) (lf 8265042159511796252716) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044949476249731208) (lf 1130517868967493702) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 7305703376888051138596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 900819985864613942) (lf 10537246859) (lf 10537246859)) (node (lf 16308953267) (lf 9371954913417183887446) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 8560226073697495678984) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248985321) (lf 8560226107782356140102) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230220957683957892) (lf 8264843990133075312664) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 936833944576983060) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 91269397528596) (lf 6510321749) (lf 6510321749)) (lf 3473695)) (node (node (lf 85837127663780156267462668) (lf 9371765730346996776988) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 1130512369127571492) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 130853024677926) (lf 1925283) (lf 1925283)) (lf 3490139))) (node (node (node (lf 13221798021) (lf 1008913529384468508) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298791108) (lf 140751448268880) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16577896691) (lf 7674638259462424887334) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435940877) (lf 954868679756505152) (lf 5435940877) (lf 5435940877)) (node (lf 134702859460773) (lf 1130537656016338952) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038389123694614) (lf 9395961868) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1720444884563509310) (lf 140753863868504) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100615582834823) (lf 7379508360984463310872) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074925) (lf 1130511268676403222) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 91269531746326) (lf 6510338079) (lf 6510338079)) (lf 3309867)) (node (node (lf 999903581552459918) (lf 123155772080156) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14295801989) (lf 1130517866820010022) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 13959299128) (lf 15906709733) (lf 15906709733)) (lf 3178857))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 9371810780636921724982) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920481182422974478) (lf 76974940848136) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443547861) (lf 936845484885475376) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161191059) (lf 963880284506996808) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 1130537656284774412) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348761) (lf 1153030365653811212) (lf 53332287348761) (lf 53332287348761)) (lf 3285391)) (node (node (lf 1253401) (lf 8265096191712208519192) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 16845766704) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 9076590800270807924758) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375425)) (node (node (lf 12148121765) (lf 7822284265248361283614) (lf 12148121765) (lf 12148121765)) (node (lf 57729259987013) (lf 138000521166896) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 13288276038) (lf 7449927751) (lf 7449927751)) (lf 3277175)))) (node (node (node (node (lf 1335431) (lf 711652308504789016) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 9371756731943835041836) (lf 11879637157) (lf 11879637157)) (node (lf 128106595147973) (lf 936856485035114564) (lf 128106595147973) (lf 128106595147973)) (node (lf 197919140249672) (lf 130857453863016) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1006739467) (lf 954862087988478004) (lf 1006739467) (lf 1006739467)) (node (lf 1450157) (lf 9371954901322555981888) (lf 1450157) (lf 1450157)) (node (lf 64327135158293) (lf 135249057988616) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783959) (lf 936857579513495608) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525703317) (lf 1144031961552699459) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405158271937314840) (lf 1130485979774369812) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056413) (lf 130851414065166) (lf 2056413) (lf 2056413)) (lf 3277079)) (node (node (lf 10268868744) (lf 7895981168451274506268) (lf 10268868744) (lf 10268868744)) (node (lf 1441187619047669808) (lf 16846340214) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 130852890460196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 10200834072) (lf 2483200005) (lf 2483200005)) (node (lf 3020251147) (lf 8265096202707324796972) (lf 3020251147) (lf 3020251147)) (node (lf 1663115) (lf 1130533262130511942) (lf 1663115) (lf 1663115)) (node (lf 1639370194860933164) (lf 90165859516452) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11610988677) (lf 1008913531129298998) (lf 11610988677) (lf 11610988677)) (node (lf 64324987412517) (lf 1130485978969063432) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1153051256106614792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17181884648) (lf 1153055658313941062) (lf 17181884648) (lf 17181884648))) (node (node (lf 47830836387863) (lf 8264852997332330070040) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466539) (lf 1130533258775068692) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 114359142055956) (lf 6241820701) (lf 6241820701)) (lf 3195173)) (node (node (lf 990895282651873428) (lf 8265006121918684200988) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1663171) (lf 1130533259848810532) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 107763951239216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408225))) (node (node (node (lf 2617319431) (lf 1144000075715338268) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416805) (lf 109963242962996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970471896088716) (lf 138004547862616) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16309182643) (lf 91265371144230) (lf 16309182643) (lf 16309182643))) (node (node (lf 3288440841) (lf 1008911880586788928) (lf 3288440841) (lf 3288440841)) (node (lf 1098981675319574692) (lf 140754333794312) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 122609976533143) (lf 135249326424076) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099734106334)) (node (node (lf 118208171532435) (lf 7822239225953552613400) (lf 118208171532435) (lf 118208171532435)) (node (lf 499757) (lf 1130531059885998102) (lf 499757) (lf 499757)) (node (lf 1040479) (lf 10067050518) (lf 1040479) (lf 1040479)) (lf 3424565)) (node (node (lf 352291) (lf 7895981169550786134046) (lf 352291) (lf 352291)) (node (lf 6912925767) (lf 1130533259983028262) (lf 6912925767) (lf 6912925767)) (node (lf 15906676933) (lf 16375513144) (lf 15906676933) (lf 15906676933)) (lf 3342697))) (node (node (node (lf 13355901063) (lf 1144001175226966046) (lf 13355901063) (lf 13355901063)) (node (lf 11879669927) (lf 9371900852629469298742) (lf 11879669927) (lf 11879669927)) (node (lf 6510223433) (lf 1153002877594271752) (lf 6510223433) (lf 6510223433)) (node (lf 1103514964915290292) (lf 882802289893998640) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 698139315632504846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972287513) (lf 140746884317196) (lf 48933972287513) (lf 48933972287513)) (lf 3449251)) (node (node (lf 31337759301641) (lf 117657945423896) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575607) (lf 16845930564) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 891795195497594902) (lf 141302345490641) (lf 141302345490641)) (lf 3506497)) (node (node (lf 15369412773) (lf 109961766567966) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 107762541953080) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 134153707094086) (lf 6912794663) (lf 6912794663)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p30547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34e40c18d34a05306240be8d5aa04f03cc09750258a861612811c023016e3c62810c4870a8a118280fc1bd01e63c6280ec5f10c35406e2f38206a033098c50b44af895e14d20ebc333065a15a40eb5017870e0c2280ac0f302d9404e3ba87de83e7076c01d826303e540460798134a01f04ac170500d8a4e0d2a796c1a71e5a14d2802c11720091636377858a854b0a941d6458b8b1a14642c5500b90321dce19587830ee5402617e900790261d963fd8764a00b152c1d041c1834a0702801c5690b09400624886608fd71ffc3f54fff814603427fec6db0ca13fee0f3824700593fe617982109fef0e041d24ff5803e16fa7f9c3b500da0f827f8c7430fdf1f943f74fef855e0d2a7f6c1e50c1616fa7f5cf0b0e0d31e607180e518f11cfe39f8fe98ffe1c227f3c619041e3f9678587d69fc71e343fe87069fc3007401180d09fbf30541618b448f371fec3cd4fdd80960f62401c5bf0d8a197429a46fd90061bf47edc7bf0aed3f661d983c69faf1ff43c64fd583b607ca7e9c0710135196636286589fa30ecc2e38409078d196632c85349f9f0b0c2e4803f03e93f362e3840d0c353f2e18e87490ffa1d9a7e4c0f302613f1e1c681d49f8b05542b681d89f8715bc1c886e49e230e247884dcb9b9615da7dac549079a11627d9c6c30ad61ab43714f9383460de409e81ca9f230e1436186970dd61b8a7b8c3550a7215447a3c5791b970e746dfc7c50f8e1dfa0eac1a703a936de2b386c30dda0e143724db389a60ebe37f8734827306842bb84a5036504ce099801502710eb61d7832d07590fbe03f83ee9a3b1b0c34b86e30a46198268ac5791a231b64687c80d0f79341e1508f468e4b1fec39243ef877a138430683ee8f5b0e3c373408580be018402d80df010a3ed237bc5c903e5021606f805d00be016c683808501be017c02d86f70f5a343c1438db68f5b0a141418d1e8def34446d3828d1b95021606f80e100be016c0428dc31a320a0c6d7408580be016c02c8dbf010a1bdc7d48db28def0a0c1138d1c810b36fc1de80df010a021c02f805b00b234547c98db11f22107422583e91b6a130c2e1861f0fb61bdc3d685070ae2122268ac2830c2201647cd841d1ee234526dfc0df00be01646d386111f3610747d98dbe89630e2c37044ad895a12c429a4fc18bda18727d2c00700023e927dfc54908b93ef633d86bc9f770abc1854fb980aa04d27dbcfab0ed1355e3fe87d68dcf1b0c373476b8fca1daa683cd071aae0a0c6ac4fb59a2e37041418dac9f2701647d48db3077a3ed41f7860d1f253ed602c8fa91b6613847c9cf931b713ece30883bd01be021c02c8fa907de371c2708f931b9d3ec624785349f473e8c2824faf883e3e9a58ccfad0c351c663ff8718962f2c6458b85349f5b3eac3ec47898f761e227d5c7ff0e7d3ea62118fa78c0a3e6a3a3c05305b604d237dc6fb0e8d02a60d580a89f4b171c30d8f5b07913e8e3ed8fa18fca1eb27cfc0a701a13e761de83e89f370ef41f54f998c1218441484f8f877a3e3a584cf5916113e160fc802c8e0b1cec2bc87050f911cc67c287309f2f191c14a481588ea1c0439b4797902a1e5a7cac6310ca13e4e2f78f5e9f2334546df82831b553e3e30883ea9f1b03cc0b54f8b890e1612772c5471dc93e26122829f05293e1e1b681be9f0b203c3de4f838252045c0164f818226048c01641bf8a9606fa7bfc54909713df63068f7b877a0fba7bcc3bd0c220fba7b4c1a51ed13dde1b383aa9eeb151424384589ee70d941d44f718bda3d7a3cac80f0f291c6e3f2871a8fc31fd43f04f6f8ffe1e1a7b6c7bd0f3f203c3cf4f6b8e521efa380c7010f2d1d6e402875a8f4f3bf43df47a38f8e1e9a37fc6ff0f453da62a6836703813d9e3c487bb0e893d961b28f3c9dcf15347734f638ebe1fec3954f618c521afa370c6c30dc13d7e00380010b8e0f1c7aec61b1eb71e1c3ff87d89eb3069c0d580d09eaf0a8c1d24f558ebe1fec4034f53848a0a427a8c2450c8607ec13a4f4f8b5a16cc3284f4d8b42168c3284f4b8e5a20227a4c0ab0c723cf27a3c36507493d161898f43867e0a627a0c0bd03813cfe0f381e906953cf612282789e771d243fe87849e730a7451c4f37887e14d278bc3731e2d3cd678f839a9e671de4394c8050e511c5678f83988e071c0c38a475386d2091414f81f71e62114413a46f38de61d4c1214f3183ee0da41394f2f819e075a796c0fb03a91d76402875c9e570efc1e085349e5312342694f278202198c25d4f25855e3c8e122836906953c860d0854103653c7e77e87789e3b0dac78dc11d07413c660e081bd06d604d278bc2a905f93c562a086ca9e2704940cf4f11834e054c0ea4f0f8bc60f62786c73d1e171ff43a44f0990320e643c0c7050f013c1e2af86d88f971bcc3e5859e902b1f9c40a4f05811a055c0ce4f0381e600b2780c1a703ad3bfe24784ba9dfb20144014efb8eee3be640787309def205c39cc7c70e713bd6387880d901e2032779c0ab04f13bc61d28eef865e0c2a776c36904e93bae1ce8ee9901a203c3bb4ee7834a0304772c36d03811cb6381872c9dc703ac770c729100a1c4276fc5530af106fe0d2811f037d0e860d281be873f0e84190839e9dbb068429d835303653b6e0d1855706ea072a2bec099033d15ee2be850b0af53b6618c8373073d) (ReplayFast.packedGroup 6 0x14942c2461d8c3e163c30e508ba116365a869c4b51e1d434603a8f9ca19f01d47a850cd8ade076285ac43f01512ed65da8bb70a693d161c38f449fcb3f9484d50afa136171c02087d91ede0f22855c0652145426e2e386189ddf3bbc1d350918d82195c35f508b88ce365282fca7b12ea0c5c52f5057871241562b48f00a09f1bbc1d6504d8c023e527aec5c71eba3f42823c547037941062a28588a03f170c30b400f8e36003a7a8c60507d904e629d81389e8317cc8234f2f80be410278cc40520993c5e0d2901e901f069478c48058be63f9a1e3c3b3078d1fee2f990ae8fef069c85547f580be4242229c06d08a51fa603e90b48fcf100484d472185e61c822cac0690b291f961dd90568fab01b482f47d3876a413a3e8c06d21151bde0ed86f6836706840d941c78346071a0e6c1a303991f3e2a68f4083e3076c0f841f583b607d20dac1a1036906de0d081b6835f06840d741b1834206c21e2c3b307890f2e1d983ca8f8f0c5478b41cf8346073a0e5c1a3039507260d181c88417077410543e1876a0f82106c1dd04191f161c68f2e8f770a7c7a84783881a415239dc7830e751cbe3c1872e8e2f1e0c38b476f8f8e1dba3bac7c70f891bd63ba86f48e1b1dd438646f98f761be23d7c7bb0f5d1e463dd87908f271f9c3c947138fce1c4a3afc7fb0ebd1d6640287588eaf20143ab4771901e1dc23b0c80f0ec11ee63f287f68eab1fd43aa46558fd219522cfc7d50b3d1ede3e9859e8f6b1f442cf47b38f9e167a28bc7b90a2d1ec63da85168ee31ec428b476f8f6e145a3acc7b30a2d0cae3b8832a8eaf1dbc19542438eae090a3aac75504851bd63ac8242801f1bd400746f98df2003a865c5b30c8941fe0d2907ea19318241f350c78a8e400a832c06d20c90c461de8310a0e3100c83842e7877a0b9a80dc1e320354006362900083e7173c0f94fc5834e3f12683c3811a0d3b960d28ee481ff06a407f46618d8a198236fc6c30dbd1b8e36186e28dcb1b0c37241bb834a06ea0dec1a50379070e0d281c2840f078c10346378d8e18da1f6c3bd07d90aee0f482ba89370f0424d41d3834e074a0ecc1a703b107460d381d09e2b0d8478a506f8c1a41ba7d9c38b1f653f0e3618fc2a18b0cfc19c830aa187123c2714f5b829600b2169c40d1eb508462f981dd215a084213ec2d3069509de13b833104f943062108f9aa17f01d47bd50bd8c1a3e6a1f4c3bd09860fa282ac04120a942ee01180c2a17301d46abc6091f351d262f887491aae4072792c3871e4942d607990b4a16f0af409a47518eea1d423c6c51b09c51d260ee83b50e921e3410883e105d2130c0b850b5860e05c21e3c03d078d3f9e0ee8fe6a167171430a50b18ad61eb27adc0411f9a3d6c82a4d158aaa3452857cff9215b3f9430d50ab871a0742811c54d20451e664028798a0ab0ecc2e39054a14b0ed48524f7981023de2259c0f70a6912be25984ae87930ecc1e450a983ba084283cc1dd0be641e2853c033030e022a852c4c707c1428e2f9820ea143029429a509f80f63dea84ec5c70bda186284dc5c520393ff63188ffca0271c348098618a133404c38646958d2a022a84bc7510b3e1dd43ea50958c0a0fc47cd509380f63ffa837c3bd00fe13841f6503d80d240f23ffc54909751f3630283eb877a01d41f5472180be17f4837400b8bea18ac34987f30ff21ffc3ba87cd0e42167c0058148a1230bcc7e58ff8a07701840bc80f105f2133481d90648edb203c3b6832aa11f189c2df420f83ba083a229c4c708a542363ba872088a70ed42ff845321170bc48325089808e026a843c629013542161de8605084e0faa837cff90ca61a4c837875089831a9c18744bd897a146c260507780da41da841c36504e5420635384e887b30eec1ec445388a60f8283fc54b037941f6295852509c51ff61bf8309065e0e9238ec7fd0e3941ee17a86928b2b16542c7907985e2084283bd06308a63fe60ee8ff8a0eb18ac31f505f876a0be4827906508a7417c3c8444788a6111c29a50738d2e16fa838c06120c541be3ba87f8a0db1ffc3e6859e8fe31ff43f8400380060522835c1dd00be3fe62fe8ff8a0d30ecc01b83c89fd31ca43994787849a0d2a34acfe90f0d1a4634a85970d21419e01b8fdca0cb07742ff8210a0c70ed42fd84c507c141861c8856f03a91f7e3ef8750a07f3f2c81f505f8f761d3a82ec5c30c35416e7eb87d69fbb0ecc2e884a1079113ae1de84211fb913a6274852309d53e3e0408f8ea0b3123c27350578cae178c2df505589460f22787c3bb1e1d414e02e81490006022a828c2f9207d1f7e3ba87df0c2d413e2fd84cd07c1413680e806120971f74824c08b0e171eec38543118c1a01d41f6430f861e0cdc1884fcf83b63f3a81fc1dd207d411e0ee82f304223f9430e5045802a00440b55043802205b2820c1dd041e3fac045503f8be601a410843e7877a0f9a81ec1dd01e205ec1788211207705243a6871f8fca1c7a173c07b07d504b60fe812d05c70b9c19782e2a073068c2aa837d0dae3bdc0e550378aca161281ac1550ada139a819c11f0a9612ea818c487204940be2cf868d0f9a1ffc3f9502d8a3e14641c586e2a05705cc69c81871bb105ce0c2818b1a8105be0b9801d02dd12c635084b0993b31f464e82c9191140a68148d411bb205ec6af5029a052)) (q (ReplayFast.packedGroup 6 0x181c7fe52b580aa409a959c06107c14ac616d8136a55f0eec1de8432a55b17bc30d52ab80c24aa60c5808aa54f0b14179888ea54b2fbc2328bf2a547103c5fa52a19eb22bfa94fcfad03e54a765c183f717214a6e1fb901c97a32c3c1468bd0986b4a6c61a841518714a6e1ff840318954a6633982e0a52f06145d7524f8aae493a94ac1e505214a4e880873ca5233d64947c34506760a3a946c37507354a2e87f873ca51304fc0e4528787820ef427252858bbe177425b52838ada1a9c0b384e6a5030dcc17d839b24ff1d943bd46358d8e18d429a527d83ce0794147527b8a96029c0518535066a070293cc53b236149de0af8165005949d62aa81a10a761d62939c48f097149c616d9246a4df0eec1df8456a4db0e242b6816703a949ae29d924aa4d30e240a981d0a4cf15b40aa81d2a4cb11d4931c7010f4949862b6815503a9497e29d924b1ed615da92ec4830aa6496e29d924b1ed615e292cc0cb09060734398857aa4af03ac38bc7170f9149562f190d307b2494e05e81c2a4a314ac29284e6a49f0734926c7310aed492e1ae80b30369492624684f30951491e2f28206a48b08541195243871e0a5e34f856b0dc50a4e14b83390525490608f907ea4370dac90d523f84260c3a910c6ad244148f608f84b8a477084c8628290a47305640ce52378ace1ba491ac38f0dc948ce2a38f1ca4633ba436b5197847a465a917c3850dda484a916c66d059d48ae1c08f56a4531514900522787020d9c912c6ef0751488e2a386ed243947e68fc8806a443056c186521f86fa158c36c521d8ace161a90dc11d0375486635786bea39304048e4500ba0161b5a90bc0f7242b197424d521386c60ea27cbc0c51f2d48461c083a8a41f1a84371520d86ce3292905c543233948261098290a40f1bac1d6520586620cb4197821305221b6c185520386ce0ea2900c5670dd2161a8ffc66d1ea947f62f286bca3f715942c451f98f3612a28fbc21b202d47d61bb86d6a3e70d6c33686ca8f471e8c26951f1851a0c3a8f7c1f705b947b615782e0a3d7149422e51e98bbe0f628f3c7150d954796340813b061d086610c8308a3c73c7c36651e1897614ac22e5007a00e1b5a8efc125097547762a38ee50742013405a810f00593d561ad8f550d95476e17e91d98eca1cd28ebc5670b09475624980fe8f3b1cbc3ce51d3811a06727b9c3850dd63dca8e8c3610a82473e31c86cca39b07dc16f51cb891e13928e4c66305c1187e30f845ca38f049417051c5870a470e37583aaa1db181c87651c186fe0e928dfc5691e2146f61be86d723773bdc0e651b98c1a0f9a8dbc63904f146d640686d6a36715840a383dd102a073a8d8c10303653d567aa82cea35f0cfc13a51ad891e12da8d5c0ab04ed46a609583a0a34f1dbc40b51a587020a528d1c55f07ba1a2c278848d099d468634586d6a33f1bbc8cc519d8aca161a8cdc109036d46662a18586a32f082414847a38f46205a8cac60d07d5464e34086d6a2f7014c8bd519182761a04186518f84260a3a8c6c70108e9462e2a381c09adf01fc7ce4ca586fe0ea2642c7130e6d320e6b78c8500da01ac6414c859ade32940348c849adf017402f80611add462602f84030bfe022c7f183e0a30f175489d5185832a4052867c427219d460e8a382c51f6d3f7602191471ece3f72781c0771e0546062ff820ea2ff03d415d517d8fba42ca8bdc0f7025d45e62b681d4810b021404551778ace1b8a8bac07b1aad1a5601b818b0d2a3f7286ec4a721b945ce01b8f18a2e317cc30d516f8be63f328b6c4c307cd45ae1d1834aa2af179c8ab51698e7e07d285bc5d5216d459e2b68f008cb7196c15d5165809a0eec25a802d016e04da8b1c7a1099d45862e4901ca2bf137c7bd515d8b9244ea871c70b21c5456e3bc839aa2b300dc045515780ae0f628aac4410a69454e0bc808aa2a3171c7ec50d380aa434a8a7c5d3227545360408faea28f0b148a3514b80fe3e9a8a4c5d51fb1108e3028422a28f174c0fa5145887a18da8a1c2af061945060fa8fb79f6e0c7289fc5f9041d108e21182e6a27b0ff430c513b807609747ea513980820b0c0fa513780d20bc4854512d80860fdc89681f4a22b44543ec5135855e0e1c18651338a32139a898c3691e7944be0a780fea25b3eac3ec901ca257184486051298a461612893c0430baa4494161878b0df607d218fc76b063d449625183c8a2470b0c7e78fb7063d44862f99108a23f17547ea8f6707912c6658c86f6a23b3f3c88dc5c9163144667e791179f561f6430b51159f5607d2889c0752109444617890e0a21f0474886c36b221715341d0510980861724883c619220b1f647b78fd8a207172430d50b780860f240fa849d216d3f962f98fe488c3017c853445b88b6147423051018bfe01b487fcf0b041d429603590a4874f0dfc1d350fd8aee1d643df50fb856e400287cc24d0b7d43de35a858aa1eb0e0c1d550f38cf612da878c4b7026943be1c5834a9b3f367c68650ed9e9e1aba845c7291db9367e8458d9f1a1941e603490789b3f01d46cb84691ef618246cf50eb8ee21c9a874c6091ef53f967f290aa92c3060c17a84c912c1439e1c8856f1e0143961748210a1c71f7430e50e18b8e084286fc11901fd43762e883c8a1b70d9c1d050d98a9a06f286bc54921ab12e429584588c3f) (ReplayFast.packedGroup 6 0x174c58251f3871648828efc48f247947362ae9288a37b158c8de51b186b246c2042c031010944961b491cc88c31064230511f8086447a020c04122490196032820e8487077c12146f583be1bd2379c1df0de51d560ef8754a2730a7c89c50a38ac6428a7fac37b1fe92f461b08bd0a293010c8a4518180da46028e4c53d23e5419e2079066a1bb010486e515f8c12457a8c2c071230946a62a591a88fa701ac3e951af870641523e7c1a50f9d1f160d387c4a3430d9c0df42718bc209c280dc057203545461be8ef9101a45428c7c38324c145462b190a303961a0409d84e6a2730e3c32782171ea543362b48586a16f0e840e080a31f0542be09481c2a01f0abc80750a386fa1b5a84ac3610a821ca477e81b323923c52839c53d020a0d840d950498426405a7fac55b23413d9e2b3838b0dc53d761a8829d072d3d662a692549e7714fc9254db38ac63be440681cb05ea1b5a687c5550aed316e33d84ba989f0e24157815318971a841864af38aa214ec2bb4af195e62bc429a4c359b66072a615c1cd190a03b204fc36b037d003e04f8039001d30962ae813f0395307e2bb8d0f0dad306e2778f28980b0e1c8c74bfb8ade0e443714bf58a32148c5f9c67b23bd2fbe0a9838906112fb619f832f17d707dc13a4bd586d207dc8d791cc97a315040da4bc18d3a41ca5dec391219909c60278271040d2eae01b85c71e3217c42e3901d006e1f643eb8f6f1fae0f2427992b2972b1564246926509a12e4601a85c91e31043625282c902192d2602f90a296833dbc7d590b6966f10b43e64b2d80e203cc0ca8170962f18c4586c6090ca12c1616481f4960300447cd4aff8ae21bc2561c6510d3e46e2039c2f10421016e02d807315851bee5be8b8b07ea2e0a039cb0d172a06a40d580732592114422a8aff03ca00b41de82290df52bfe03992908df72e540d581a501860944582929d15fe2c045de8c250baa1bea039c07300de4a3a588c13d16912c36008804525912c160d281ab04e2030a580c1a50356030c1288b050b8e1bec7ac8b00960b3d6458246fb80861bea57fcbab17da010c57f4b05983e03745864b019b2e03745824533808617547ea405b972a016c2998c1b089630d202dc53300b62e0a299cb011eb20cec1de853325aa4b6a580c3bd0a660d1419d92d517e5016e5818b9516022e54581845100b62c0c1ed92bd162e069c587c0791ffd016e5818b75172a016c2eb86310c8a11441388b0f172a1144596828d01ca2c42596cb9508a201840728bd525be460479d9148961f03946cb4b0b80423fd257fcb95034a06ac061825104e22eac2ea86fb9fb23d9c7ea453380224b24028853317da4a8c00892c9009a14cc596804f175601445f68beb224e2fd2299c0112592013c028802f0a661bec59b8b91161e01845858aff16822f445e04b41a56e30aa57fc011259201345a0847115fd2f46584818520921d12587c0d9161d2e4600892c9034e3ffa59bc0112592014460d46fb80b600449648b950bae18c405f86448a67016c0088fa90a660044964804f009a014407286fa9613175489c46fb983e2cdc6cb8c05224e312a299c011212a016e5ca8b0300b6115495d805b16062e5422a8c5a80b72e44041805b077a2f445818b090df6016c1a2833b0a662fbc5f9c07b051d2fbe29992909627017c40245339612016c1de8b0301024b540268b7501b24a845f983bd25aa013c04085c701b214cc5fd85ed0fb21f748578fab0e16128c5f7808b1eb22c4a5f9c28d189e2fcc588c0d91621313e2288b9497f74274299c5330a52148429792c297df4a5c08381f496132fbc00880e501b62c225f7cbef16062e540d281ab01ca030c7ae8f6725492fbe02d83bd01062f4601792d50471016e5818b9517f62fbc02d8b01806e11545be46fba5be2e5202dcb95034a06ac02d80e508a2030c580825104e21e2c37d8d969603454496f405b972a0044026805b1ede454407292de80b7016c0d481a70e121e3c04580d902ee2e0c2f883e109863d640b68aff02f22c0202dc06100be016c5e84bef989e2fba952c45108aa2fcc7e88bec9ebb2e5412882710dee2eaa627cb9525ba2e540d281ab189e1144061845517e609441388bed1fa22eac3c586fb8df61bda627c05117da17c45ca84511eba2fca5fdcb03172a313c5fd84512549313e5ca80e525c6114462752e3972a4b7c01b909d25c31f647b79150a5bf114422a8c1ea5bb00dc22a8beca5b70d141474c5b98b6309296cc5ab0c89304617c84c915052c2e5858c109883056c0cc4b0b88e22c2a58bcb17188211c462752d78a5214842c252b1896a4ac296ac1a903560794040802ca5a7158c0e652d18a820d8436652cf9df60e6a620c46908ce310258bc5330a5214842978b11162e119458752cda1324172007c00f02194b2e2018452a3130604263918896074b245ba8ae501aa037c581806f15854b265ba8ae501aa4b2a8c3c0430baa4b248c352cb9eb22c0a5e0cbc108e22c1294ed29d16f94b267b38fd8a237446c8ae52c7884245d2962c1a903560eec025802ca5873d6458b52c184e6191295fc58f041d316e2078c5aa57b0d1419d8290a4e3175c3224c3980a649c2610c4c51235306e60d83f9081e30e260dcc1b0806308295dc4190822308295cc5c9222e457295bc47116192c4e02d8b129ffb))) (q (q (ReplayFast.packedGroup 6 0x2cc66653739fd24bfa9b8c1fd05b94dbe0f582dea6cb0e3c2b78f2b0b7e4c0c3278298989f014425c499180de01dc0cb411da21e047497e835526ca0abc627837713220e729b6c727141a4dae77c9358989f4d9408e92fd26d228346278abaa6d30d549b3c37526bd4d9608e92fd06aa2a1c1b9935507394d8e9788818a6c30a749afc39d26bb1ddc9adcef925fd4d661ba92fea697428c8c9cef7039526461c387770ef23be44068729232626442b19191a14646440e551938eee20348c953438a3614ac22f531b8e520a7478dc7790739272e0f49324823b0da41aa89cb26360474491892703ee4d0c78d82dd141a0abc99f8a86a6870da414f9342a63709141aa931b13960ddc05089d6a67f0ddc99f4f1b86d20e3490d8f1b016a02ec28c851f0f8a4cf40164f97a43e3e5c9694b7596ee2dd28c9c38702a60c342af91929397272c55d534997462e9479249cb86d2272c08e934e939709141aa89cb26370a6c94789d71e6218e494cc54101561b348f5cf4b17a1272e4e5837523d6313c50651eb86e62a1a4e5c355073a1de44e589d722633bf4394854117a21b3405586392261272e1aa839d0ef23bf439482bd03864d2c34ec35513960da49a482e105c607a4159826904d61a74327864d26351a7612292e523d61a7494c51eb8f5a122428c91ea81430d54050839c96eb2dd479242498d8e09241a5535786d2080c33c82de8e071c0c076533f9002202c6d992f09eb7040479047e382a23d6a050c54106d209443bc933f0e523bf45e88f150d9a02842e587e2a68707dc9a153558ef21ca49a853538c4e08d29a8ca49256e275a9a7c0c103754a661b4934925322faa9a6c48115514d2e0808f2113ad4a661599298a693080c33c82e2a68f15840a3851588ea0f7428a84d69323278495b8990a68b052c8ea447589020f7423a534385ba0b8c5f686630c721b22819c48f20653efe0558fbea683150436647e38c5e1bd43f1863ea67f1de43bb81a1212a0a9c3b6533d83520ac4791533b8a820d8499b81b2a607033c9815339840204841715253824e494a99bcf4b1e294cd62b78f10a6670454093802ca6533ccc1ce53018a924c02955cefb073918de77d81cc8bd3009c06843418cc619ec365853d1561070e9558abb14da070c994834103861a8435a86b10bd218da998c33f06620d1487c532f92fa051c49f532d867e0cc416f5303819a00b22f4d2fd06aa292454383cf06e60e743bc87291dfa4adc981853d0d9a18e40ff85e88c6f1a8434b869d06821ac40e18636a5c710d422584328c6f4bf41aa8a4917d62a1c126843d06e618dc1ce86390ef24c6477e92e326054ca697e838f06aa1eb497d854f26524bce15785a384260c2a1a0c1c3124e0d042d485a325e54b8e29e86cc86830e3c370869d09623f0c91a83412622153c292835514922fac971824d0c6e1ccc77c86391dfa1ddc7ae8d1d17ea4a945588663265714f4367532785661982955cabb14da4aac36d9327263f189498f5327957629b4955864d0c9e2fac33986db264318a435e52ab871e0d04326864f17d6189433c86c0944f289c18c894e9a3b260418c8a8697d7249c49185be86830acc3398d1c83872fac99581c30c86190489c834083874aac1aa932b264e091497286c3071e070c94783410c421a743d685291e4a4c441ce87791dfa1af44e5c6630cf61b2c78a853d13950d06493838f0d864c843d686b106d20e3c361931d17820d040f182dea64314a49905327848a4b941b4838f0d86069c97d8f3f264d4cae1b4838f0d8648d437085291e7e249c99586410c862f02995d235124e0da41c786c30a523cfc370824525ca4cac5e050b18d3e42c2995c5a30b52169c979c67925e54ca6988839d0eee3be4971d2e314194c9e4938bc0a64b0ac40164beb871e1b0c327864d17d618e43219321053e016a5f5c29f17d54c8e0658d1297d709141b48beaa557080c31286792555070e1228369034a15340608f2304f60b440e15321924e4c7298fc6790d794c761b48f231e7e0acc2df531b924e16fa96ac549079a4b5425b531986be150495b8f4b0d994c5e39492b6a35315341b591a90f9e0e843e29023262b045401647038e061dfa87ccf3f21f20d2a989c0cb13e14c461ba837313e14c3e799839ea61b038466652a3828e071a172d2a305c94c2e1a58f3f049216fa984d2cf1f254c1e77d8396a60b19742df50bf80de2ef221bc437217e10c2981c9d7257a2ac2980c3cd08ad4bfe065856103994bf614e8a48a51f0da414d81f7251d4bee2b783910dcd4be609581c2a5ef193c2df50b78a9642da97ac24922894bce36086bb0c4a2f02978c78107354bbe78a81010cc612f2976cf0d21514bae2ae81cca5d30dd40e652e786da030413c52e58c9a4512971c0cb03994b7e09d8198a5bb0dac8d452db828e15740e552d58a56115a961c12509794af609592a8a57707fc11d52b78a82492a955c3cf0bd14aa61e684bca54b18a4360421d8b7e1a6c10e830aa5470cfc13d52a185a209ea94bc24504f51a6e34d86a50b7d4a461b583a0a51f091413a51b386f246ca5d5c3f71755043601f810ca4f7069493d52598aa64962944c05f2551499620192aaa25b1754896513d8be244f292ac4091fc948f620690e0a047004c811500f8cf6403a60dc551183548862e292ac960b) (ReplayFast.packedGroup 6 0x6841af8a8713022aec154837b1db236f4129832aa7a30df497f53cb84360a3a13fc27f21894efe35084b1051a0c2a9b8cef9101a464419f8f96a6ab09147a488110e663e5a9a8c6630d7549fe3948efd1e420b1c78a47c7a4fe1f1a916c10924594bde33b867113c1253e2a0894ea4ff49fc1cb52db85923c52969c3590a7e04240d94341947e2a4c1a092b6a3ff150408491fea3b31de48dac37307353d261b085410e523bf47a44f9786fa3e5a4a7d1b1256e253a822c37925b53d265e88f490d993d8e16080ab0c721db411e82789ebb180c3574ed986b64adc0818db38e561d7c16542fd828e157417e91d903952dde7b182ce961f04745364a9f8cee16fa367c54106c21b3c5e84a3787820eec25b4a31809e013416e4a27889a374a4f8c9f912da04f453949e18c9a4bda4c1c011026125de170805305bd24fe147829527823fb249bc295161e0a42348c56306fa072a132c37d25a5070e2a4845f0a5612fa08ec2650d220af449f811d25fa24dc36890e713e2070c2448977269a370a4bbc38d05064e7a49bc691127e04741578265043249b41c681a70de22e941099049061605743408a49153a24dc1b593711e7e0d2c1258927005924de97e8abb156a24dc1bb855b23690a061ee8df6823b24fc132838d034e260c361856f21ce1f140ea811d27a227841b5897705020a1c1a590b1056205c24f8c93f1539278649f811d0d224bf454e8981150e4d5476c4983927e1bc46f1811d13e125de49f89831b7a0a744bb498386d609941c681a712ee0a745bb8f3f13060c6445f9290930720f4948497791c2237c948493f86c609941c68f568a172a1c55d8ab51fea20349a8426584ca0e1c2858213273d142e55d8265070e084c285493786be1c9c3bb92b726de26fa285d3bf14190d067998f5c84cb2a1c506893725ba0dac0d289e106be1a444c192fd279624fc1c786c303460de454e839d0eee1de477c8efd068215340e083a10156099411e834b05a234746c882590d9a142c29e8f9312ed27c668e8a9c926f27844c193cb126e28324f0d3cb130624fc3688691057a28c40e189e0926f0de49f387331df21ca43bb92b7126e26fc18c8f5c93c3289c4a789e1146e04f46478d5b208a3f4a4c1d213127f4f2ca03898313e227e449f83192715260ea0393cb0de2378c5438691144e4bf46d98a9f0632260a6d9c37906be36cc3bb936f15394a661cd8efb2531501e1b1922aa797443c34893caa7b34bf49ec5405850a12c2a01c24b016e42d2364c2590d914f2e5068a8714924f2c4eb4a37946e253a97ed2fd153950060a0813d140d4ffe32380c505254ff624793fb879a3dfa9fcc6f11cf908162ee8644824f049c10282e2a7ef01f414953f5a6c61b6294ac1e7252946ee90f837d0ac646ea93ec0d124f94fce0378ffea7e3178432253ef855e19e4339821c8f0f1b1c3c353ed891e4fae2a483cd096d4f2e9e592b6a7d3058c0ae802ca7cf0de497f42f786f6158c85182f703953ec62a48fb0a4a715341b59252a7cb125c29a537186d6049c9b84a27944e28c29f1c35107394f8639a93158e4a063a948d2dd06d606942a6910f0f9e408c98a9290a7bf078c0f482de825719ec2a5812aa323158c1be8ef9101a4642907c38b241d4f7616e85e505c108661c4821884cb1d6c1328756986b15742798c34825704ac77f53db808e04c29b7c37707390996153936f04c9484e1c286eb24253c7e78f839ca7b31bc46e853d79e3e3c529eac54908ad28de0448a36a7a715b40b381d8a7a31a4452453518e4e4d4299bd337256d1b3e39786cea79f3ccc1cd53cd848a0a7c13a53cb86f24dca9e4cee101dd4f0e29f93c2a78f0de461553c58a7e0d4c9e1c1050365047608e8a9ca78316bc2da865087530e0c1d453bf8ac60df4157830b276e4d2e340813b26954ef629280b501514eee1b08f20a64f125434c8673264d30d62468c34a3270df42b19193243d4ee66dd82f31bc51a463488d0715394e4e1be9392a2630d8489853b7855e0c2285fc071217d4e8e05593a28d9f202c36753b583aa01dc78053b390024ec64068ff4a75f148c0ea53ad8e522f429d5c04501354ea6041819aa74f15741be8ff5028e464a9d2c2d106954e8e3968bd0a74305fc65e539f855e4e76350830aa73701c40b85393848a0a3c7a980c50c8e4e4c969539987060e929cbc3f10c354e5602382e2a7273bdc90f53918492087210cc16304311a461c98690a71f1a845fd538d894a1b2a9c5c6f11bc51a461228691053e03047984f23871a3c8a9c3c6471e0d3ca62798f28a70304f417e52f98a964be294cc5631f254a3e24080ec8d231a4414d928f13ae0914798863906aa4a629bec2af26ae3c94362937ca3c30dcc18c839a8d231a4436886f11eb70a7c6e84b7582024e024d9c54923c11a4655d86c3071e1a441578f2516ea14a435087ad0d3b0a1418546918d860e3c99e811d0d224c449c387790d3a26cc14f8dbc8d3b0d5477e872922620d4c15e81c31eb61a72348c38f0ade1f140ea8f0102e2130c858869f051a0a1c6e78da71b7a0bcc34885fd0ff21d441065389856203cc16e5387873e0e741a989b3926e0c644d9538586aa1b2a9c1c6ad0dcd4e0605581aea6ff157c36b537d855e3c941c386c704394dee0aa8198a6f319ec09282e2a6ef19e40ff82e2a6eb)) (q (ReplayFast.packedGroup 6 0x1a84470d311023a29b45068ab5150e4bfc1548315028e476a0e3c9bf023a29541ac941d13f2237c470838f038e1b8c37085230a322a3453993e70e661ca49698f2115264a6608092f709752a3614f838f048a084c602830b061e0cbc15b807713c23ffc0fd8272838f1a044fc85610a82047452a8359052e1a8454c8a73038e41140a387330e6e1cd439487010dfe3c8428a81010afa2a32940c1fb26a52fee129850b1f862fec491892725014a4e1098beea503193414f8bc103f6189c873828d046948663ff852b2075029e053903aa2f336448add2db1e411f1e18a87c6a077152422f903b08b93d8e3bc8efd0e521ddc0d08bd11e423c547b1934096ef0d645bb92d293e31a7c82c41c793f229cc1bc89f112da071c7f491b08dcf1a84373503b879a12227c4c63904ed36ce1ac81031b6646c27a7c0bf04e5142e2858aba9d93197c24b82ba9d3f3be49e8450b84a650f4285811d1d3e29b2763c37d26b93a7e74f8a9d28220ddc1a7839b262a1dda74fccf914193a2e18a935d073538961be92989a5f0adc1854cf9853e084c1c39392859b0aa41664b17853e084c1c38f52917f0ddc9fa4661884a026a24cc4990cc11f5615488be8caf1224707450b84a60a7ca1e87d5065e0e341228b1703f233e432b8f89051e085c1118f4f0a15195e129943d0faa0cbc58b81f919f234bc543865704a60a7c7e281f9071a3d4c9e08f4f150e03343788dbb1bc64ee41788e311ace181c93b86ae8caf1bc414f811d0442389432b8489269a3a7a32bc22104464a9435f92af0cae45e2712d40d27f133e614f8fc5071a09141098c0520923d4c9e0815d26052c5e129943d0faa34bc14f838d048a09dc81d8253287a1f5414f8d2f04ee1bc41c68cf91ea618c458b86510c4637446dd8ce11b4a3894701929322b933e6129829f051a3a2c08e8cf928593a2e314822909124d348ad4cf984760264244934d1f1e365c7458cf91d723b2476385f7257134be197826f250234ba7e2c38d0b6216dc32892949a5f1bc41c6829f048a4e447c4828f042e3d3c697850b8de2142c7e292189a5f18a41148489269a34bc74580d919714e4605586f1053e2a1c062811d272218a4244934d1d465036a068a6ca72308ec08e8083285a0264244934d1d46039c3888a6d0922275a940c29f042608645f79445046a421e8438232a2f307ec0f19446a2b73a2c74fccf901be32e245fc31525011f56129943d053e04749c888bf0faa094c122829f1e7a0e3474f903b9f120a3c31882170ca13a7e1298245053e09cc79e8245034e0e340f181f92606510437881fb053e511c3208f53289616fa3eac253287a4e443ea48bf90ae229c47088bf06b20ddc7a4831522b524fe1ee8e9e8fab248c493838d034e094c14f82450f7602fc05c87d51f120a3c7a78215127e00b43c380f903a11f561298245053e02fc3dd86f1071a069c9819441288e3d4ca2480f901ea40ec3188b1708aa194431186071c4a38c46dd8d671c0637cc1fb87d4a0770e34129829f1ea6033c37893cd28961bc48bc8f7b0d5e1afc314822f09124d3465c8d511cce3b3475c903b1b09512e31186070d7d51261c681a7174a0d2aa23c245042e0a342df86412289510636282b906954e461c6829f048a04741098c051ea60334323944727223cf4139863103c607ec0fc9440a88f229c470855f06ee1b64a198856a7230a7c1228c05019e03341c682131ea6069ca2287bb27823d3ca219390a88b07e40228232a88716c42db8650a72300b415a9390a8831a6c9f4923e9f2f3be44068f96a87f19b429e81071ea950f66838252a877191c3694eef9e423c540808eeea8734b4c7a591c8a8670d84a19543786364f3c8d8543583f2024c11d543390222064a18c49125e150be0f181e5046950b66f1917ba2f629b25bbc10916ed50ae0fc80bf04ed50a60a09008a84f0ad4186542595763fd455a541b9df22034132921f018a506aa11c403284317fc797541f9bae382c1628d968ffb08d43fe8238a83b032c4fc51cd81964732a0dc647053145ee8bd8a9ca8333f0c14390e6a7070e2c9c154178c0a16faa0ac32f06194f4e1c493d2a827014c11b425384a6275aa07c38b0d424db637586e284a7094c5244eef8cc63bfa129c2531dde4db495b4eef84a63bbc95b8727262b3be493fca0d27ce2a1a777d27f153a0e2c35086eb04260a8c777527f84a64adc3938a0d153a0a8c1c393711575481e98a872a929f0c5c18d8a7289230d8493f4341856a4122129c25313ae2c3c4a7940f06c2068497e811d06de069c90386c307222a745438373073e0aa43bb877923fe1db43948efd068208f47908f150a920d2c08086630976124c24882baa8230c54543540f950e503618a8a9ca817069c36183910ade439c7e1829703aa4ed40b880f905160d2a4a7c94f02a6481ca04c6a1247d481e1b092fd15762a749b787790e524adc524494fa5fa2a74587894f0e521de41cf917b86362602285cb0f13022a7418d8de284a7094c76c89d7161e292408e93370cc619b455885490546084c2858ef10d6a08d480d84bd22f612da778c21305460e0c77847fd8092491a285c1530ff9094e5248b0f0546481c129918f0a15094e12989d6a0130dec34590091fe93b6615183ac84a7094c4c08317150d0cae32386810da5094e15192b70e5a) (ReplayFast.packedGroup 6 0x4d5454584fd12cd4d5628084fb12d14c961a99324a6a706a4a20534f8d4e138a688c5551a2215da551c4f70a0213f4551534da1a60b729a5c35f0d954d061ae81b4a65f056c8405325a79e06d27b0c1111ec14c562aa85570aa2282a7edc5571fb54c4e1ba8c24a61b01f480a4ef3a12a2f4419f8ef2a617006c00880c29ab335642bc52fd8c2216fa97cc5570e4e1ca477c80dd8f7e073406e8578a4ff254c2808a3aa49b15547a3520fa0de074a902c337065a0b7a86fc1e321bd477e1bb8d149fef0d8c7fb51c586d64be2158c4930561457e2498174a25f02240c842e5817e0b9422d50f5a6660e82877c3530369437e0f38274a18b0d549b74f61892e3d82816c5d907b1401e80382fe9523273c27e893a92d725ac4b484f7152125ae27e84ef12d533561bb8b0e8f4f1e9c36542e580ae0b9260fc555183d323666a8c8ca0030dac4e582e105be078c9994fb38a9a115a7c4c1e303ca08da7bbc1250af93a260f18e888e0b155c38281c885630ac486f4f61856244ba7acc557249a072278fc375073919f633e82de9d834bec1c8906f03a93ad61b4930a9d1307941194cb59d6a3b042028cb49caf36441318ddc9ab31cc40e54d2d8aae49340e54d298d860abc8774d2780d201ca172c36900a201541724cd59a4e335406f8c949a4f038c0728c76991b370c9868c8c99df01dc03c93b697f70dac0d28f3f264a0d2a587c3551e3e4e1254fccef04c638e2546c55706ea29ce2bc87310399253e2808089090a106a381c703073d23869698fe92089215e00e8011026d20f63388a9e8eb73e040cf42b786c21ca477e8bd1268202ac7c441c782ae086c18741bb823a1d6c36182b7107a0e3c0e381a525fa0db4122834b054e06ec42b829b14da2a7493f9001069e1ccc3ae920490af0adc14d81bb038e1d6c1c58f7714e64bf23fec37910ad1ae62a591de856f1d6c47081c70d7223e415b86e11ec206ec5fd8489269a4c4ca0e8e77062a2c3a370c213218a301215bc11d0eb60e3c47086e10d7206ec146894f056e1afc3148489269a3a2473b8e5705e62a1a15bc38f0dc20a345468a73277e0c3c15b81570ffa0344313802713c1253e3ad838f11c21b8414682970d7206ec4a793bf061e0ad4692c07702d923863ad86a10d020e3c14b81c70d7223e40dd88e0929f06ec4a78a8697f712249a68d26929f05bc4a78d5891f30d9c8e247c7a036081c2f084568d731d6c1c787c70dc20a1c14286b903762a1c9a78f6109124d3447c47c7823a1d6c1c782970d7220f40dd86810f8e2a1a52ac03528451f1e52a87c691f334b447c8d2894ab28340a38ab491f30bcc69246b98eb61a8491f84b1241e071c0dd8fb3205a0e2c142939f061603e40f4832f056e1ae40ab915f074206fc8c286bf0d7618a43138f5909124d344f08de71bea32541fc88f88d73193c326816d074200840088b0b026a189c97b86b8929f500499741bb838e29545fd90f50eb61b0c0e3856f1f86295449390e7051a0e440ea81a50376253c90d836b262a028c79f87e2929f4d2c4a79001038e29545fd8a9c929f295473e41bb8eb64d2c0e38a5517f6502c1b58dbd129e260208dc0bb023606ea68ec391271e0a5c0b847c7950e2a741aa87c694ab50643ad494f929e347452a47c7953a29b41b987c6a60b3cac9828534a69f032c50648e191c22a723fec7fd0d814d2e9c7875aa62b07f40498232a62350641d642fd85520de417e519b86b214fc8cd52db8bba19fa8bdc54d023645ea95cc14d06813c267848ff4a55f19ec8e3529986da4d3a940c36507020a849aa50af8a960db405d90aea4fb15b482c5211870e4dc28edc6a702d9425e1a782ce937f0cbc0e0475b9576425c3ad811d20021d6c84b81c7137e04745368a87069e46d415487790eba0474536834f23b60914902c36d01824d3c139810103d60b2a8edc39327b126fe3ad9097038e0a6c1cf87791dfa1ddc406811d06aa29b454391c9284a2ac44df892712460e342b6848f0a9a4ed40ea8f0124f63e0c93b917b817a06f284bc75b038e378c1c9811d14da45ec1a7909726de43d677392fca12f0e1c10987770ef23bf48e48ab1023e425c50682bf067e506a84bc153033107760ee909704194006a088a6c9ec70d543664f4f8d32125427148038c1a200a42bc7350eca215a5fdc36721e9215e154831727011d6e41e8a9c857f0e1c109837d0ac641249a5830a84cf1d6c3ab82bf04cd20f60e383672421142e1b383a884a70c6c98791b0838f094c285943d038e29cc54e8355137d071e08e8a6d0a16094ca1e81c71e9e2a7408e883d13ae249c873828d0db644e414f92811ec520f61c7856f03aa054c5fd801910ae20f48138103063634e25fdc38f034e1b0c14f92051e7e2fea7b1d4390c9a0d544918a8715622fac18a837325ee0e6c800832f1ec53d3e54e8355053e15bc1c78b171ea6082458781d502761f545434f2183f23d3a5fdc29f071e084c58b86a10616481415b87bb13c1071e129850b287a2fec0e34e8b862a4c1a546c025003e49f2539c29f071e09141098c05162e1a84185830f03d201dc2f48a8c93f3191c58b49bfa62204745368a0d1d162a1a0e3c1c706aa0e3c08e89bf0dc61b8453689d71246249c50685230a322a341ba92ff150e1ccc15483150e5247fc7909299156126fe1c782970d02)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec34942d185a245fa1f3c105240e4f0a1e5c3750aae3d1a18fc0cb09062a32155c7790efe1ca477e877502723c52105c38526d900262b4838303a9000e35a8003001208a46dd40098d6a002417f840b2882000c10582ab044e39b42078ca685ff5104a238cb285571ad400480032882102c10584231942103ca248eaa8417398c6558ea9044e108c74080d91a55000e35a80091be61ad4359941d0012000c10583f1081e0fd4155906f19663afc11785d109424edc02191470e8a1e241e542ab8d6a1acca0e80090006082c20782ff055608bc65042ff8d6a1acca0e80090006082c1fa840f1d7e3b2c7d48cc085571ad4359941d0012000c10583f509420bfc9db8d81058a0aaa17fc6b50d6650740048003041612842e8840f05fe010c162914705561cf43a18d851e161fbc211866f1a16165c03242ff8d6a0fc430183eb1945082e1f88eb11dae3b141059441197a3af401b93bf20de108c6c58eab05e2512c8c1822d1ca5082e1178e530086451c39e8f0b041641bc8c08ebc8417451c39e8f0b1b1600e617880690415000e1f8847d0816506c1178229219e41bc261803900063ac476b8e531b16010c1788069228e1cf4785820a8007101c7598e451d3a35f43b382f100d2060c38e8003230500e673184071cd9002635a800900720c7c17f8e6c863f0c7c1fd83e7197208a473243e7966e10548a68ca6863f399c17fc229229a32e201cc0090d6a00e470742ab83060e5201cc6b51c361ad401c83fb1c0500e600486b30d6a1264155803918ae31945e38415045e2b7201cc6b50d66002401c849905560fc4837831f283a189c3018b3707ce32f4729817f03c6455c24e8395058e0bfc6a943e78d6a1acc004803909320aac1f8906f063e507431386030306137420a8d9703c6455c24e8395058e354417fc3e707760bfa26ec039166e1ad4359800909320aac1f8906f063e0eeca0e86270c06328c0f19157093a0e541638c7f07ce0bfe34c84dd05fe16fa1cac2f1063a1d9c1ca8f0b0b29126676b8ecb082a2cdc66042aba83a1ad400483f120de0c7c1788627058a174c59b82ab07b212741ca831d03064e821cac7690ece1fac785940c863f36146c58415166e321a17fc43d095d0aae0178055289a460a01cc00907760fc4a0e86270d66180c35a83350d8a1b1c6338c7518b216fc20a83fb03c607949ef8adf18922f245f490cf20de0b143538b6b05e2223a004c3bb07e2189c3018009084600e419e86c5068e1b1c56185bf03ca0a6201cc2ab0012108c1f8906f089a507435986b5007231cc5b48c651636060c8a68be705fe2b74118807525910bfe178803101b2460c5fe822d178d00e61f88009007200241f8860316010aae004844d0d6a0aac8a68cea8557113435a8cff283a0fc4004906f198e060c57d86b31a062bf41788039005e015c8c18ce8807300e431386b30c060f642248441095e50a201cc4dd2371002622683f1283a189c35986b505fe012c117823108960f6424e80091a0633a46798d01058a174c12f803903e1002631383f105fe012c1ec849d089608bc11886b50d665074004831f1ce2397471a8e6f058a174c155431f85fe08bc35a831f0076369218fc2ff0d6a1acca0e831f1c5e451c39e8f0b2302380a18fc22f0d6a369217fc2ff0d6a386c2018e0285ff1ad4650410d9f964192004c44d07e208a411182271c923ae4004805507b2112c24e82ff19ee100c08642ff858a174c6548c7b197e0aae0f9825d00731d043a187e10fde19bc2cd863e801351346aa82ab05fe31fc63d80390932460c3a18009063d0bfe01a8e87228d0aae65e810d9d2a037c67f400986e61d0c3f7871b0e7a174c10486811d0e2b6c6548c7f18f60e54252810d04ba19bc00480f10556166c17f87630de61d5a743c7450e16499467bce8701be33da75cced71982100c75f4cb999723ae475e83ff1d893ae620184151d7132e665e8cb907f632caa26d44d197a062463f544d831606146a94e499946394c2018e48a837506c75c8ea9080e3af26aac2c3058a3552a25c40f2893036474a54479d52103c75e4eab9a66103c695440b881632ac65e84071971102e2058415081e3aaa205ceb108163b12a22c03523055106a208cbd07f23ac2a20c3f5080632aaa0dd41b1d620fcc762541b87b60feca0d53b7a76e394aa1ecf0d0fa150b6037809aa8533bfc1f354258d4e05aa7f9c5ff1fe5507635a8de2a8373aac1fa8eb8a8230b1412f81f09d3b3a747598e451afa398c0c182f1058a0c72a06c66f0b2e44daa05ce4b1d4a3b4402191469fe33fc40fa5401858a3aba7d4c0751f5148c61bb855b246243129fcc5450b0d3a8e2448ea28a3b14ac28e84b6a7eb15948e553d98a9212da4c1c01d13054efe1fc817f1d7a41bc6c541b183623dac2ba53b79c920fd47225393827a0de469653918a863bfa9c7c013002202543ad4fe9a7763fa40e55381855250a29b8c55506aa15e43de87bf101a3bf48fa86cb0d02198c35e51c7855e471a9aac38d0ade439c0ea814b26054d168e4866d23f14b961ac81b2839f0df40e752bd8f020e7a951c67b2579499601a9264a0470694811527986f24a8a807c1132689093612692e4960b0dac8074a8b8a86433224cc03f16090d161ac927885730ae424c4333868a016c31c833304f11d26036874892cf) (ReplayFast.packedGroup 6 0x4294604469980722b2c1168c0d0b2217cc38e8c150d3209ac82e8c0e8e3b17cc85946998a4e078c1dd851f0d8e14c41a485e71006300c61c8b33006646246044591882210146008c030c1a1da21f4c039005e2b2c5e6805f16aa01ac1168c0d20a21d3c785870b0fae0fa42c88419181116469108c1518722ccc019915287d301ac116802f181a2f345aa90511e161f5c2f9826b203e303a017c06b045a00e401785910e3a2f745af805f0bfa41ac0bf874f0e161f4c613803701160fc434c87f5057a0fa414f9247040e31a42d0916d0e410fa60088053167a0fa481e47d3845a2f740bf829f20360af43fa471d80d600bc2c886030fa62f7c2e1871d08322f6a3e9c5ef0b2241ac78587d7203e180c5cb471d8bde185c38e805f0ff51c763ee870b0fae1c745a882f502fe2bec82946038d8e180a38fc6c70d862c322c8c22d00722b4c5648abf20a23c2c3eb874d0f720bcc2f980390c2e164434984c915a1180e13593f0805f01ac1168039005e180c5698ac9157e2b642f990790c1a3c2c3b487d7159a3f345684603877a1b1c29883490a4e147c0f1860317ba2d445f2805d02fe183440187690bca2f3c5f187db17b61f4c384460380be1c7c2f5860d18d62d9c83c817f0e9e3c2c38587d70c06106463147db8822456238fc05f077a1b1c36281e30ed216fc2e085e50e3e1f6c2f9805f00e6186c5ab8b6516ba1f4c3ec47db8e3e2d7c6138c6902fe00dc045870918ba1f4e7b790668e3f1c7c613840f18b91c7e20c8411184500be035822d06860cf41848039005e1da42f08c830fb61c7c5698ac922222b3238fc7db0e3e1f4a3edc6c50d862d7c5b38b5916ae1d8c35784c307c2416c24c471f85e205fc38f87d120f230f238fc6c50d861d343a7871f0e16414c04584c3006e1abc61847d397ba2d445e98bcf02fe171c8b9402f8072320c035822d0bd600bc5ee8ac916a22f4c20287db0fa61c1a3edc17f080a02140458aeb006609a45958c3917c642cc3eb87d39fae42945ed402f8bd600e4641806b045a00bc3038c6b15b22d9c623840520f205fc3a78f0b0e161f5c301c085011642cc57c803318e209a461c8b46805f00e4641806b045a00bc1788abf16be2d645b184050c061f643ee8f6f0e1611945ad87d316ae1f6c042844d15c51f6e0c58b5c8fa710142e380371fb100be2f590a91e161f5c3a6876b0b4208b401c86c70fb6180c14f8645005e1f4c569901f15a900be2f58039005e2b4c82e8ad4805f16842f5817f1e5e00bc18e47db807230f46218fc1159e106461d47d3807205fc202831d0d320af480d402f857a00bc1034603957e2d7c5b184051f8113b662e840515a101ae01c82390c46078c1a1833d061200e411c85db00d61b1c36287690b7e0ef42f086290a4e14b41de84ed06860cf418486c3117223dc482868b18322f941788b668bc317845688c3b07f2308a2f0c5e1159a100c60e45e187ea103c567406b8d8e1b1429386c30c061abc94385be80730884115803907e21784035919506860cf418483470d8a149c361852d09ca1f6a2cbcc090802300a035c5e100d600e4110822f0fa61d8c1f887890b2e30ec8ab8c0317a62d6462384c9207a2cd425a86bc8bc300e41f885e120de1f4e1de822b044208bc36386c503c61af42f285bf0c120d1c19e82908bc308ac110803900d617843c487690a4e14b435184e28a0b14145c245e18bc21d8c3c48b850b2f10041fe8bdb1812318c38d806d0b2e3fe22f0c7890bc21da23c4c78907ee100461147899876103460e45e187e201241a383350a3e14b42d085051876103420986a5183a30dc59691570896113425d82790cf6081a282c40117190f162258c6c80d708bc5c94039845e01ac1e2803918790f16035822f0fd63c2c110918117b900e61178221045601ac3f58f0b181a2f7401c8b5f068e0cf414883ef15b901ae3f58f0b04420cf41a1861d0fb23dbc3c4830900d617cc28286c50a4e1b0c2968b5516ba1f4c5b383c516b2139403686af227e181c5b143c58d8e14c41a485270a3e078c1de860d10061da42f085e516ae2d841e28b648fa70bcc106450580d2083a035c22106860cf43c4830904561fac7eb83470d8a1b0c5a885050ec62f4c03587d307c22f9426187db8d5e181c14845058f1208845a88bcd06860cf418487eb0c3a1f6c7d087f10a4e14b4282860d17ca2f6c27384c905ea258404c8a788a0b2b0c1de86c70d8a078c3b485bf179e17945f1850517ca0bd4329869315f713245ed45058d8a1b0c28286ae95870ef436386c50d86078c2f585ef0ed216fc5f28bcf0bca1abc5f1850589862f6c25081830a091e26110861d0fb23dbc56185eb0be61e243b14ac38fd62b0c87f822116e51e2611083bd00921b1c362851f0a5a078c3b485bf179e17940ff8be321ba1e245954ac395860fbc1108adb970a01b45b94ac384422b0c56d8b7295bb0ef411786c70d8a078c30491fd0b7d2b6e5bc82f3173d2b0e11087eb1e1608345b947eb845e1f5c30e8b928f13065407990f08ed31b1c36281e30776179c2df43c58b9612841e247678c5607723b1c5f10be62f4a3a0cc3f089630da38dcc5f0896313234ccc3d184e0fe456945d18bfe019478685328b3701b440245978b861f7a2cac25f1fa9137612f8ce48933171c94d440b894217443374407898a)) (q (ReplayFast.packedGroup 6 0x1164203840b07ea0fdc708440b88b20ef42038df9081a37da203c3bd080e2b8c70186b7000637fc7008df71baa194c2078c93045e3654162840a95c7101c1fa8ae31c352bae786914695c7101c1fa83f900061adc64b8e171c3237642fd822f045236646d8804300da0bcc9769146880f0ef41dd8df31bca1adc0018def1be237a46e986530bf6100c64882291b5601b4179840721512b866f283fb1bd12b4e0828d40880f1d343dc8406958b2b149dd4acd855e0da48f7463383be07843ab44598c6611645694ac39a7e06246eb445988b223fa453c2af212918ce31985411dbe229c1dd87bf0e523bf456193bb17a23c5496881010156198c31c81c31219229e31986cf0a820eec4538acd0f7e3b7c56948a7914e243256fc3bd077618a404c8432914f18cc36785412872229c2a985790f7e1ca477e93bb1e2a12944b046cf95be1b3c1dd857f0b022dfc5be8f2a95bf0eec6f34459890e116256ec7bf15a90eae1b183aa95ab154c2bb490786ee0e6a22cc54508b118ce23e848308b2151445394390c66241a569c5b50b5e169c2dc8bea914f04744534acd8e523bf497793ba958b3d2c9684ac38e523bf49dd84a71e292afe3318101267529e636185671e5525861dd8de888b30efc1dd926f08b2241631c88f7815622e68f592d08d9f0eec6f94633877e0eec1e08549096e4f5422c86630c7202ac36746318c6218cc14a440b8ba6010c7f8840a80bb017401a817f0115200e1b390b68ff717341e347db8fb6384470283fd1bed1fae3f58d5d099238023f5c4c7098a3592251c4a31a7612846a244a3894a128c6f747e788ce34822cac5cf0b291f6e3e98e07080237d23e9c41307f637e23b4cd1b08ce38123b1c56709111b7636e86508793010c1e44721a14a2d52303c3611e6a4b42301c42121a1180638f8c2c8bb71b1c30085da8bcb0ba42618b2c830b0184019818501150fa623587708073100c5c6402f805e00e41f88f8f07d22e1201cc5e5007200bc1118b93006e4b8430e45e596fe0fa401781e30bce2e142f0c6c70d8a0ef497e403980722b122edc6c30ca10fa601c83e91589164629c937087d30fa4017822317250fa6202861d005e16443b4860f0fae3f5c5c69071173d09ae36286c30c1e0c1c357402f805e2e4c31181e30bb601ac1f48b7900721b1c36287690b7e09ac60e80370bc2179435a8c488bcb2f4c623906b0e9e1c2c9448c3a84d709ac1fc862911fd09ae1358c310d6a30ca135c26b179d0fa60178b790072078c56985db0c461b1c36285bf07d22b6435a8ade87d32b24135c33d06861a04179830b118d01ae36386c5077a505a017cb79005e00e413583e915922b342f985c700d62b3c1f78ad905e6185c2f9869880d7126403685f300d50fa613583e90b2310145bf80370b8e441424c43e984d600e4309823916f200bc0f183e9179e017c2c8906b1e161f5c2f28419184517962f9905d0c0630a22c8cc1d0d8a1b0c618859109c2183483785c10d5e0fc487243e996f200bc2e384110bca1c841f48f6f0fb2186c8b8876307de2f921f4cb790bca10442e383e90e161f748b8860687d32de42f2841107d21f4c5f190dd16551f4e02f88b90fb50fa62e38037082241a424e802f16f2179439081e300a603cc303805f07d21f6c0bb813503fe2e1436385310692149c28f83bd1006318a390c4110b8e17bc30d87d90fae3dbc785906b0c0f2f8c8338bda8bcb10442e380370bca17bc88345e58bca10442e386c70a621b141a485270a3e078c39083bd0b7e200c2f5861b0fb21f747b7870b20d2181c24e82db0cfd1c8620885c7006e2f4c8b887dd0e160fa461d460797ca2d1c02f81850fb5164636385310692149c28f8c31183a0ef4401426b96f200e430982390b221c843f3802f0fa603cc13586070fd6170c2e2860318d91fae01884051e3205dc0c5874901a601dc58a47e78fa612d447b46078c0e170c2e28af708aa31b2303cb790072184c11c85910e421f4c135840500c21da42f58fe684d71da45ed826b00622bac1348c3917c61f9c3eb8fd720e22f943038be108ca11345eb426b97b6062c3fd8f1904d6171461c8be28fa71f4c59580330c061fea3e9c8b9080a01843b487eb0fa610140198b3b167241dc5a3860708ca2d0a3f5c8b9120a11343f54905880a01843e948f7880a0f6c3b485eb0bce184c01c86c522ae19fc21a82db089a112c3f587fb1e5e22e60c5818516751fee5ed8bdf0316170c78c47eb806200cc57047d3a0961872390c59100722b2403680390ed217ac568840100d6187238ec057256116463b485eb0bce0eec01c861304722de436385310692149c28f81e30b222b24567880315b20bcc3018ad5203e1a663eb8f0b0419164601c86130472164434c8603187d1a662c88b790072184c11c85e707761b1c29883490a4e147c0f188030c062f7c7148c5f00be10647a0459196f21a643b485270bce078c1dd851f0d8e14c41a488030b8617ac38e859116e51c762e18be518c6017c20c88048d332f4c34c87d71e162d2234cc7690bd6407a2c8c7df20d50fa620c928880d743fc3eb402f807201ac116802f15962f346068b5500be17cc1f48c190b221a64600909b0fba1c2c3ed818118111a6601c8acb045a30342c885f30d8e14c41a485270a3e078c1dd85e71006300c34c87d71fae) (ReplayFast.packedGroup 6 0x2f346088c18946f0b145cd496d805e25b45d88bc3058e2c9a4b6cfdf058a0b2459948d9805e23645d68aed04c62fe24b5c623211d24bea1e91468e3700bc5dd825f0e361e22490c02f0b9217145e148d9805e248446c8bbe9243097c12e8af491df00bc1a3833504e6115434c48dd805e2dba2e6c5cd0086097c58c48d984c22ba2466cb0b1f352256023885d80e2213e0ca809a81ef03dc796832d074121162418ede905f0dd41a9853b036a1ca497c8f1a80570c6c0154279803209e413a80a31f090cce00c8387048a0abc792933d03560ccc518802d19de4f2a2f4c33f06620b72010c96b004116be00a904280432a4c54c84f312d9006600c802088df11bc87e4459853a4f8a205c2af23210fa62ad848d0a6e15cc3de880d0f3e1b5c36984cf06520fa2013c5791d3e1ef2010c459081621742d78021146e009a010c663108a00844178539270a202440587750f022584446854f0aaa24842f488cc905f16bc2058b6b105e213c27b84fd0042237446c88ef025628dc2aa88950cc60d6c29c88e98d9620243ba888d890615e22d7cb6b11d224bc2d7888d118f0a7443d45af97be16bc58b88450f921e044b088c697bf14e4687487b86ee155429c887a97bb14ec6878dbf17912f5e84587be97ab0d3c18d839a8dbf159c36f4bc986a6241a5e3c38b0dc924be010892e88e3346470484711be92ee61bf914296fb0e041508f5296d7102c5b3885c96d30a8c48d4b6786ce48aa5b0c28316c12d8e6698d9504c637ea490c5550aa224825b0d41523812d6e37e86cc8d330d1c34c4927805e09ca22cc459124d2d469839312921b0dec68a41b189fa06c234cc02f04e9194634c91708b6b0d7413081b48b5f16d42d7890d0ca128de2a58a3692370d9c1d2490d88b2249c010c0210ade1b0c5a88b5a90f70d546e5402ba6263bec9464027908a13f4486402196c2008437588e88043009c01080d116c221ec00c802b108a23a41c280cb052e05b448d84f7027e34225b0c87b16bf14e418f43cb8a760d4c1e54b5d8a720d541e54407880e3f0a5adc40b10b92d661c286eb24052d5e6df839a8aeb13f42ba8f6b27852d460d2854d1e5512fe2a484be96930e240a991428f3b19ec96144a9a5a61e742544b4388d6133a59ecf5510160c949784b39827a34d258dc4a31a812c561b191ec961b0e449304afd855e0e2c6254afb86aa479a38ac35b0e2a472256fcf33036525861aa91e091ff0abc457c37f0611006656f801890a7385c6ec82c51b311d9e3df87639dfa47222e8c2130b7b0e2c9cf45b98de21aea299c55523e906c608281b0880f1ad497d43bf85423d9200cc01911fd0ef62b284e487770e0c8b343b19d0a38dc1318cec803300641de840107620eec2038dea877b0eec1d883bd1bc90ec600c83f5081a0ef42038df8841f15a4032c5470b0d00661dd8de915fa00641f98e048033019442985b9045e394c57e83b100da083c03288530b7208a41df83f107763ac47698c6718ca14cc2e8873d1a663c2c89f80191da90ec603288530b7208a4736420f90a616e41188dc480cb214c2dc8229045e08c457e83bb0d6e1ad40328e7f1cf238e472c8e911d26010c036876280cb16e435a86b710a608a41178231077e2bf41dd85bd0bfe01b4457820f0e963eac0328e431d363abc2e7941080cb214c2dc823104520fc435a8afd077e08bc35b85bd0bfe0194036820f0e963eac1dd88af076217342998bbb1772348c71f8e4f1ca2194c17980190ece3932299c25f0a6522be7568e4b1c523a9476880430ec72bac7fc406595fa0efc42985b9046208bc11486b70b7a17fc1dd80650e963eac3b1940b1d591d8e57e83bf10a616e4118822f04521adc2de85ff00ca1d2c7d583bb08e21d8c2e7825f03e21744a008e9a8ec72bf41df88530b7208c411782290b5e1adc35a85bd0bfe01943a687b90b6a38fc7278e5105e63934329868f0da219422e8c25f0ba116f672f8e331cd239ac12f82c5111a2f5445745b987762bec57e45a78d623f0a227c38d24c10efe22883be878314641d043bf8b7a113c31c85b910a60fc401083bf0782009c2d3853512c21d8c9e08ecf19fa08c474780d51a6203442b4848892c30efc22783c10c7216e442985bd0b4e258429a4b018de2386a4b0c3f112c212222d3c5b50b4e0cd41a3802f18ba1914118827292c3009c010856901a22bf42388d1a8b7b2bf41fb89608b73214c1de83bb253a08c402d40198b7a16d42d785a70056008400c85b9004e122406886510a8a0a2c9b24afd877a37da57dce1107ee37a257cc25d19f52bde01a914695c715ac29a4a7985e60432429c3bb10a629e42018ae187ea324253cc3bd1926214c1dd83bd081e3792429c3bd07761bee6f48df707f2325a367c55706f235622f4c3bd07824d3a22cc40b08b2151c42e445990a6102c2c584590d9e1bec53c8ae10b6a16bc801865115c616d42d78651077a37f423485e91a2d2b8e23384650bd2347a570c3bd077638146fa85850862159435a8c211c1917a601085e890a7121c37dc45911fd1b3e0d28853090e4b5a22cc3bd0776116457086fb0d9d2b861de8b8507ee101c5c946cf8d9e2b841de84070fb52b861df83c10afe160429a46cf88b20ef470183f51c35116636783bd07762b82205c459077a0eec203840b1bca37ac2008de88817))) (q (q (ReplayFast.packedGroup 6 0xf162f985c921590d0e03a90c084d709ac5708c9284d7103c2018de480e714e42aa8b5a80d714f49a2406785461bc201cc0731f1e006425083c9078a01cc0f280390c2600bc36385310d8a149c28f852d00d62ed42f8826b068613b430785bf0fca17044b6901d00aa1f5c7eb90a525660f845a78ac700b2019c18380f3032a2c1c9818f8c89db00640f286c70d8a13b435e434380e61284035852d0a6200bc293851f176a09ac01c83c9078a184c19a83430b2e1a042718a5d269a1af22cbc01900e61284035852d0a6200bc293851f176a09ac01c85f1076a0f241e281e504121b1c36283350d860d0c5e2860f0b7e1f942e085df05be40745df889714c229743eb855f09ca1a9c09d8a4d279a0dec50a90070c760ab43e5426b805e130c26284c7178a09ac5a7406b803201cc36286c703ca0f2403584ed8bc6085c2df406b8072172403984a107920f14276806b12da17c480e80550fae1f747eb870b214a2de4162926516ca2b5c03e884e89db00bc1a1833505be0f1452f44a187920f140398039005e14c4293851f0a5a2eec60485c90b2e30ec80e87d91f563f3c59d90d318c212848a381f1006a00ec5688af1044a11545fb825f18bd0f261e2807300720f246118f8f005e2eec2e485e118750f261e2807300722e942cb88dd16fe0f2460185f10b922eac80e82d315961f643eb8b330b9a3f5c39043c98b923f741e485ef175631142ee84ec8bdf172456785e1a03a1f642eecf6f22910f261e48b8489db1f6495686b1188d0f268938fdd0b921b142f8912d203a0af43ec87d71ede3f5c1e490a5093a17845a286b10cfe08942ee84ec8bc32d2c2e6c0f3032a011c5a045979f1e01ca276cb3f165e2d1c2f785cc878b01cc01c885d007201cc1e28663005e17142cb8bbb09423e3c27645db8bda1cfa276cc3b0be2445c61d83fd0c2613b40178bbb03e21c6c3fa4597878a198c0178343066a0b7c2e284190802104c7c78bb70bb62b3c61b844b187e165c62185ed203e1f647d581f104be08945f84597805e2edc1428bf111de097c50e43c583ca0f146048597182a10342f085e318010f160f2876b0802104c206860111320f1438f85e10e821e2238fc5e30bba30a21e2cc51078a30ba300c40d0802079445a85e10c02178c38f8c6e916b006436386c50f12311462185e31fd922663b58401005e17b47c78789188a2edc8698b35203e3eb47e7476b98c21dac42ecf8f0f111fd61128bf68ed700640178bbb0b92079436386c50bc6434c2df8b3b0bd64462039c0390c2600bc03982368a0b1e04252c31523690c768ca84e480e700e45d286c3094a23742e48073112a2e34358831d17ca2f3459585ef1f9e062416987431f56448c5e78fa10fb20e4c02585e30c361bc41ec84010ae212745e985050a050c765bc8073112a23745c68b250be617247e7818905860b4c3a18fab0ed61f6418e917105e6104c3588c531862112c80f8e2880e72e345b988dd16f22d2c2e485270a5a0bc40349079247a01cc3a584011f563f3c35884e716fe434c8688b348a0b130c6b744a5807200bc490850517622ea42f984a512da22545a787df8fbe41e2252c02f17622ea45dd84a5169e060c178903e894b00bc5e18bbb06860cd416f86130a62149c28f852d112a12ec59384a514b6100435e906f1769141601c86130a0a22544b686bd20de00e428287f5005e0d0c19a82df14be00bc1a1833505be0d1c28f852d0f12104c200804b186e31147e9844b032a30fc25d8b35089a1294577827b20311fd6309851f0a5a30245ed84a10be61af48378c3b225a308c0258fd3032a12ec59d91e91f9e317c39fcfab0fb2407a282c0390a0a01d430990bd0d79141601c8505170a2de45c68b7308a62d2a2edc4a1080201aa250cc09058a3182035cc45058a300a01ccb93094208c45c98ba5094200e4113806b0d6e2b5a035cac9005e2b1c56586c70d8a0cd419e83430cc60b1416f806b0d6a2b62035c0190d020bcc185888f12d500e65c984a1174a089c017803917761cfc2ed806b17851cfe0178347067a10542018d97176e108c38f829880d700bc5d4805f176214c4293851f0a5a1a545d985d900d62ed483b86b5178901ae0178ba917620cf41a186b500d60c2c5e282f3116900e65c984a1174a089c01a80390bb61ad446687f518c6306439f8be48feb00d442e86b5119a0d0c19e830b005e0cd416f87f518122f6c16282f314991fd60178343066a0b7c5bc818b11320b143fa48cd982a31845f18c7125123fac835489997c60b147ee8899179e1764035485d971a2de401a885d188a2f4c39fd1470e7e4a2242ec03500c2499438487071f563f5c8a390630d6a31c22edcb930d6e2e9201cc0391726189c36286050d8e233201cc0391709175e0c5942289432e4c25086c50d8e0064744896a89432e4c5d2802f066a0d0c25086b705bd12865d28b930bae01c435b851f0a5a12842ec804b07b2213c25d44a180e21adc42e852d0a3e12dc5bf8b9b171a128452d83f51f4e2e122ebcba510ba0cf419a83a50a4e147c36181d50de2161446c802f0d8e0d1c19a85db1526175c22892c095270d1c298833d0a3e24dc22f48d9889a23bc22588d9143928de18c8e2490bb1adc4b680470d6a217435b8229005e2a4c51b8b6e952714b429384e706860cf41868c0916aa) (ReplayFast.packedGroup 6 0xd2c0dc8d45058622aa5d6c1a5175902c644580b10b6e16a40f186451cad2eee1848bb3a3b60c2a232c4651a2d2d8e64083c78306325a058c88b03ca07a417480b1070e0c2c1848bb303c602ac00b801f078e026c8378b631776098c6448841011223ea5ddc1e503c636746da8c9b20ca1d3c38592651c252ed631e8d9d04ba372231ec26304c2363a1e3c3f1016602ac0f281e310b22ed41e683ef16c62eec1318d8d1b26440431e8785078d2eee0f281e31b3a36d46f68bb7a2021e148a44bb5802e00a42a6880e976716dc2d48644816302cc42c8bb3015607940f48bef02ee02c400f81e3004a0ba48c18bb51912034c0688d0c976b07940f4854d21b207040ca832d06112ece055921b0b5216ec920867f0b6e078c6d082630c8a389a5d6c37f06ce3cfa5d5c0d1070e0a62410c81b0166208217ec31505f92ea638f90e6970b181484f4295852a4a5438f4b6ba59e072a5b4c543079a3dd429584b896cb467c33f4b478a7a1d62570c38d20a912862ac848107ba11ea1efc37506a6204440b88190e521ce43c081b504ca03541ce407d96ce29d42508a8700fa2d7c4f9407d89422a1c5708b470f921e045b38a7500fa2a241bb83df12c62f5452791c514fa14dc3df8efd1ec6431431c8b6487bf2d1c3df8efd15c20f7a5a3c4a1150e230629c884480fb2b843df8efd00fa0f7e90d8a4f24822d1a03ec7c90f021efc77e8b6714ea12845438ae112c614e47b193850c72172c3318b65073e0c6c52791c514fa199457091c514fa1284543853912c615bc1c688c51186230492986ab0e3e07641ef807d15052d965708b6714ea0a6c14e8a2906da3cf245ac4a1150e14e45b38a7506aa0e747b88f470efe2a0c2aa8775151215ec1c888b524c2258a45ac4a1150e2d9c53a84fd14fa22d414b4b5b890a15ea5aac13f09ee34b2570cb6714ea3b9c514835115c212845438b5513e6154c055848316b62a241bb85391e8d2d6e241855321ce031492b868e95c32d9c5708a7496ab3b9c5148b6714ea2d2e14e835126cd12865b38a7509422b8614e8ee714511c0e1c68ae089432d9c53a8b45151212841bb90c50eee3be497f89f30ad21c0a250cb6714ea2d2c4f98b4515120ddc250836d14522d3e9ae8b0a894306fc53e8b4515122d2c4f9856316ce29d49198a4f06ee230c29e866d23922c3c400829d1df228a40e584a10276474a5a5c38d0ad2230c82a81d5029645ec38f4b47a39229f25a2c6e9159d2d069e8873110891c5e38b80ec967f13dc2bb4b2f86ce151c8c58b2f07412cee1c18b68966b3c049da85ee8fe715444b5468f8a7215e21efd253280616fa16bc49702be139a03ec48d09ee15442bb87bd0f3e1b440bb871f177a04ec0b88f2905ae016403e83df0d1e1fcc3fc906d0ea218b48548bd921f91aae011801d11311aa635586a907912cce27b8af288c7118c232875910221b4a597c009152646ba593c35523c60e7258cc35301664c6c9a046fd8aaa14dc37e91c8960f0f7426846e38ace1bb41c286e295bf0d4c56f8bc895e31ca477e8eee95df12ec95a84b6916b152c57748038cf64a92381c5470b0e2c1c4b185470b0a121c53d80891dce28a42c3847d0abe22d45278b190e0627cc1be80cb18560a7457847038a8e16142438a7b01123b9c514847d11860e343e290551006031453a829d06361c0a45ac9630112069446192dd06d61c8453e902313e613fc45a80cb1a3601bc64b4b1994fa151c2c38a2915e20a7429e866d19a92c2e14e90c4960f1ba45444af18dde29d23b1c34f06360e6c3b1877895df0e4c2478af112c6047c81986b90d6240d44f98aef0de2411c226903695df123c2b586e915de139c543880102762bd677c8eda95e304ac527831b091e230c5788a890ad61ba434f8aef150e139c2718801027601fc77c8edb13e64bec30487411f3612dc20f86bc95e3123c0d283550726230c36883770de20e6c2b2877722a227cc8638b790a6a2bc4358826f09ce01fc21f844109da12e2578c1a50aca123c5bc8535088212da577c48f034a230c361856b0dd21a7c29a84e709c62a1c03f8539270a198c77f843f09d92bb61bb8ae9869e1504a1b4ae18ad2415400c81d495b30dd49f081ca95af1ca477e93bb1e4e1b2a568c377183d2b3e2a3921c895314fc08484a8959704fc61a4ac9a28e194c39e87f10d252b1e17a82f11cb502566bb82f31ad5023e04a808f00592a4e051804d00312986780832d038108762d582af0b5a168410e4a5d853a4c3c9254a4d8d423d9a4f0c07b1f39272e32c84ad0cfd25b67068d2101b6327a4b5c5370aed003e9dd800f17a10b5e246855109a109be2b290c2809f013c13782d7248d248604590992441006600c8f029007006440148d980324d52466c019271d22d600c90f491330064800489780323ad242ec01913951d6e00c875a909f00645fd483d80324cca3fac01910791f9600c93e88fc700643f1478980324fba3b5c01913c11d0600c92f68e7f00649484721803246a238fc01926051c6e00c931c8d37006487c463b80324cc2300c01926f917be00c90b68bc300645e0421d803208722efc0190d3516fe00c92768b2f00647c044ed80323e0a250c01923b90f8600c8ffa879300642df402d803200b21e2c5f300be172401a83c521520f240458317222a45c21e4c5c92025)) (q (ReplayFast.packedGroup 6 0x3a4a1786dd83ca078c0588dd11b7a369c6c786b70d6a37349538dce85a70a7444540e9915e22440f2801f03c6009414d86dd0dd2219411b8099007203a416980d1115621dc18a932285a707940f3801f004a510c0688299070e230a074c08306aa079c0f481a70ad246fc1c68ae1069649840ea80c506de2cb42a390c7037a11f405580e90e261df41698377073222ac18a88b490cb224436e86e90b6e16a432288af06aa005c0f381e9046218a40ce819f007204ec43288bb034e0e34570815520060d2c062847d06de06e408f83d908be10e447542d391620b4c4648373073123ae47d891712120f742788b9491770a6c41c935f10ed1b760f281e7003e00a401286dd046206740cf8865240243348ce817528862eaa36ec5b70b6216a40f281e7003e16ec01286c10d7e19fc2a18a8b2416466490086dd17561aba457c89111c9228614f92291f8922462d885a90b761bbc82782a5112208c436086bf0cfe2d94905856701621aba448c6ef054a007c014819d033e2194866919d016205d2432c0170052150c2a381368c5f150c90042438c5e090a413c1e5003e00a40f4837f17662192086c10d104d223e15b91d88337367c0cd486f9dfa1ca41ad849122b63902434c1e5002e007c0f19087285d21960f281e9115d215642a8aed121d21862b2801f0052472ca12826e909f05dc014801f02da07941a7831b10720e6c3bb8ef9101a213c437891d243e099471290a30c8e031445d86811e89213e1a7802b10ed212e0bb8029003e05b40f281e910c2228445893a7202e223a41cc37506ee21f2415caed1255207615491fe862707940f4838902ce1a9c189481b86ee1d8a328c8252872206a266c105020e212a1f6c7eb1bee38642668d5e85a723ac18a88c88263056c260410d821a079c0f1813105a60fb4425881d11220dcc3288f3f1762150430393250c7202ac131827b110119461c6813107da20941698029003e194240ec13107da20941698029021a079c00f81e916f20d2c1c1865182d6218409e8d5a87db216442081030052005c098812f05a634e219dc359286d0c462b589f085a700a4098810d003e0b4c0b5833b07063cfc1f68311104a06245c643ed8052005c0978b2486770cec18b831510550cee412831911210b4e0148017026204bc08681e503ce07a4169833b06960fb4412831911220e0c59c886087db0c5c18a838110550cee59582f1163d0b4e169817b10810b4e1698311862e2102169c131104a06246af410d802e007c01481a7034a04c4097810d02d60c44169882516222182169c029003e069c086816b0a5214bc0f2801703c60cec5e58baf16a62cc417c82c9182e304c3598f891816301c2f9817d05a620745ff814710721394210809a867707940f1833b05862d341788ba686772ca41788b1c862300a40868017034a04c40978827109a223c0818b22821b0cec0d3810c8263005c01481e903c60b7c16e867b02610846243858a821b079400f802903d22eea058c5b70b52079400b801f03d2078c01282e901620844331810d070e0c24188889905c6030c0ca8cc91996026c2e983f10c8a336c445825f199a08c466c85f30ca10c46455810d0422198c05880170052078c01282bd07da026436a80c30a9a213c429832d062204d41e691ac90a707940f486a70615213e00b802503c602c410886d5018600a400f810d07da0264427816d071207a40f2830b0cc61f4c95286a100ce3f123e9c487218d1b5666482c5199d0fb608681e5002e007c0f4802501362fbc06881e903ca08440868017003e026c427815b070e0c2c0f1866310a61a840f381e5070e0a64323828f05460434118829b03d20c2c340801f0b620fb400b809b17de020c05886d5057e24aa36ac86910ca21f43e983770daa3bd4077484f83ca07a480b410d842202c40f181e504660a6c11b81e905d218a4086838720920c2c83786810d4e1a8442788f314aa24a46458db1080636b252acdd91baa100c647492983c624a46498d951bee062ca22492983c641943a58fab1252366457b8c96925309ac20183fb089a3252427c1e503c633246658ccf19ae31dc669818b14a904360f2801703d2078c01282e906fe0c2c18486b520de32941b380c31992332c6678cd718ee334c162818b021908461c382108623005c012910b018508465cc80b103ca005c0f381e9004a0ba418583090422030c5738ae50696333c0f18cc9002e1acc66b8f8919b20c4466182d9032a409a188c2c31f9e06247db421183ca07a4184830b016216a400b81e7003e16ec01282e9034a1a9c35086b30d6250bc7c4829b0422213c1a5867f0a962b6c0de8929175a0c42494c1e503c60fc41e6892916de36a46c68d371b62449c6d549299bb638446cd8deb224e350a188c08303ca07a4184813b06161a0400b801f01360c445f788f30fb611f422680ef09721c3c38985231df21df42c3892910ca1a444754929a18a240643e8edb125123ce48088cf246223ca5b7c5f3093a0fc41e68b6f1f4a43825b7cdd31b26447469d4adb893a079400b801f0372065425a8ccb19ae336404d8cd10be60fc47d2923c8423079400b801f03c6147c19a8b6f16e62e4c1d085c90be6065404d83f104223d7c56d842116fd2e660128017003e02c466e80c31132377c0f18da117362e640f381e9070e) (ReplayFast.packedGroup 6 0x44043eb41f18fa2337c880873d0f0a45246f8842d08aa38a42e7859504be378401f81f11a8e0b148698e2c8fa317fc036928b229e1e3e71686b71c6117962f28d47224e38622f2c5ff00da17343a5878f215217947f947cd8f9a1774038809b1c3206544808de08bbb38046b28de10fa217743a54901a24e351a47dc1871c3123ce8528d6491d7171c11582251bc2368c6dc8d27224e45bc6b28d470b9a1f623f5c07700f61faa46fc5250a463ed45ba93fa8d7306942b5848f088e1ae2001c6bb00061b0246ac48f2505233e24393d48d2b103c34a48c9802a00440b8488191020d1245dc66310024e1245ac3530eee1de477c87291db605f40d9402b869e00aa1d4c363075122c60d38f22915f0c5c9c048a58a8647ea16bc56d05ad1aae00a86aa868f0dfc7dd41cf8ac6073a19cc339068d227e03e89b491231ba45264699866a1a62441c64125e921f621290b884cf0d5c133487386c23bba390d10f0e4114562ac85148f130e1c3c447d5869e1f52437c361245911d62ac84748c7715bc7604347868e18ea434c37508b121963bb8bd490c30d449b04297870a1bac14b485396ae15da427c1e703d21b0c1c2834a908f22e442c4839871e0d2a36ec85903c60a6c36e88ab107205ac4918029118520e61a988648c6f0dd4745904487971ca43df884481af0d4c1ba855707960e7406b8636904f2164935888a8eff0ddc92646e58ace1b92189c29b07460c4c47288770b3f120c5ae431386e20a6c43988df023a22941a7935e833707940f381e916e236ec5b9916a81bb19ac333859e805321644558017005203740bb831b020604bc69c40dd862622ac42c835303ca078c06e819b107204c442388a10ef2213a0cdc38b10a503760f281e901ba1a8441340dd8626216429d88ab02d60d4c41c931510c2211c43e819b07360e74248873301b9066e43e9315107214ec1a981e30eee1de43bf8ef90e523bf43ba8901039a3b748ad857902760314080847d033521864558859062620e40b5839303c6213c3bc86f110dd213ea1985330d020d4c0f2839b09220c3c399813b1db621da189c8ab10b2213c1c4831310c221a43408883108e0ddca19853291072bb41a2891d11031ca43df8b3290d307940f4830a90c30e240f281e92739215627a8af2909f07940f48bee909b1a8435d45bb8cc616ea36ec3690db905ae914816a89531234254416b925621641c980d103c61b741b4884d0cc60b8c08093bb0e521de40b590c4909b0e4c06886dd06d215040b58cd48dbb07a40f182dd85be2afc16e43098a8a400a14ac2950739025602d85a903ca005c00f81e903c600944348177285e3a24314816b0dba0af49bc83d9109e226490282e3032a0c2442680950d6a50740018e3d1d2e3a047ee8e94909b005c01280c3109a4dd4441484f83ca078c35b86b31cba38f473e8e991d020bcc2ea80432281212e35b8dd08dbb016ca17816b0db920d65da863d19b520c629c82948c7b18f4664825f19991d8e3b18325287d20ae154943e904f0e2c18548258aae3e4a410c53927091bee9eb839a85a7069c16946d586a64f3c9e2465184ca4ffc90f45bb82024e42290c80d0aaa1b62266c0b3035d0bfe27e896a85f314e458742d38d860e4479f42958efe09ae3ba884482d70b4c472409582d609ac04a8d7284d70be45638e5482d739ec5638d7680b70e0402d83350749016e44583a500b60d8c1b383ad285e1adc4558859002e078c01280c302d602cc36a416b82d6098c1308e3a82d7339c12f8cf080b7016c79f836706c6005c012942f018616dc93881e319b637741d68d9d176a1adc44082c51c4d03a606886ef01d204362b493f881d30344074882704d6005c01280d1021a0d9c061802901d204bc00f81e302d640a441288211992330c1618cce821b034437780e9002e079c00f802903d2329417f812f052a147c290834b070605ac814810c852b034437781e703d2161c293852905290bfe06886ef03ce07a40d2882b0a4e0a561c0834a84d7034437782a482e709ac37d40d181a215a40d382ff0b62007c2a28585106200e441a8f9b02e6123c8aa865082e70bfc37480d10ad215142c28831288603a400b801f013611f442085a903ce00a42dd81e30cfe04d4266880f074202ac19681d7052a031414d80eb11561c4c64e877d02e602241cf88ce906b03a406882ff0dd2005c0f3801f0052510c41a48319062034241ac83502e20e24058829f052920d62b48fc6906315142b48f8a8ca346b4358826e81a3239407482ff0dd221042d881e5002e079c00f8029004a19442a2903701a2510c2438f9b10c204d442a84cc8ca3213c42542ff83ca079c00f80250ca220ac2b3856901a2510c17f883523150bfe328882b0ad2159c2a3919d01d2162c108844d11ca005c00f809b0b623dec45582ff109e20c242ac3a1106b0cb414c482b8a8e46740d280e9002e00a42dd91990b1204d4407849b07420cd422285348ca303a4420922910b222ac41588e4899b00a40748017025e16a42dd867f0ca220d4266848707b120d646a8855113d13362668b1a8ca303a432888348c3f151430f40e9915e07a40f1889106aa03a445588a10ef222c418a922910ee24ac15f88c291634a3443b48a18e523bf4248917881d303a47738858912322840744865862a223a074c8af05a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x746dc8e2d093a0e5415e901b1dce04ba01ac0791c4638640308e01083e45346dc914b1aca060401a84531f4d00d601a80d31c1900d601980791c460184700914d1b72017c20f90d31c5a00d470c841501161c247d591471bc1018603c8e231c32100c030803500da36e40428d650302022c3838fd7214a17dc715828d1a42119c706863d044e373a042c06d1b7200cc03c8e231c32020c6f080851c5a434c2148e0d0fce07941418a9318f2373a036c26900da3832134c46708123482042c5d3006a4994162916880f301e40428db880f3015c1f880331bc201e41e28dcf1b46078c22a834319be09a461c8e2d0b8a349c6b28a93089a020c4b644558be6015c1f880330e0e1c2c78587dd20f242cc6b28e2d01e630e4773871c868700c41f8821fa512386203cc0790536184c0418238810b02146e7807980f21f4404180570c26113421a408580f2380470c8de103162e4410f8da280f3079402b83f10066107470c8e0d00f238ac2f683431b9e087c6d191030fba1c2c06d8d211bc2062c02e80851aca2a4c66f43438bfe015a03cc057083a383407282851b9d015e309803f8066434c35e40339bc200cc7118e1900ae327c20c803f1b9e351c03c8da3078a44746dc85ed050a38aa03cc0331c46386402b8c9f083200fc6e78d47043e36e4871846080af386402b8da3068638040198e230be201e46a3911d1bc10d0e70c80571b46351c0198e2300f2378488e85eb0685109e7c78db880f300cc7118d470802104c7008e0d089621f47148e2b1bc2176c7e74057807e08ac6e7403f806601e402b8e01007e368c7118e19080218743eb8221220236e202bc079007e368c2f384271a4200cc7118d47173a2e7c963842109d638ac02b8e0d1c32104c8688e19093a130c6f081891f463f0202bc5e709d6108403780570882026c868819909be123c25687fe80f300cc7118c9f00f21e146dc8c9f1c46017c40280df0b861bda03cc0331c46351c03c8e290b86163c71585ed08aa380420280610c321f7438590a71c3111562138d210c2211522c7c0791c5200cc71184271a42351c3058de10b1e380422ac4550b35163e20285f1259a061222ac41d05cd01e6072844b1c1900fe2138d210066388c6a3803f00f21fac714858f0fb23eac8ae845519bd163e64f8e230b1e1f34700458f83d636e42c78e228fd7327c0f58db91c4600fc2ca8fab0fb21f34700858f8c221fac88185ed0b1d1fae1f882e68f9b10148b0407983d636e471187eb1f561f6403c87cd1c0101e603c912a8fd745742ca86f799be115471444278dee036464f84210856109a3e6c5c90be2185a3c2c4191c311bde37b8da30066388c6a3803f03d636e406a8cdf0f0a3e3c70047858be2172422a8e29222e165237bc0d9193e088406c8c9f018a1e1470084670ded1e1614d83430c120a4a2ffc41d0b3703947064033806634842cd8dcf0bfe380459b80d9193d17fe2cd8dcf006634842ff86f79c1a18f622680d519bd17fe01987e68bf31f843f6459b8b3608c464f459b8066020c4b680d39a4211340698cde884f38042338e0c8067351c213806f00f601e464f8e011b7200cc70c87eb0806166c7f18ff2884f38647d784271c01166e9448de0884f109c6d1822f193e088c6dc8d47030e00cca1144279a8e109c6dc82831b9e17e4706844d19be037c2cd45f99a8e109c6dc82831b9e03942cdc229193d163e1468e2a884f07ac6e78231193e163c700841f1ea2108c7068de10bfe109a2c7c1eb1b9e08c464f803f11f6166ca10445383d6373c1188c9f006a01dc03d8d651c02462470c440983d6373c0f88e230462327c2ff81f11c4607ac6e78231193e3784204803500be022c38487071f56451c71684531a8e434c20f91011c01114e0f88e2303d6373c6f08231193e00d402f840901161c247d582c303ea163c797442783d6373c1188c9f006a017c204808b0e0e3f5c2618ff31f5e3802204c18b1c3107c62138cdf08a6327c0f8806f00a217cc2e486190fb21f5c7d58f0b22023804210809b1bc23f3c89b840888a7172420b8b12884f109c0708c9e884f17cc2e4806f084e38041fe8e190bf23784229911d1aca351c07987488bf3386470083fd1bc217cc229911d081117960ca8d46884f012c03785f30b92108404d8de11c32104c88e8d270813351c0ca8d6483e3104c70c41eb8bca327c0f88e01081237c459b829b03d6082411a440988121bdc70644098c7a34842f28c9f03e238042048e2b22ea0fc421391211c4510262f28c9f03e238042fc8409230e337c02291091c46109c3e6440983e238042f28c9f00ea0fc42048fa71c451bde31e8d210086179464f81f11c02108c43e8e231c561e1437b8fab0fb24274480c40d1c311e1612f825d1c52114466f463d8bca327c0f88e0100ea18f47069255210a388a31ec5e5193e03140f88e010536082443e82928bff105470c45e581060a6c0f58209046517762078e188b37100c70c41f183e2166c6f883f51c31166e0f8806d1c1a0fec70c406d8bfe01b4225844d1c52337c94581f283e3166c14d81eb0f0a327c0f88e0d085e17746f8844b089a38a413b863d147117763c28c9f07b617742f28de08f0b039470687850fa3037c66f4785889a2edc6f8459b9c46166c2008e188b3717242cd41f183e2388c2e485cfa27a) (ReplayFast.packedGroup 6 0x1d6439992fe89330dd40d183b9076e150448c855d0ee21d6439388110e664eec0e58101027613240cc91f510911186080819e88ab032c8c687b0883b198c9f640e1838a036e1d983b51bee37a420e84211c0a325c07080db19ae424c68d445387720ed409f84d0884f15b48e5440986c63fba0ecc18503b10f261c3821305220cfc15f43c5888212cc7dc43c1876e0ee43ac43a3870e48ea1cac54926763c54080880927464352035c4fd239201ac40485110eea0bfa1b8cdd905ea357a1a1c29f18090c9e2b481f103a9096e1bf82a3209248fc109833f0d0250ec1484255864e096c12a9329036903de0d280f70a690cde8d58bd08153092c054433386da0702189c3371e85017602e8313126a04244b943138206041c4e2405d934e255c0828a5a802f005c02e4041802e010201ec01700790c0e00b8a92811f005c0474301802e1aa2178c0170e050bb600b8ba8843b005c10e42eb802e2cd2169c017165d0a5600b833284f3005c13c4019802e0062141c01711b109a600b88cc844f005c9824223802e1d6a10fc0171079080600b87f483e3005c3f241eb802e1f8a0f4c0170f11079e00b876a83cb005c3a041e3802e1cfa0cdc0170e41061600b871e82d7005c30040e9802e17ba072c0170bc1036600b85de81a7005c96240d1802e16fa058c0170b2d025600b84ec8117005c8b24079802e0f22016c0170059016e34f92fa802f016c00b8ee70129016e00b808b00b601e41b280ab21be18e4423408b91ca005c0f281e3046a07a404a86dd1b1e36f44258dcd224a0b1445540858c7222e203cc01703ce078c841805a80c30d3c31b4029901a3be42b18061039500962418e0e803f0da46944017802e0d541af88e50542222a00bc029124601e4472816b1dce0a6c014892300f22394042816b034a005c00f80250162230c068923325ba21044848899063214f43318b7919aa3cfc1c7892a810b05ac1b580e880f300a4491807906c603a203cc02912460e0491240298b6e16a40f2802911ca02140d283671dce01e432280b1111624ac46185550336022c79f83a30706378c9dc887705e240e2045c37b11ba2af45cb825916f20bcc175900a810b00a447280850542216400b80250186222c0598ae515ce3cfc1d18ce0810b21640d0802911ca16dc2d481e5002e078c012836306ca22ac32280c30162222c41388c301661c9c1548cdb1992333c665825905da1db203cc1a506ce213a014c53905360a541c985710b6e16c42d4837106e60ddc1ba88c3125621dc05886c3034e506438d802906da069437886c305a60c4c79f406d871e1b92034c539164d01868f290a280bf07ec9e6405d8fea01062a584ed1dfd00fe100885c807b033c066802d0fca0d0201ac239009208d2019c30306020d2a018c0331c4600c46f88901006900de1e081d4806b00d464f80311be200dc01e803325c2388a01ec0330c3a388a01ac0331c4600f46dc85f3006a00c46f885c70c321f643eb8f6f220238042128e0d1fa20004402403d8066388c0188df10c3a1f647b782212292368a01ac0311be200d464f80370066388c97080311be200cc71185c7203a186c70080331c4617cc21340358066388c01e8e010be200d46dc80311be238641108da31bc2449c24c8d470fb21f5c2e68fd711e500f62138035807e38a40198e23006237c42e380351c02010470685f308a2337c01e9106808300cc71180311be2171c2e74035808200d46904041806237c40198fe51c4500d603a80351b4601240198e23006237c42e391751c56201484e80690fb235947b78e190082179404d403f806a368c0f180331c4617cc0188df10b8e18643ec87d71ede3c2c3fd8cdf1bc242ac83c8d211aca2a4c6a387831c3100d60198e2303d6373c0188df111d63862019c03f193e00cc01a8db8807f37840198db9006237c401b803f00ba1d3c385821e80bb00cc6dc80311be200dc02f805d0f15017e0198db900be00c46f88037257e00c47ec8df080bb1c3410f40578ee6195201fc0310bba37c2019c0311be208a464f85dd006237c41148c9f006e37841118da300661c247d591470f1d00ce0198d47006237c41148c9f1bc2089c6e782231b46079406c805d1a423594549918719bd00ce0188df10452327c6f082271b9e088c6d18b090e8a1c2c06c8d21007e38042118032807f0fe40c240339c1a327c072896d0506373a018c031193e00cc711803f045236e201fc0331c4600c464f8035846208bc6e781eb1b4500ce01f8da30062327c02b842b1c1a38641f880351c0217c401980610fae3f5c85284671aca34840f88db903ca08945498dcf2236337a030c03f1b46172402b83f1006a4074700403f80ae00c464f8033007e38b425a8c3905b63b9c04c8132807f015c1f880351c0217c470c803f1aca42943c8917c807f00c464f803f044236e201fc031193e015c01980f3032a00fc71685c500e20fc401a87491c0100fe25a8746806b00c464f8b37084200fa018c0791c4601846b280311c0201fc7d74031806601e471180351b4637840308d65044636e470c81e300da34845498cdf0062175a036c0351b4601e471180d9045a373a030c0791c46386401a8da31bc2018470092cb044636e2030c03300f2388c01a8da3010604ec0ce8e191bc2062c2ec8055083e3ebc8a690d307b2)) (q (ReplayFast.packedGroup 6 0xecc5bd83b517020ddc003800511e2222414e841f084248c417c8b8f12422b02164cee707662dec80d8b6d023e0f34590888711360b0c164829d15f5141e29c85551232141c27a83b30b9a21ac1e68b7b08fd141e1dc83b70346469c28345d79ed2436446b811f1059174e05b80bd0a9a07ac2e988f10b86436c087808f0339174e8d081bf023e234419693af27f5141e1be85068b9b21c4277886c8b87236c27788d688ff155429c83b9076e1dc43de88c088eb198c36583e38b862022186c30d089e155429c83e30f7a22321f1c3b9076e0f8a230c3b30772068c43191c90cda201c3cd846109550f8e3b881a310f10ca623f8578861b0804421850109fa0c34485432389fa242a186c5550a720ee41db830d03460df43b887590f7a204439984750af10c362aa853907720edc186832106520dec3b888010d96198c2e9926d014a22da186c323061a21e2191c48f0a96155429c83b9076e0f8c3bb8779101a1dc477e86d706461b2c3408663097604a42e685d3a7da21aa2e6c48f0ada49f419e927b01a10f8e96e85cd014a226c5ea88d0814b15b496e848f0a9606941f18eff074212e40de8677065a0cd41e989cb03aa029406843e38ada123c08b8129067a49ec068802d07c6109a19ec56d091e152c0d281d31e022984068833d214117364318bd510cd11d62e686d88403080406d85390aaa11d22e7c37d24b116361618dd8896b034493e447386060752100c4b5125a036c48c869f04024bec32384830af61ef43ca84728403163443c404182ca1824100843f008111ce1da83b70aa611ca186c56d0619170e3ba88c08b1b155c0d1858c8a13047c0df917b0a1116fe08780b703d6137a2ddd35b0f7916361db83b90a7243f2284d241065e02dc80781eb005a0cb44c881d089bf0e340c281d08053084c01444b581b6154429c847587720edc5c490fc88ab15bc18644538a7215da20dc09520fd0fc637881ba861b0d9c1c182ea81b72494004c58d00120fc42dd85090b7e036c1db830d1206217c25a8367019646cc65288ca861b0c3428484750b7d0c3600483f10b76106c06d858d09e2240c567885080130fc42dd85c30012247c2b393f8801316fc1f8800908aa173c2ae84df028e232c1bf813b083614fc0d085bb194a0cbc229830c89bf106c29f81a109bd173e2ae841b0a7e06842df84530dc511562df841b01b613c4481922f1122226c47088b680130fc406d80092452240a004c41b07e214242df84f10b9e14242df841b076a0edc8d784550011173e43f84759b6e11d4371458d8b862462284c47d0b1a16fa229c68108a511d632386810a11115609d80c51729106e20d847507e223b431788d688370fc420d890b0b9e217c2c6847d0342150c1dc83b5076e1bbc8cf90cd0a9e21fc2a084548b9f159c8cf450987720ed41db855908e6498c267445387720ed4284441b87e2173c20d92231221106e37791a10a8e06b406d8acf0b0e162c25a88491206153c23e84f908a61e943c9841a8b9f0fc42e19223123d0fc62e785bf0b1a21e41be847d07e1173e2df86ef0219173623482648b8711d42e188e68b8f1bbc03245c38dde170a2e2d3bb0a8243aa2e1c565076637cc2c384490b1516fe23a88e68b7711d437788e689bf0ee41da84de8b531b0c2d445b7a1ce45d431d45b1a21e4b7441b45a98d7249022cdc3d71bc9165e77e8729277616ec78a45938aca41622c7c0b1005a0f5c25c450781c2132485144eb807214d226bd26309ad11d606d88fd0a8a13ac900892d09020ddc23a83f110f111d606d88fd076e15a478888c5071a2b8493080c5123211d43cb8ff489d7210c2c788790ad2069c2a280db11fa48042839003125a13fc27c890b123200e424784eb15c21f1429a885b019a110404a84b88b1f036c47e837509020fc2275c541091e13ac941831911890bc6374924285cf183417340bb8f022f2205ac36d1dca02d41d080bb05e1141e1d983b50112325c6f485071bed144681a84e50d460b9a1f8c0cb07e114261e0916288370ecc1da80890835141e02580750135036e24380da86130f4c93940db81b60c2443c44ed855e47ca1cac3cd072a198c96a851d0c7223dc7da44eb86ee0d5456f85bb0df5137e1e087a109a112d643f82d310bd12662b485470b110fc61da83b70ac220540e640db890e036c2c540e183460ee41db85170e76072a06dc5610dde0384374849910b6068c47383f1076e0ee45a3837501b6244477392ff11123be43bb8b0a81b7071447380db06ea0d5425a818326ba12b225ac37516d60c6c25a43f186ea1ccc3bc81cb095a060c0bf83b3076a0fc225ad2a3115912b61aa928c8933068c1dc83b70a820d843b887590e4e1ddc400873327764f0c8d886cb1f2604043318499095a04fc0bd928d11ae4e4446d44ad8d22072c1ba88ec8933040424c869111662c54465449987660ed40be817907e337a46fb8421192d0386243858d11ce0384108410b8a8a3e2a070c0e107e215c4374810b0986159428387a90fe21584496835503460ee41db8499168e40c4485449986ea16742cc88110e661de485181cb20f64a32085c6e901c2126448c83f10ae2003400284ad0a7a14243d587af0e321f7408584b51086242c08f885a896b0fc41d985990b260ed469e8d3b083e18546a144ad8aba0dd40d183b9076e) (ReplayFast.packedGroup 6 0x28dc67c8a828bf30ddc1ba8a0a81c70dd407145ef8eee3be42f6d2ff141105ae4b08bd5136205ac4d440b58a8e02d22f3c6e90bcb50646e845e18c7e177e3f085dc81bb02249474005800a0372007c005001d077600281dc8017001400545dd800a1eca2edc0050f6d175e00287b48ba700143e545cd800a1be22e2c005205d16661b683c0875725fc2cc83ab153516d685d816c8b074f4452343ab803e274c2a283610dde16d41d584870b62160c5048ab927a21ccc394907311be2aba1d5c5b50dde0e042a085c514122ae4553837d0ac64f440658089090230ac399829b0e520eac8d88a688b8b1bbc50483810ace1b8ca078681154e2a0c2b080cb011212041dd93c714d20a6c1d545b58dde15142b491af018a4664152858908fa121c5578aa7148a41cc04480b30b69170e5e885b59dc2039a2d8c545090e475a2d4cee317a1166654d9227003d118664280e688ab10c43068436852b0dac1e041b18a8246c200fcab512fe120c0d883550a721154230801f053a154c4608f470f7e1f241b98efd0f0201f4410839f0cc60c6c2cc8a68803f06c41aa853908aa118452288c106da1efc3e48efd0f023d8c4b0863900fa007c55c83770efe2f5414d8a690d320a5200fc96100fa09140d3801f14d20c6c8e4839f155e0a6c35090af007a1b822cec31b14d506c60d88a9a8b33494c1b582af23da0864355821f096b0614a01445588aa25fa23fc7bf0f92124495e4455836211840d384550d8615bc1c89061276a274c23f8171096a14ce7b588c088ff49745224171a67a3c940b84455834e1bc422a8ba5071a2a6c299847f11821efc3e487290f020d144b08a831e4a29a2299c99f0a7226f44ea84831182477c3e486470f02258458b89b088ff28bc5238aed118228643de87c9101a1e0429989610d024bcc51241b1956a118423f897f08421bac152856f1f221bac7e181e70c4e1bac241853913a629142a980b303622abc0f286c088ff25fc5b3847f05420d944e98f490a2f1efc460450b9ed21f3c80280b703e2137a283c0ab207512d6534834513a511fe522845588aa155455c446188c211fc4be8a99140e04741ba8a67095b4d745ea447f8a72282418f847e89570c64984447f88c22a6a071c37313dd035e83a85f90cdd009e29c802681ab20bc06b80d501c62a32230cab5141211fc15188f91ee611844bf447f92fe28245b3846108e72ae494089d288c3155c522845593a6496c99b931924be11f424286630c7213f455392d5155d109e7a487be88431bac28543478d022ee49868346883f0e3457081d5029606121e0c54723160e840268389064e028c82a43bb8ffa3e4a16ec36903ee0abc16e43b9920a4f3217bc37d03463be440682f70ed90c061b182af212a0c0215fc2af057d0ede2a08727100216d496843b5822e4fea184c2a11fed0c06399881121461a44340813b17710be63778ca484170f5c0e141398c1a0be206dc30109690016105800501b614ec0d083b9076e0d8418481388417036c2a9800506c2036c29d81a107720edc3b8820b0e4e1ef4400810117a215e478a86cd015611f43318639136504e628b876f07821cbc40487bf1e2a04e448543b382760c421c1c6a717710cf633d93ec864719ec58a43098aa6036a17ccf7b07de01ec5de420b800a06841dc83b70b8908061c1856d08e60eea0dcc09325720526046802c81d3055c0524009837204a419e830301d201ec21340058012001449240e18d02082a002c00510b500a60148776814b02dc05e802c800f152c0b280d1012a0c22002c201000a001c05283231085029696e853907720edc05283670292140427b80e105f221fc4598903123e068c2ab835b0ee2200420e86ca85f30a5c3758871174232942ab83c1117a1ccc7c9414986ce212414b86eb10762e842858ca50aa20f0440f88290e664112070c4550291029607088430a0213dc0a489190ade029434f848f059316dc27141499206029448f40e1a5ba14e41dc83b701c221fc42488ed1166068c2ab83750ee22192070d2dd01c214e41dc83b70592068c2ab877107821ddc3998149105a20ec76d9045099220a435080308593207c27b8870829313dc46d88a3063612b2070c539062204ec2a9887901c20dd4473400d86aa14e459e8820800f0804002853907660ee416480071222443c27d88b3001a240a003c2c9121614e41d983b909f613bc00388f5221e228c006c66d2392201c3cd84ab020215f2003c2c905f213bc27d85390b3a1664586869f00621a343fc908d0aa60d540bb83b307720ed41db800710d6443c43191c910021dc45c08b7b08421182003c00d000e0ee41db81a306ea1dc4070877702920bd41cd42f985f2107c586847f0aae0a5c433447f961a14e41dc83b7052e235c4338ee7221e068c44288930ee20d7c33688010d95107e17c88ed122215348bd8f6909f6436c05b8903021e0c36047923900590be62e18b59123e13bc48842c9a342239c08f85390592155c1ba92df01c10b260df832d059249842d4887e8593154c08f8539059206fc196924122f602dc1e682f910e2247c2b781eb03a90be627a88fc85930ecc1dc83b716f612f43b888ba800b0804186891909ea13bc27b8507000a175c2e98842800b246427b84ef09ea16c4773853907660ddc23f8b7b000a0f341648832800b))) (q (q (ReplayFast.packedGroup 6 0x198c2e58591087612f41e9865c88771d2421d84788b2318a42c8447994ca4f0c4ad443b89861b4434f90e725f600c406286470ca611e423d843b0bf617123a4c89d2786208a3a3cee713551a660aa869f25f6125e274864707b611ea22ec9f713ce4b4c4c5405d890601742b8848f0912383c378856b0d3e0c44271807f1aae42c202ec48300b90b265a089f680bb15c477382c90912383c378869f0ad601743d6864f09ce1a6428d852b092a125c0ac86f708ba3ffc05f86aa80bb15c4244805c8d3313a46ab88570d31139e27384e302b2355a3a2ca9714b24b4c4e1474189221efa38cc4891c0914460aa856d0a210b262418571091215b438c82c91c1d1c66241857109123b9c38c86f11c1d1c669368b0d0e3201760998d3f00ba381427d850112f11cfe3998ef90eee185239dc3d308651c8605884ba8593123c378869f05911c7e0d493e48e3b0c5440e471b928213f450146ab8d5602e40164719890a297c552905f151e1d8c4ba47178d86091441c470d8aae29ca310c6210d7904c69978f8f02611c2e9c286630b711a5e1b986968e13154c42947078ae22c02381c51b22651be619f92a08def190c32080788d571aac01646f5848a0a7c13946e58e2e15ea370c37b14e91b7601793a48d731abc4b2831512b51896310862500f107661c681d88d5f0c6418d8a5080d7041c03546ab87c242d2354d1c91529056e0ad91348d470a7c0fb808d248912961a784a48c7b056431e469980ea065a330c0750cc116ee2ab85bb0af11a5e2a9831910a519be1aa877e8cbb15b41c68f0103aa057c0c24655891e15245f9463d829e00b2199c14f021e0662004c36d0a960ccc00483a08c770c5c415461d803a004409a461389fa28f22edc97f09fa2aba0f7c53b063d07b60f681ef0bb5126e34b81e6876b124c1da40fb8cba03ec24d45ed86ea4d72282d0271a71007e3e4834f0a090016002829b0b7e007c82785ec8c1f0e1c904460b8c1e1aba2f6c60b1489007e2df80050536413c00f406d8a820f7c851401f8b7e001400f861304a20a6c54d8355122a28241ba8ee713a615040368ab919f20f7c54190a3243e4cfc34286891ec64e1431583378b961782036c38f0dd217b403691770e66193439480e50c8607ec19b461395c215a41c681d5019a07ac14d8093286a067c3148b8500aa05cc55345bf956a184c002861d05360e0448d85be8c3b341c309461586aa124494646138c262a6c55a8b5f141102ee46087bf0f92124405d411b871a09141b6811b006e137c0c281eb277a3c0201bc14b021e00da309c0050536007c3058a451dce2a6c55a89d311820d543df87c91e921e041978369252629a454184912369182e14e8a9a88e70d640da400588e617bc00246018b4a432a2ffc5450afe17e624384ea8bdf0a8c82745e78096067a2eec639268511ce00f800524522a6c1aa84730c1615141aa8569071a46fc78090030c2a031423e839d0ef21df43948713277603b408085dc88e70d5423985f90bce0e743bb8ef90c01179e77385f9157228245a78a4488e715a41c68f0103aa03340f5917b13a5001623980048b07048c0cc40059536160c0029369140d00162c18a9b003e179c55b837712260d5408e90c514ce1ddc3bc855f101a1ca477e86d92392192c3248aad0a1227440d0854116322f449dd8f15015a0b0400286f50ed9179e2f38373266a2a022f3c5e713a2150408e8a6706aa0e745878b2728721de43318639155a1ca45e893bb0156040490c45e7a2f60a0a2c1c5830bce2a6a2c1c583153614e41aa84830efe2ae22c1c01f153615bc788858306e62a0a2f3c59f1411046e1b6811a8b53177c83a458386aa20c41ce4473956a11cc2c18b67141229144e980b30906032c2d445db8b9a176a2eec083033d160e00f84730b0616fe29c88450f7e1ca44e9926b1489160e2a68f6922f616fc86d447387020d9415082a52732246c375847314110eae422873127cd09ee3948ef282d71d542ee40e38c7240ea00fc97f02d60eac00f827b01c6160c14e85f90bde4f8a2cec6390c39160e1aa8a470b3a17fc3bb8ef90b05038e5228355053a179c3bb8ef91122038c2f645e7873a2244071427b803e05ac1d585e7148a09ec30987790e524adc4e94613853a431455c427b8ad2069c0cd87c515c20314066829d04f61df438986130156106c5348ab910362aba30ec53d1ec5184e075847d218d179e522829d0bcd17fe1bb90c517aa0a7450c82bf13bd160e2c189de8b3b289451b89de84f70e7c862859c82d7007c1d5827b0c2605ac2ff460b8bf2182c1ce416b9dce069c58b86470c3a05aa31bd42b0079187655c83770abe2bb436c8a691022186e1b488a682d727541bb861b10321e040b5461b9e0e275230cc55f117d182e30587768c270eac00f827b0c2a3b9c309829b06aa2a0c4e98319111e150419d81f714d1184e00f83ab04f6184c30ac37706e62a12309c01f075609ec7738355073a1de477e87290eee203448a8ab91506274c2af91f50db2192c2a0833b278a3c5496886850c9218362e585d78cde1fbc2eb460b9df217e42f64601a5fe263a168c245053e4b9a13dc38f0ace1b0c12286e9112245dc91a869703ce190c13d86011eb509ee0d2836d01824a641a582d104f518061aa829b13a62a0c18c81fb111d17fe1aa8ab91412) (ReplayFast.packedGroup 6 0x9b6980826d1f691fee27b87f589de25e23f9c48524b5036e1eb83d501b51fc63df87ef8a0215da3f6c3690565189631286bc8563057415847eb8aa611e2123c24721691f9e33d8119892604643ff47e5853646da35dc53b06ee2c6206bc3770a7221ec27780d684930da40d38389055e2d249ab824901b10ace33d92af238e1b0435d82b31eb909ee3df827b1b95035e1aa8551073a2c3c0348777101a172c91886d90d06035a2d4c62b0b511e162a8837306aa14e418c87848fc7152438647e18a022d6a3aec37516a1005e2b590b10d3e193c164801684af15ac858869f03ca095a364c2a906ae1de4364875d05991f7619c82908fa3067c61c86c08b1f15242c746c98eee1de43b68efd0d911f360a69426872f0d6c336853d072e123427891f889cf18e47df43978cda4caa07fc32f01fd0b3e6a08d35030231f2165ccb7196a100465642b580fe05b2078c0f11f35099e15a811323a903462b680d0835f0dcc1a883970ef2068408182a9035d095e9f684e6835f1d7439481af05960b3c131825704cd0f9e27983e6875f0ebc93c45118a22499a3e5c3771e111b9e31381fb04750e2e1c586e68f77067c3dbc111024200b20f0c4b10d42079435d41df83be07843b647b58aca171a3d9cff51dee49e23d8c48f0a8615a43e28ae1019a197404a8c4f08351ebe2b4919e8f5b0e1c10980d91a5d12ee2a184ba8bd30d8456b428583ee3cc41428abf0bd10bf634582fc8f574d8c8fa4609a08a25fa149c31512610426499896902122552078c6091f1e0a4a007c0f1001d0bae1b682ea8e2f06941b687168f534e1c58b45938276164a37ac3690de91e8e3d191b08f0714e47b1427f8d4209fc3c1450d89ee15541bd868b05ee143460f479b86fa1e6a17bcff502820bda3d2c62b0c191e8e08192068f371a2c56543a38c8e0e8a3cbc551167d1e468228a208f1f04040948117031e04ec0ec478b87b613523c1c6eb074d1abe3578783073e46d414e8a2a8f130a74525478589ee214a3c1c351069e287a3bfc369048a249c4584775867e0cc417046f583ee1bd22ebc68106aa4d4436543b7a75a1efa17bc68b0f450b569d887bc84ab0df45aa421d8d0e175a0b4c37702c20d5499f82f704aa4b420b0c777076e4f8a093c6a7070e06941b5821d055e4c9c89a81690f0e01e40b081e927ba049c01682df04960b523adc375095505ee1a9853b0aae0dd43ad857710a605ec696440986a212aa144c409051223fa3b9c213046d1dbe1c38fee8eb70d4c3b7875b251a1c9c0c18af48edf3b741a9875b03124a323b5c06b14050bfe17f8a6289830d842604763930a13f4559417b82f62f5a3adc53b11691b7618d876285ab0b5436e46f986d21be23aac4ef0fe510261bf8408864f0e24193474f879a233a06ac37501a91d260128004868709141a14747870e4bca10ec38704391d161b088a08bc7178c4e544638abe118a386c36115e11bee1a986fa8e170dd45b543e989de0fa2155c3610555066e0d2819a8d1b0c643464705a2621efa13dc29b04f51a361a991b481a303440e9466f8a7219ba0b2c1651aad195e06f8c8e809308d411c8049013517362b593830d5a47c2012cd07004909ee77e91d104f5031e06480c70b9908561228f21048a1eec10a81e726a61aaa321c6c315c5139628d851909c917ee9a193d88b73123c2e285b9013517160258047097116e60388075239515d649c84fd139914be8a584e289830d6c4d544a7a05631f46478189192d0176297805c892f4d0c27143839636385c2538de885cb375c702818b19290a160fb932d1e61080e09d838282d3086c0b484c080bb14b4764834a80b314ec2ba402580b201743a9802480b32bfc02e932721621a7c0f3931f00ba42c499381e70cf2080c34f86c3071e4cf4368824506d2130c2b884830912190c172929704ea02e4142802d00b200c47058daf0ca617f434687f90ea23fe46eb447985fe3dac839445d8862012c21a443b89123b12164c48f09c601fc82c42c18a7217ea0b5c4830cad03561bb837313e9017602e80d50876125c29d88450f7e1ca4972810127f9035621d80d51dce05ac2a98483058214ec42287bd0f7e3be43ca872925a6117416480cb27ce2a5c3828a710ad604ec1cd42c18aa6120c4dd898b0a6e032c5a088450e1a1c144e187bd06f204ec2b58795073626ba0b5cee701aa10ec2a9848304a215c424b81a10a760d6442287bd0f7e1e543948efd25ca4b4c1a281b511a625a405684790e8a1b2c33186670cd60b040b58a710d4e16e20b5c37b121a1db4324864b02d5125e77380d5138110ee06a8a5687371ab424b938281ab120c02e8ee708760e6c2e2853b01aa21143df87c90e521e0476e92d3068a129408093fd127a31044f64699a7da2afc9fe45fb863e264a2e2c5390aa60c7c2bc87bf0f923bf43c09385094a198c4c486a726410e6e21d805d0b8a14ec42287bf0e523b7408093fd0a7621143df87290f921e04252834525a63bf43de87950aa60d3c2b885fb08f21a641bb849107351a6653f86a70e1517ee936895e8b8b14e421d88450f921e04252926d113d10ee773843b0b8a14ec06a89e88b8b2d7c4c3443b8e8e14ec42287bd0f2a154c02e843b08f216445374479a1ce031434c443b8a7621143df87291dba040477e87bd0f2a0d4c2a993851ec6)) (q (ReplayFast.packedGroup 6 0x4c9c34f8221216109fe2a9925e84fb4c9c34f90b1080e088698f81e6843f04444f14203875628820ffc4830b7507a60a3870a82e3198c3d3407780ee4fda088c38d003204440b090e7019a033c3db82e30eea05c411786bd0d821b6c110822b052105c600c81110242439a0b0c673050d048606680cf0f750446a0380190ae205c4088857d02c104460888121032a137a0b8c019071a501c0d38571033e0674088812103d606141258f010a4e05c437892a502d505c616c827c82c31bc40b540679e02092c8064021847608dc033817080330084184812b00323b9c4a0896f03de24e2095c02102561d2427b86c302c22e2c792416180423b9c010829f00320084012816f0e9213dc184836903d202ac0b0813f1abd058629c87970f7e1ca40b090ef0f0a26220f4c2451e6105867a4898a8257008418485710de24d242b8802106121bc400c81610256130c09f816f1acd058600c883302571d240104127834615dc3de8ef906fa344460f826508de1a42019c99524962792010c0210066080c29c831f12dd00860b08033221a045408092dd0406494c1b581a5035a049c29c8021113e0e1c157878703d20b8416f824b005a086c7dd81ff01b100862b884ab00424e4a093c16100664b7410181ad024e14e444f882527263be427e877712c22a52019c20302c204ac10f80050a7200cc4bc8b052546258c4ba8147090a1b3a019c75510461ef44c28ef9006620b210fc12b0406155c14b89850906009a095c20302c20064095800509ee04fc29c825516aa1e5c9c983210f7a1efc03e879f1dfa2c1401986cb1566198c60d8347162904ae0b08203035a0a5c09581270a72227c9c98b410ec5080e0b0836b034a0064a0392dd221a14e4080894113f61c6c50183550406154c50484530f0a1efc03e8799070e0abc924866305c2092c10f821b23ee3eec09d8681106d080e00c8941024e1a5c4f9416986e61c220b0c019040609fc29c894112a224e44b7835f06ea058477c8edb027605a44c28afd12c6182409d85570d3e0c44018897905560bd4946416986ea05840b4830112c509fe101827f067a14e420489d313820dd45aa44098a7205ec54d84f704aa4e4c55085d114e90cf600c827f0aa6264c4f18a0909ee497a13fc20304fe0cf44e084090d4e1d1a19ec5390aae130c0bd8479152a201433d93ed0f7e1fbc547427f8032264c270827f0fd6280a180c3870815080e00c9213040614e44c28b411281080e00c921306c6080c1808539067a276455c84f716664e4c3df88a715110cf629c825500090c064c98a091666207c41942038032484c27085570406276429c8479156619ec2a493ed0e1a1fc455542038032484c270855706fa14e41018479060216dc5208a290a921c3439988248407080c2808575067a271a101d3931a5a080c44f45b78a72006490984e10aae0c042db867b0a924fb438687330f7e20942bb850114f516de2ab84790a7229f441287330e52492a270c5391326283c2aa8479140619ec2a493ed0e1a1fc44ff44ab86ea155c09e84ab06322b641a884f70c2510262ab817b06ea227c20489a0880f15c4244883c87a33f8469242e1855e1dbc01782de8033006433d857105c204b41e842e18546190c17043d187a21bc408c82ec85c300642b882e107a21bc43f382ec87a3200c0b542e18cf604b2143c679050d0a267fa8962850f20ec0f38fc28473085c311823882730ffc75d4019803205ac1438629071a15b432e81d5012e04e20b5c57102d50a1e70d87fb0bb507f627b897882e3182c35f413987a210cc27086be803315c400c82af0432078c09c86f10ade439c2de828d071504e6157838d034e0d8c3c381e9162a25dc16f8fc9005e0a240e84019857a211c873857100321ad43148627080e00c42db848909060a340f38dd71c0a36bc6fa9327154629e200cc8471076418487380cd0ae205c4143805b25f6001409c88c900324ddc17180e50456093425392e309061fd438c41719076439c066856f0f8a066c830838d108605c426582ed0032217417182e104420cc414886db0572079a0b8c56f0336418442186c30f8a05c48739213047608e40fe828d0cba4bec09c80e50fb609320b8c38d034e00940b8483b8cf219cc358883a908f15c4a0386f08fb715c4971848909061f6c6e18e051e72259a421d3772576011c7e447fd928e3fd44a945dd8ffa25c2265c1fd27290cfe26590fc86730cfc2ee833890831d5457989cc907b120c702464386c64e6206dc48f034e1524321843d01b520ee0f392fa8c6318c4102413980fe04e241cc24b216920de2a887bd0f3e3ca4501403386c61b0c019483393e61434507482f8c5208ea416d04512c50c0e181819c905715243868adc90534b7c76d4827939a13ec4e3427f8ad61a7c19e848f0592138c7d38fbc80672bf4a0785bd04fe14a4019427b86aa0da429c827b08a5208e29c8b4082eb05d435086f080c70734007c063001e06ca398c4f70e6247320c1c18903063fa2237c4cb08dd207e45387be8e631cc456a481d9fea1a2c40986ff07d1197e32f82ba8cfb0f744a74139827243a497d45dd83fe19f2267cbd125a202ac2ee44639fea29d21f4c53b0342123427783e908c6133a40dc4ef24bd205609d8101275108062a690db04020702402ca950fc62a6a3fecff512b9) (ReplayFast.packedGroup 6 0x14dc4f491c904d620220f4c44d0971079601089e2829b053413341a9a43e191c1e44137826e07944e08137826e07bc010925d13c504de0d4813683cb497451941a9969626820cbc727100221ca091c1ab024502c635080b082e3123c12b415b862a07a209bc0211325038609b81a9096502c60e383870f9a00b2010c15b019e038406680b1004205c4141804b097a052e0a581e525f505c606780e1019a088a0add0e70041052e0f285a68247152429a843f0b1d038e1ea81e6804300840ad408b8386406c3a240038a72154427a800302e215ca010c0e10a120082033c52b01c50086033802101164974514408b82a603842b881230641019e07080210ae2048c44f8153064100862b880e10246008429d85510642052c0f58185107202ac24183b70af10086070822105d2130c005857100ce048c190802105be491c4d082df071a15c40a58b2d030a3c04180852327f612242418d970546022c1618ea104be39da045cd4f04be3532010c57101c2019c091838d04420ba42a484c3001606740cf8151029607ac0c28839087e3c0429181970ce2491c045830108ae1224314802086030a8c318419780164f6480d844d0906507a091c0130022048c1eb82690446122402290d680cf0384174800b032e0dbc18080670643137c089819880cf0e340d3814b03d6061432d80668603002c070836f0cee0e342a481a70ae2004c00a801102460f5c2c7865b0a561e1c32284570afa12220cbc0e105d2130c132819705bf0b7c26f811309261ffa16fc38d02962cb40c287ff0a463c020cbc0e104ca0b7c26f8113032d0b7e0708265071a0884005814b03d6061441c8f010906148c9ec901b079a11346cb8dd7062a0b144dc84f51d85099609183d70979088600589aa8407123c28840ff869e080a070c0e1006f45ec01b814b096a07aa01bc38d09be075408780370a4603fa0adc44f000903860ad80e104420b541328a2c85ab1bac988426581c205d692e89cc82b703841109335139a290429d8b1906e629f2070c22101c2463c873800b06de0e4499a90b10d3e0a2c02e903481c308841c8856f04ca056c00285510eaa1ef43df879f0e524b4c07082d482b709944e0853704420e442b7817503aa001409d815a84cb00142a884ef0eaa1efc394826525a6497c144c00b1439099600287550f7e3bf48e480050eaa1f243c082210016265c22c8373266a2692070c1d502760382110c26504424974520427da4ba290a132c9cd044314dc110828904ca0f2c969426584fa15541c6830105aa0b7c0a9926904ca1a0400285550eaa3db41f443018016463c92e8a1285bf002c16f925d14310b7e2aa800b09de497c40e8a1085ab002c002881b14250a26110853704fa155414492d30e521efc446428986ee14dc0058b19143909f629b800b07964b4c79d8a1e8443113c0028537089e154c0ba85770f7e3bf43de880d03720882132cb61061d090e340923e837349a4066815303720672110c00b239226b47fa89a4843f3fd477484a484070c543e5415b890615440ad417589de00120adc5730f7a1e7c070c0e11835049e7fa889e822320347fa807c815f1ef44068288813f198c990403388c6270a005c0190222002c0578033013e264a019c0190222002c2b8865526f219ec0928033072606647898071045e046436081751f7900ce00c8111001619ec09280af00662c544fd4033835a080c00c81110016195400285510a7602bc4fd9213024e1ef43df880d0e52056c7fa803284070064088800b0caa00142a880af024a27741919213024e276c16a8a0e801f20044048ef90e5a072c77c81a3039a077c00741b3800a1ef477c904500f902be2ab80af024f120c34740af8032002c09287bd1df220a400c800b0cf6049405785d1057e2c5455040af8032002c32a80050f7a3be482287bf024a056c0579213054628ac1c08363101a3be47cb8651042e049a0adc72924d6227a093c3390cea1dd2064c7c90f0211641b989f280170064887800a818f280c2778a08815f1e4451740ad86c21ca477e938d0365002e110821f0aae14e410185770f7a3be4005899d015a268c1be8c1f0d221a0409d913506e22662056c5570aee1ef43cf8ef9034609f40029045091a227c3b88afd027613442368f588017088410f85570a72080c2bb87bf0f7a07bc16f800b000a02b415780af070e464451a40af86c6229a056c5570aee1ef477c9045024e28aa005c2df043e07bc110853904060064261815b14660d8c2ab85770f7e3bf439487bd1df200640bb8f1525a20d845e890950b9602bc05682a7018e28ac511837d183e344413286910cca032400540c78aae15dc3df87bd03460de4696924f0c661db40a180c704850b7e10f81ef044214e41018a330aae15dc1c787bf0e5200641b191c30536120c92c80cb06423d6437288150365088616f838f043e155c29c82030aee1f243c0886924be1ef477c827d000a270482283630dd6470c44f94050b79080e10f85390602080c4ce84ef09f6267c4cd82211682268a101c55703de0cf4101800509de28b41b184830af207fc3df8379114e288a101c019052e13b4101433d9682292a180d25d05be0c04110882686030014170c4ef13990b7e10f925d0a720b665a089d8843f087c08882aba4ba264a143c0d50739056e353815a8443)))) (q (q (q (ReplayFast.packedGroup 6 0x2fe006857100ce038c87380cd20c204ec053831b0aa213dc083814b0f0a114c44f87c10f921a8416f81f121f61c943c0864f031e06441cf80bf0202022414e92a9133502fe1eb80bf0dee0cf2083c4f7063621043e08725020e063a08dc06b1399038e053806701c614ec0bd888104a61d241d540e3814e003416040a780ce14e408d83cb0689019e29c8137069e019c05390e701c6497446089510f7e11fc1468efd05360dcc36689630c7218da071c06701c504de03381c912dd019e01087490aa2029c2b88067069e04dc29d9335038e079c0a584830af21efc3948efd25ca11cc3668101015605920f3ca7d118206ce1b9828c82cb18e490c4137a66a227c00fc01f1181019e0e4811b06b614e42b881370a9223043df87291dfa17a423980670d9904de01081b30e91046e0e4800d1381038e0068938814f029c29c80e30e920c7c1af40e3814e154429c834f16be120c2bc87bf0e523bf436586cd0cc618e407192e508e60404055813681c700344c940a78392029c3a4802112dd029e0e489fb03920d6c29c81b3064623040ff87bf06f23bf48e7835b0a723bf436586630e52152400681c90ae2008413280a70162038c4d740a78172028c05340e38bd211cc020c52b0a0d00361cd83850ade05941a781a50d86010418d806b0236003429c85710f2e1e143df807d1dfa1a8416f86cb0d9a198c31c90fb01c60bb208dc351075901061c2856f034a1b0c1db854b0236001434f848f1f620c4402d86350082138a08dc3b7070a046c1cd8165052e14e41a785710aa2052c2418f710af20dcc3df807d1dfa1a8416f90fb0d9a079c31c83d505d90ede1c2811b12f20f8c8e443b3838e25e2006c005091e3ec421f800c87371d242a88165069e14e424185790f7e3bf436682d18c720b421c2c38502ca3b9c1cd835f06360eac1d6c831073d0eae14e89e2873700840b2855707360a5c2cf439b869e0c6c015870b076600121c2c385004a05945af876b06bd0e16002855102ca120c29c85790f7a3be40e3935914050dc60358a9482cb0694361839b0ade0dc434f805b070a3ec4188843f20fa001c0b2438586e200940e4838486e30e6c08d81c90ae200141b8896f0a720d6c46087bf0f863bf43c986cd0c720bb41e183cd0cfa2a3a176c14b067a02f41d5811705d90eae25f92a90a5612247d9411b823600821cdc1a50d860e6c1d5856b0d3e123c7d882c9087e025420d84471efd0eae0e4800507560c8e4fd832312dd0eae1cd8f8700410e6e0e48371004a0e160108a9500d625ba1b8c1c9036600121b1cee700410d4614e8a40852f0a744a840db8042252492f8932801b069c2b586c31f62036c28e8f7f0202198c00641c99ee60a5c0e4842105a90a5e0e48297000a078427b800b090615ec3de8ef9239a27a216ac00b1356497450e41e18042002c4ac41c985aa2d640f081770dd60a5c0e4800502de22046b3813f132507867b9835f00420a5c00286eb038e23044bc81e106a104de2b882bd243204da1afc02112810a0e99c828286a31ef43df8ef90e52411444f926b1451041e08389cc838302940e04347819611849f3433d8a3a40ea19cc733262e25420e4c38509621a840e4432980e205b2191c5390e610c0e6cc858d1a810c0633684ef095101ee7ce8d6f00f6074217bc01912b10b7e2b7838a85b32a542778a9a855744c4399428d86b21efca1887c88247048c2c740ad8a8202b2123c55b05ed08061b38200842b16943d6417584a205d2095c177025503f607e865e817302e412340c9851a0852047c4490789008604782ab0602008416c82ab0a7603240ba800b0ae2285442284830f7e12443758ea2859b11f416685788043008416c82ab0a76023c0ba82df06030f3429d88450a920b363df87291dfa0b3216fcb4114750b6604782ab0a76152416c80050aa60ca438687be85b3023c155853b0ae221543df8efd0e5215241b08bd10d9a17a4033c0ab00cd0086010817513c50aae0ba80c9011e46844d0417582ea0aac2ab848324b50b3626785e8855705d4064808f0aae468415589d90dd6120c29c85790f7e07fc77e83792696227c331884c8557208c0ba41e5a4ba26320bac0c9011e468401082aa82af3d34103408f811e2904087c10f0a6e023c064815716b20cf20abc08f051250e44d0410f83ca023e16c82cd019205d45ac83671566009c2a6917b1ed202dc24283a1154a043c186808f014a00140ce93a702ae29f216cc2cd0042280a0bac175059b03245b380c905be0b3414b81c700090b3692e82cd0a6e0b6216fc00b24ba26aa166c00b004227a4a1c89928587032c25042bb85762a7c13084dc8577392c57c8e8c84d70aec34d42678606067a12bc7411bb107261d68ca5065e1a720d9c1c71529009e2ab8026826f280c0e389e8819323043de82570192008409b87951df2120c2a989fb01964f9c0e4813b14ea15ac1cd413780420324002855113f61ef477c8257026e06cc06581c90276502212bc8c104ae03243de8ef927a22a8212bc02113f6032646080c900421ef477c935913c503265a580c884433be43bb84a483db0b3434281ec838f1d9c3aa40c9804204dc1a8829d0442120c2b885530a7219bc2bc8a0f14061efc064811f1dfa053435087830d96071c31c8663014a4862111c38f0d42168a110c00b0042) (ReplayFast.packedGroup 6 0xce00f810709ea008405c8d07000e271c06c84830b21009e00684f71309007e013801f00b601a42aa80330a7615dc3de87bf101a1ca41a2806702a601ac3f1800480d7003493587fc80cf155429d85770f7e1ca41a287bd101a001c006849117ba036c2ee8748806701a42aa8027003e016c00380330a720d6c03985770c721efc3e08efd0e4a1b2c33180670e92001424793ed0a923bfc9ec8aef0202406c02a812f0046030c08485cf00d60dec18b8c1f03261a04044927d03ca266a035c99905460aea033c01f00ce01a2019c55500b6001c006835b0a7215dc3de87bf0f92203477e87810d96198c03589af006624cc9c980051316123c32e83d727b101ae003811b120d01a6013801f00b601a405c853b02a601ac415800480d3009c00f805b001a022c29d80bd0e92001405b848f0d7215242f48a5d0ef201a44a940bd801a22045798965036625c2045c00706b6003449d89c3063614e405e405b820e016c12b8af280b7016c08380678aa214e42bb87bd101a049a02dc1070aa20084003800d136e14e42bb87bd0f9220343c084a51a0e00ca00fc02700ce04dc29d8359003e15542bb87bf0e523bf423992e5015604040a980731e2a18e4331808a803f009c033801f026e14ec0a9806b000a123c2a492830bd23f6c02d41538e920a841b2842715e504de01380b90aaa14e42bb87bd02a6484409b812b11aa00120a9c2a300cd04de033801f06b6009c05c85390aaa15dc3df8efd0212095409585490d96198c3de879f101a15540038ef104b61a0409d84d309162bba095c0071325007e00f8066821f054c2c183208213001c49c406b801a1544440925f12a5009e0038539004e15542bb87bf0f921ca43c0806b06b20d1423992e525a602ac087807309224adc31c8bc9129a0efc084410f803e14e401385550aee1efc0358491001a15c43788ea680d7001c01386fd1399009e006806b004e041c1808ab2804f01ac0138553021d01ae003800d139e01ac0e381071275046e18d8292821f1d24083853b0aee1efc394834525a6497c4a640d9800e270205ec007001a05a44db4027801a220401340b9800e02e205bc007001a270c13f8a34804f0c044bd401f9a0e0082003c01f01b202bc013812b017a02dc27b8501000a15b40038a5e816f043c05b811b004e231c144411b821e02dc1bb80bd01b2009c00f812b0e92143452790af2532045c0c280af012a09141c6821b09060a642bd86470a421ef2003d3fd076a001c09481d8821f036459d810e817b009c00f812b017a13f453140bd816e155408d8377017a1f243c08459003e1efc77e8027025628741b68245018221ec3f287828237007c095802701b202fc2aa854d02ee02f43de880d021e0d9c10090db0f9e0014808850d04b6293a087c01f0256009c52b40d98a72009c00f812b017e2d0400f812b004e27a205ec027003e04ac17f40b7804e007c09580be804f003400f802707260c6c2b8938a815f0334a01406982560034357402796ce0d6c013801f00d614e42aa806909ee14040028a95090615e43df8efd0d96107454740698ae20034378835b004e14e42aa85770f7e3bf4365866300d202bc54d93ed090610ea057c0270aaa007c2b8800d06b601cc31c85390aee1efc77e86cb0cc601a437888af04aa27ec2418a75015e40ec19e8439087a10fc1ea83d7088203640f88c551b0a0cfc76640af816e02f42aa85390aee1ef440681f1042648fc824803d06560c4a034c371003d019e0068706804f2d9c053401f86c601a401382f7003e258a013c48306c614e4033855512de01a40138579128202bc100800480d3019c1b1801902360ddc17b8ee7052e043c3bc8efd0a7219bc66a8069239211f424286630c7225e496a897482373b9c0f0848306c6019c4b780271282080408d83b30009046e1b3850a821f4f8c087839c80cf0d8c033410f869e2512083c749004103968e4897881c714cc1a240c9801a09f44e740bf801a29ba05cc00d13b1029e0068aa080cf00344c2405b801a250c4f5834500d622043948a0514161efc34c87e11401000e2428002808301042f44059801a2acc3b1810f09de1d22006c00d0016006402c805a80bb227c4f981ef14e9016e0068019001609141b4838f0d460a7c79889371ffe0324147405982c20a0a006c05b001a0d5429c8059143a0a745af89e90906154c7a3837305aa06b42a6889f0d4248fc111816302ba0cbc0e04059801a016c1aa85390e92154403389ab03de27a424185790f7e1ca477e8bd11dba1e0c41080ab020218e4331805d12b24184873878500b203345278a63041607c202ec00d0e92154429c80671356016c0f789e9090615e43df8efd0f0618e412688210cc61ca45e880ab0ade029c52783731ee20a6c89c942b00ba09da053c00d00ce26ac02d81ef266a27a2033c7490aa214e402d84830af21efc77e82d10f0501760fd80e500f20ae40ec8185017207aa00bd0b10c9a06943618fb1087e005a02dc00d0392295a006c06702ee003415e81c9014e0c6c071839120c2439c09d80bf0a76220408183450676094c3d180050e921cac19284fd00b649b41b7828b0ebe425c1a8805d0cc6041a05fc00d0392019c0bb80e321ce41841c881a7057a1b0c05f80050e92016c936815f06de0a2c02e834b0cb6046c083c54915dd)) (q (ReplayFast.packedGroup 6 0x4544399872700c6072a02cc003091e29b42b280db13d2150c24e817707260dd402c89ab06a61ba453785410ac6036206dc0db01c6080a06dc00314da001401389ab01b603a63778a5681b7038c10180da81c7000c53682690175036e001800506a629b48df8a4f0dd229bc2a080670cc6099405d40d9801e4544393887281af000c0648a6c81ab165c531402194ae205c39c931312b200844d5853f07bd033e06683268193151c78e8036818f1b143638078817b1ba405e80bf871e45da05ec49b246d02de6de8657199d02c62ac848d09e22c1a045c00313ad01a61a989e90a82003c96840379dce0164519803700b227ec013800500d2022c2b2810b02622d1402c81a314ae0d5c550837d00fa0aa40658a9511c619b48e48801100e3be4406876d0ebe073c851921f047e09040a2814305ea17d40f6408b801a01660138005089e009c002808b0a8e40dc05b8565021604c47738355168a02c41d589e900b20a1a05bc48f016d02c60458b45004e00142b2810b0262035477381ad01624d7450e84a5113d02c60458b45004e00142b2810b02620354430408b9dce009c002803302e2022c0018027000a2c34506408b86ea000c04593591df21ddc22c8a1b239228fa034c11f24820ccc0cc81590149019631e802d061a13a40ce83e507d500ce00183f0804f443c0349227004300840348ee7006e2d1452b89e9143a00cc537402180d2489c010402589e20a02010c069168a151c0108025219a01942c585231dce084405b80b1017a009a05bc547023e07a492040b1954201f454a89fb151e468c06583ae804b01a45a28021006e3b9c01281bf069a49042a3811f00d6198c0cc819f00e202942498335034a12e4223854f01621ac403e868b006102c6550807d062a056c05b406b8ffe12f4291844d0b0900960348ee7006e00845a28027017a0094034402780d6035403e8789062a0184013406b94ee2a5c058806b239102f603e82fd075603fa05dc569083d02e60c28ae0804b00845a28aa10d520444400402180d2008405c8069042245ec77380650a9e14941c391bf168a151c26192b904263c14012802d1f3a411c8c5824b02020cbc1a690490616461434080bb053602f43b9862707b2117c31c80bf018e0ddc77591f4818f05cc55540bf952a0e5c54740bd845a1f4205dc29102ae08ca05cc069004201a4261917b1dce46fc2a381a525723c14012802d208e462c21f832f070e084c824830b230a1ad490a82370bfe1f1a012d2b9004902de06a89f513ca0a7403940b1806e27f2034c00314da2d9c03440a3800606ea034c0a3001a000c01b80691419028e00180a307e1029e0018a48814745ec2a680b10446500c05189be81174dac400407386b60e6457d850f0d9101ae4008ef9208901a6001834f0aba056c5434067a7661b2a02ec00314d9016e001811c80b31de477e91c9140500fe0018a0c806717b45854021823e008482340278e2a2812012cf05014900860a680e90331007e0018ab08033000c55d400d80062a72005c38d03a2075406680cf0a4614643904007848a0da43bf803f04e5000e001800b0032041c12882bd0042009c06b829b000e1c1446040078a72009c01080030032041c2b8800d00160c243788025003e09241b48007113e1a2c15982e115a1009e0108003001600640128107061200342b885390de2009c1bd868b183e1fb416c40278006002c00c8309003e092453a402180060064083855100160094184800d0ae21bc401080b9004e0dcc13d87ed00b1009e001800b0032007c124800d1511007e00f8003001600641848571020e15440128369001a1bc4013803300b60ddc13d82b3018d016e013800300160c244fd40338256009e001800b00320c24013801f020e4e9c02e40278006002c122830906d200342b886f117462e943b7401f801a283c00f81ef0043000c0058309014d007e29c800300160c24003800d132a0c7c4e14003803e019c01385550066000c50e87f300b6297a001c027006600840018067093a1d2403581528043000c00f802106ca0a84013939900664a044f440038a72019c24e801f001a15c43788003004e1554019836100d228743a4806b0aee01cc3df86390e523bf49dd8bd11e2a0404055866303860f340b540038ae200343788067003e041c2a8803306c2016c0018a5e80d31aec52b4067803e019c01980270aaa007c03481530042497c50b8479128901a601980270aaa007c531847905ee00cc29c80270aaa15dc3df872906c201cc9dd8efd1e2a007c531849f24ea18b433285cb02ea120c4548a570c7e477c32585de80cf298c00f84fd09de041c4ac4033803e001c4d54027817e007e00f8033004e019c0348005011615243868516811701a43a4943901c649744a6406989ea13dc2aa80690ff501ae27a84f70aaa07f4034c97500b7152429d805a80cf009c2aa8033003e0d6c0338005000e042427e806900d614044e3406b8a724fb433188e880d3001c4e64067800e13dc49c40278066007c003800d00ce50e40138749000a032434c925d24fd019e003800d152224ec27b85010a720d6c00289c908ea4fb2019c0211a0e007c01980670042009405d810709ea0b640348a8e80cf00cc00f810709ea00340338aab00d3152429d81070aa2016a033c059003d016e1e682cd0729) (ReplayFast.packedGroup 6 0x9451986ef27f10096514802913c6291405380250e4e203401586e91fea292a015c10d014d00965148a45014e0094007871d1482150c900821f149500969dd802913c60094520867b023204b405c80a6804b0404053802913c615a4522810512a2066408581511f3a009451c4029948a029c0148a290a8a48049d38a4a8053029c4488a4b005200ac4d0805f146615041ef81a8805300ac4d0805f14662914053829b00da003c0308a291122292c1ba8029218901b605380bd145222443a38a4b0d0201b205ec0a706ea157482281471df23fa43bb8101218a4ddc05e8a4a80bf17bc053402b948a1574053802b14661bbc1b3922301fa32945258951145203dc3458a4107764b7402f402b948a009c015895080fb1a043a3402b86ea309439b8701014e00ac52592370c8e032c25085b1147100ae1ba8c250e6a1bfc399813f0aba00ac52084f3091a13440d18b4708d6464a015c375184a3be43bb8961005601f4582805e81fb009c52240f7814e1bbc1b39223194a292c3cd8a2881e726840818067014e278c07985432402292c1be856301ee291409f8fe881ef150c9008069149503ce4d080a700ce278c08182bd02ee04cc5208d4125a613cc27f87270e56291451c8ef90ebe03cc51482a9062e21ba079c8910d4e292c348813b21020b3c3818425206d019e05389a101fa03cc2a1806681e703cc07b89a081fb15a407989a1233e03de07b800524da2904514866d05520c5c5bb40f789e62902079c9a102060af40bb8d410266029c2a187af00cf48045258aed1465002e03390090cc604ec00540e98dd60062071c74f0a4a40c206ec5a125b1035609f814113e502c6216804b07b102b62338dfc80bb0bcc3298ac90d2600043fc87511ff1008670884c71bf1003e02e802113d202b43d78a570162003c527406389f244ba007c05d015a150c0318a69001e25649008a6f1fea3ba44b040b180ba02b40318a69001e256401089e90ad20e248188a5f00f613e414040ad81aa017401089e914c602b4537806314d21234007895909e60b4c52b8247149e0f041b68a1d0ad20e240ea815d02764ed41bb85470a7a0a7422c8b270eee408c05286390f3e0c9c0de80b100aa408452f40d594c6003c4ac806314d213cc4d5813315a502b601089e900ba1ba41c886c3001e25640318a6909e615a483093b51a3a03cc0568ad3135502b62b48547093203dc222904680c70174071805d0dd2017401089e900c626ac05687b114c502b602e802113d2018c4d582d314ae003c4ac926d149e0c64007895900ba00844f487d314be13fc6ec406394de00844f4805d24da293c1bd80e9001e256402e83190d1a1b5406a8778801f00844f480dd00ba00844f480591356018c0d0800f14c614f48df8a4f098612343748a6f0ab61a2c7fa80311022204c8768759015a1bfc5a18e1481bb113c534406380ba008408689e880b30b4c064400f804227a402e800f1515008602f89ab00ba018c52b837501ba016453486e914de4e9c2a08a4f01fa298c0108b19243e27e450e40fd80ba037403186e914de017c02c8a690aba295c1ba89ab115212740078959027e30948c987330e723bf440b92d11e2a47d431586530b96087206ec05d01ba29a4071c56527f103760318a5726b20374537806314ae017c4d587331dfa15042eb806c81bb01742b380e320821cd437f87370e0201742b3848714be032c06e86470dbe2f1c3409347149d038e031935914ad037639b87010585000e001850281b7000c4c040d980062a1a06bc0031551018e0018a6d00c629bc6db86470dc61bb406c800300be26ac2a0924b0e4e1e5477c8a6d0ace032c9f38a4f0d5a151453485890942121c52f406380be26ac1be80d712b2018c00792ff0e661ca495b80d9854a2872031ca6300be26ac031853f06fa0a9450e93732495035e0018a6d0dde0df402f89ab01964bfc39987370e6a1ca438987010dfe4eec080810514c64adc5e88a1d01560d945b48a5f01ba0a6c1d38b03149e04f406b8a690d16145206bc5430aca22942479391097223bc22085e2817f0d74266405f800603645368547233a29a406c805f14de4e9c52780bf241a295a05fc05f14de035c4ac837d184a1ce440b80bf21450366001805f14de0df406b895914da03645348c250e72205c37790a314ae02fe34080be81b3017c53780d712b2018c52b8355146e293c3539359017f017c53780d712b20d5451b8a4f1df21ce43bb8817218a487c14d83a280bf000c536805f05e229a202fc00300be298c536922314ae035c4ac86e906ea2b2c34080be80bf000c536922314ae035c4ac8891149e0c641aa854701b229a43ae829d143a1c5c05e836d01fa4a1402f40d980060bc453640d781ae009c53440d7800629b42b285c701ad01a61be85630b2e204439990a303961a042c94059800629b42b289ab14ae1ba4537805914c6150c2479151032d01664d5854106a60dd4454806d07be2c6490f85f500b2293c99f86851e2a4b4433485a880b315041ba8b1919f22872007c003093a05dc53688a901b627a402c80050aba009c4d5806314ae0dd41a986e900d229bc2a0806d001e0f7c34386831e2a1e9490f406380061bbc53640598006036c4f48a6d0a8612740bb88a90aca123c02c8a570dda468453789ab098215042b1837d0bd2))) (q (q (ReplayFast.packedGroup 6 0x203414e856900e600147fa8a7b07120a549da9055018a003c8e48aa5204a11f407580ab015e106a039c377001615a49368a7b12ea066c18c87b114be1c54552400980123b9c4e3400980120ddc007836903ee028414d83b9050900260058393001203244e3809500e629ec67c89fe80e750e4039800a812b002400583930192271ca1c91bf14f601ce10f84a500e61de2004c00912ea27fc1bb8ec717a9002600583770012001410f8a7b0b320252004c3770016002404b80b5138d025e2a0833b287225ca004c377001202564e38541067625d2045c2bf001d00ce18c837706aa2ba40194073954e165c55240638a8217a202bc4c71bfd013681b800a808302f4005403f8b0a002a01bc565001500ce37d86d5117e019c30386530c561a24306401f8cca0ab402b40198a8e411c1d093ab00de075a00bc5630e1500360be870a8017028c020801f014e0d5c02680d90016036c00b803f027a0de40d1800d062e0aa415183810dd600648c986910c8e1ccc39a876505f6465c3ab401f81460034074800b009a036406d8017007e04f41bc800d00820c5c15491930d22191c39a876505f608245be40178146005c375800c802f0064020800b01b6013406c855f06f6003459d808b002e1a0407f86d6802f0064005800d0082036c02680d9115e16fc151855f0ada0dec59d808b06b2040c0d08317055250e40d88541158a007c3938db30c7220343b6825905920b5c36c823d014e191c8d2836504f10036020800d009a03641b9800b01b62f543bb8ef9006e002c06d804d01b201040068033014e0a7418b81af0116028c1b98bd50ef61c9437880730c7615bc331801f002e16fc0a080952552018c06b409581461bc42b7800b01b6013406c8041001a00cc053829d062e06bc045863b003e005c2df80af06e62f543bd87250f1e04a408b809509f2076485f807f01ae016e31483cd086500ce1c6800d0016036c020804d01b20dcc01985bf115e00642b78ae90c76022c175801e8067013406c800d06e6010400580db0ada00cc574863b0116005c00f404180b6003a01bd359007d002e00580a30dd6016c02680d9001a0dcc007803705520c54252808b23fe181c3bc8541003e18e499285490081002e02680d90032025c2df8ff510321e0404f82a30015027e02680d9001a016c252800e8017006404b85bf004e027c1c6804d01b23fd44088efd0e52022c7fb8d07074a003c053834d055202cc8cd85410d96007c0db82c70015027e02680d9274e00fa04bc04d01b200641bd8097089e00fc2b1809f001a0a8c1c0891b01160734399872925024adc053409f809a036402d92e90442003a04bc0c50196499c01f404d80b6003c026803f012e003404f803701161cfc9ac409f809a00fc04b800d06ea016c00784ad01b5025e04f80970115027e051804d007e1bac00c85410546484494087272496029a04bc36706fe3d5a026c097266a025c02681670b9a4f4a026c0db00b6003c04b804d001a0c6c2b785bf0d420e2c32686dd003e052c87d862501ae12248648481127d013659d804c812f025c04f804d01b5027e04b808b00b6003c087811a809b49b40264097967600ca026c1770b7e022c051805b001e040c04b808901ae013404f80f301fb356c0c08dd881e7016c282409f8116003c081817705d20c6c0c5817f001a1bac04f933b158a124400c86810cd6199c40887a10ab61b4c26a80fd0c5617dc813830703ba352a026c09702ee16fc026803f0b5e04fc079404d812e022406b80830116016c0078103014616fc082813b023e01340c594390dd618a404f8491003e0064340873b0f42156c3c5404d8276022406b805b001e040c1ac83e7003e0f4c0268d38823f022c02d800f02060d64006831b1a720f9c02a804d80a601346e98d91199e02cc88f41058116028c08290610de1041602d800f014616fc07e80ff90221ca40d840fd8dd600642ad825a813f027c99d40978116016c0078103014616fc07e831b001a50e400f86eb2676124400c866310221c8c2ad80ff04b605dc2df813b031a13e406b809707a64c8431484bd0fd2504a07fc0a30dd600642ad808b00b6003c081817704b604ec813818d09f212f41e680d681fb022c02d800f020605dc69c8c8f008e409c1a0812e81ef03dc07f80fd020a32ba08ec0c70d35046ea1c801e80bb17f402e411183123752084c78d0b0d041e0fb827517da28c41f0410581fe0ff465d40ff81ee03f420983fb196103f620b8415027103de1658cb50832100c75b40ad815a347a079cd5f0316356a05ec51b225102e60c58d5e80fb0b3c03e8179030e357a03ecc9702fa3202036c703206d019e1bb87aa80c302ec57080930241017e1b382f8805719ec9c8402986ea4aac9754025948a00a44f18025014e46fc4a8802b1466017c14a89a11122292c2ad806114824f14393880d00cd01861578219014e0a544d091bf12a200ac5198891149619ec158812d005a0184033c07d23e90186408872917a202ac01e883880bf029c4488a4b237e25440158a3306ee156c1c4800f00be0f041978bd50eee20348fa86810b45017e05391bf12a203cc007402b814e1bbc59d83a900ce003a012ca290052278c52280a7004a268459d820f14661ba45258355043e3fd4007881924661e048f08950804b029c01489e30ad2) (ReplayFast.packedGroup 6 0x43423e8093010607848ca8f8f07d61af42d685a101ba19fc0af8f61005a1aac0d584d9268606640558101022608d414d80ef0e221c4c394877d218a270405f8a3283c3026407f814481bb00dc07984430e3e00b40d5849501ba1d4c96d412381420322089c0370d7a494416d80e0821b00dc2478f7f0226048a07fc10d0452444c0f08dad01fe00c20f0c6b51c0503fe261868105e617f4106874d0f721a4c32980ff0d6e37fa02ecd8f1b4e01746e641dd81e606d20ecc1450d6a13a20ebca33016627020eac3ab13f506ae07981ab1e6d07461a98f1e839f270498c8a32839b011c32e40f781e60132005c0f70015072e87b800a825b04b4005417982f2002a0b1c163001505960b2800a83934fd400541c7877a002a0b5c16b0015021e043800a824f049c00540e981d2002a015c02b001501b6036800a81ff03fc00540198032002a071c0e300150186030800a80d701ac005406980d2002a05dc0bb0015070e30f800a838309bc00541bf95c2002a0ddc7d3001506de8c5800a836b467400541b3a062002a0d8d025001506be2a1800a835b159c00541a98ad2002a0cdc6e90015065e2c3800a8327160400541918afe002a0c7c547001504de6fa81371bf1052e0a581531c0d0636900800a83171ac41f64187801614c41a4852d0a4e147c2fc41859bb2356c2638dd4830701d4874417f899235b205cc0b902fd005e1aa80168027004c0088045083505fe64083c701f902e604180fd02fe02e20c0d3c917a105e6038817882574d5c095417d9fea00120bdc0b51d0501562208055095e40b20bcc543013616e446441759122002a07bc0f721a1051e17186f92249031e0638c971bd2051c6fb40c7818e00240ab8de482e739cc73a81431cf1057e7ff8f9f08bd04b62c084ea822311a4232410da2263752072c07f202a129a06bcd3d022237da060cc9702a6324a051cc9901ae325a042c089192d00361bb83530019017e01e80a312c6017c4b78377001603042b4883f010a254422c87770ef204344068efd12723fd40cd897f001e1ec4072408580be25bc0518963107e3b9c1228939021a1294042800e821b157c1bb87770ef220343948efd23ea1b6434285f50c92033a042c05f12de431414d80848147030493680c10abe017c4b7837712fe043486292310eee1de43be86870d06203438986d90c92028a067cf1525a24adc19b40a392fe03041c4800b014611f424380b520aa01ec06780c51bee03b40ad80090b3625e2051cefd0e5220fc00590c71272028c78a92d1256e25e433485e0821b00d407540c18182250401e805f12de2d2c67c8950818300f402f896f06aa258c368894127a22d2c77c89510eee09142528287001e0a6c1558f31018224e202fc00b0dde00f4005805f127204344a0812d06724f42086c10d001504b62a28097233a00144c28941025a4e9c8dd89f912c504b6065894082531104257403d812e261201ac29f068604b4109803d285600d431186f6820702d46e040df9b8a13146e040d782be3242063cc9302863242043c1992722457c25d4027804e001202cc103016a37d2028c29b22610096005838d034e0a6c2b48ae1017649840498025048a07e406b80050dce20bc11c819f04ce015464682770c82110c37b85450cb204a4028803100a7324c2628c9680a30a6c06f808700a2335c66e869519a1009614d904f071a498405d8093002a2b848df8059034e0a6c0308239033e099c1b780530476189c063826b0c0220d401240b7828a01542f34051810602dc6ea8051028e374a064c0c9001505c632e8ffe8217042c00540fd81fa323a0b6c5af261616d20b5c4871f6905a6251838280af385c02b8d62828b05146fc8e11028637aa0b3c0b51bed05160a2815302be37920a2cdf7028a37a20b2d19d02c7146c3819195077902f670884c91ac101b62b280bd063a01b2010c0211ac10026207800882c31044004415f881a0022043c0870011057627c800882b713c40044159880a00220abc4030011054e200800882a30ffc004414d87fa00220a5c3fb0011051e1fc8008828b0fdc004414387ea00220a0c3f3001104e620c8008826f104c00440d79f32035a097c5f30fbd033e0678ae0825b16cc10a40fb89b603ea058c5d9016104ae06388968253031c11341278a8e411c023880e801b158c2a08183001a2b7a090c5af204d047e54a800f2872270208dc47b0a2611da08bd059091e14ba087c4ff001104262c5800a820b121c00540ff8aca0422044c0890011017e59d8941019603fc02f87b50f660012081c481001103fe911898480bf017c4b140f78a8a40da079c545001502060058611010215947bd40eb852e25ba074c0712736415c0b640db9f3a35bc0ce8982805f00bc8ab84411f6103660c4818b1a92461465040d79ef2427c14740b587ba0022057c3b1015e338c12f8cf4815f09741308e46814f10d407b8008814715242a083610e523bf42f481b525a214ac27340098012028676c809f8dde002a004ca8f00122aac04bd22900150256178800a810b3cc40fb80ab010a3bb2039c62f0015002603989ff16960e4c0058095138e0324004835512964f4451b8ef90e7229ec3bb8817218a0a6c0d4409580120ddc2a08b19147101ce0048a3900160ddc22c87790e524adc4e3839301921df43898efd0eee)) (q (ReplayFast.packedGroup 6 0x18747bd8f7d0c423e72011c01700be00dc011807d009b43448898603084a115435e4023802e00dc1f793211add005e00b8037000a013c00b8037000a008c0c581088047014c00b805f006e00140d4806102120fb402b86b520520614053843108ba0f3c0118133026a3b9c7f08207009a367a011c061021200dc002801707da1ad4053805300be40a422e80910352078c9ed80231fc203d489280c303863ff40464061802e00dc002810907da1ad40364053802e00dc00280530a460fb408486b10d6a4fac0364053802e00dc002804f8322018200bc017009e014c0c881a900be00dc00285190a46026409091850cf643cc36084290109026601b81a90a463dfc253842b0081014e02781a9002e00dc2d7805f00a619ec813809880a700dc00281a90a461ffc8c282e5014e072c9f5803102ba027c029404f8352005c01b85af00be3f240278099835200dc1e880d700b61da404c818908ce344a04cc4671a09016e5618e04809f064404c805e802f016c0528105009e016c0528037035202a4314816f230a0f4402f80050d82035c3b484f31406005c54a404f806e06a4054918500b602943148431079e0ca407c816f0b5e017c0028519015a1ac478b910d2216035c018804f098a0c0c00740ad8d7e424418286a50cfe14a41b5811c8153016c05281050c52029a052c037035216bc02080c7205a00ea02dc0370352016c020805f000a02160ae8084813f05446fb405b835200dc291805b230a4fea04cc0370352386c06c8de28117280c0cd809914fa005e1ba819b013e2acc00b805f019227342a08b1919f2290200bc19b1566005c18d808a802f066c559856306aa005c033813b0485026609e8319002e2aca046c08d08e1023e06281be811b0444056408795120c64046404589e6001200ac015008a049a035ca4b053a2a82032c05f00820514114822f000a0574032830f00d61ad43598eb11ca63a9c75e8e6d1dae010c497406b85d20c3c6bf8d7b1af235a46b886b3008641945758d8880cb00140ae8145045208bc118816f00f235fc6bd8d751ad235c40a080430baa360c8c0874b1f56165489d8d8708a2331202ec1a5089a06dc86c836b0252023a023c983211100be04c800321a200140bd802f0006434402e402f805e000c002402f805e130c8678102805f10bc26190cf02121ad406f80308017002c0ce401f803e3762005c099001500861a981d126de283a005c00b07b600bc868400b80060014023806b000600141f68199008e002c00180050326064401c81450042019422085350252485a035c6b507d9011e04c804680c3386c0308e02808f011c8688005016a380a030c4c71acd011e01781b507b61392016c0f3007d00ae7bb8125035e1e741eb804717ea4de433d8c5b00563ef47898199007e08ac3ba806b0232122c0028681027601c423e802d216a031403080870c1e191c05a855909ae046a02ecdc102a6371a01dc03b00b9011e789822f26f1007e6ad81850992444c301845500610076079815d01fa05dc0028037007e007c81480472112198400e89831baa203c0a18a26803300640238895285a1fda051c1a9285a026c0e9801d01d102768a584230fed024e7fc817f1cc1023655989d90daa2a82036c08d029601b2046c1371bed01661b080cb0a7a068c1be93d123761ccc32586490e523bf431986cb0cca033a026c2c5001d002e079804d000a002c02c407981aa2a0c09e8a0880db38440a68e0480cb2e2c0a98b8280bb326470881571bf101062d78fd28013028c004813902c237a2004ce11001237aa01dc0c1027205646fb401f806e06bc2dc4003805e0f6c01b80f30216000c24785c50392070401c80a88007077404f801f005e0f6c0ee800303b1007e01d801f03b900ee0a78071032a029486c401f805e0f6c00181450452130c35a86b70062007c118822f00ba05ca00fc037005e0f6c00181450d6a138c020847d032a1adc0b4813102aa053c09d8f4f012a007c0498064803f280c04186270c4601e4127801f0c8e3e548c9934314fe02ac1a3401f910645141a88639039d000e0798037009a110401c871f00960524017804b016247a41ec91571e1e03cc026844d088200e4046806d000617c40a985c10c2e366466b929f1c25000e05481990d0203cc01b85c1012a3d3400180c901c1000e04e802f07b6071c24584c302ee443c0a38d9b1c3a33646b08e211c22376c5c78e1f03b6098c0f9803b0bee18ac4d0873d0e86460c1b086f30ba63e84177801f000502a601b863d09b606aa036c04b00d902360798037013e065a017c03701e6065c04f802f015202640468093006e03cc026844d088200e438f8839005900be05f808d1f3e02bc064802e815f023405480d30132024c01b80f3009a065c096848f01f601b60588f0f0d7900be01b80bf011a3e7c0498171018a025405480d30132058c03681650332112c017812d21a600e424780e101620f643a986bd0b821a048ca80dd044a02bc6e081d5237a292a06ecdf91b5a37540978d5c817f07349bd40a98126197404a80ff01ee11f404c808d012600dc04180f3007204340918113028a46541f586bd0b5a168406e867f02be3d8401686ab035610fc07880a909b202ac0cc8101053603bc38889d914961ca405f41138246023404c80f701fe028401b80f30072) (ReplayFast.packedGroup 6 0x18001000a063c01f8123002e009c085805d00be001c00580092296031a005c12300263f4a003c0010112063c01f8197024640a400e8b63002619840ec8064800b00040c7803f0246005c01381bb00ba0062001c0a1000e000c04b8aa08007001c0018005002e002c4ec819b0bc9002e012803d13b206340398095009a01144e640058002001c001810b000a002c01e800d005e113c01b8231016e02ea006c001089e00dc0d38017004e067c01d80c701e6015401f400b800a005c0bb802901e6063404485410302094c059800f0ea6292a002c001002e009c0508025007a03cc00f818d000a01ac01a8fc7151205e41b98014800f000c00b802700160034012800700be008c00f8011000b000404481a7192e323c0ae810f06322d8c002926d0072045c53e401180460094010801b002201bc06880a28043008c012805f05361b449d5809b0096000400b8027003e0e34010804f028a3d3c24b82290c46189c82687dc8053000404481b100b6011c64a4007800e008e000810a800f009414d8007004300047c78fc70f8a452c024400781420a6c00b8021000a008c0448007037e03140eb85c2800f49b405086e10112000400b80a1037e1f1432e80c5019a07e415b88110e224dfc073868101560704003811e8047009402f40218142009400b8027016a37dc0ae801f01d600c401a868b12b9007e00080f3032e042c35a801f05ce483a00fc00101e600fc08581a700760514220804b0a6a50b405184db03a5003600080030016042c000800d034e005c013801f01060224079803f0042008c227819f006e04a406340238112017a010c05f089e00a4002803702b6059a00fc00d002e028400f808f01da1c3c406805f0372113c2318004803f005c0c080ab0a8202840bb808f01da1c443948efd20e64eec8d88f1525a204043318639094e40a4038809b0096132c2fd8a52801b06841bb835326de1ddc3bc880d03be1ca477e937f003e3c1a005c003001600340dc8025218a1ddc44f880d089e05f2006c0010006002c00b835500be3f1c0df813b018a00349b7877d0e2603b40858088802f000423e802c801b0d541c6855f06ee069c14d829d134200d4122889f0632258403386190eee1a2c3238761000a0a4410482170faa0bec00782a7264e04aa005c0a11381000e05080031382005c0018993001a4f440658b4b0e663be48dd89a106aa3bf43bb864726de0a6c0058cf900ee227c9d384a5000a003c0a7802b0dea008c2ce89cc8007003400b8021014227ec43a83770a822c6400187270e5e2034405937f1e0e3c5496885f50b96194c2d44003800202844fd83770a822c644f193bb0202042c0cf800321a2001405a8df702b6280c015800f043e50cc3d489f2804306841be93d101960d8439991bb237a18cc3948efd003f192c3248f150ca6033a00bc017012e276200bc0a1012e2a84507837525fe2d2c77c8a4b0eee010c14d8020801b028402f800d002e2a844ec8a0f0a820d841ba856125fe2d2c19d875b0e66292c007861b1511003602f80a1001a27044c98355169628dc00f400d80be028400689fb10ea0ddc2a08aed0abe2c64007803313c60b744f9400d8002028402f800d00b2010454a400d8002017c0068e1b00b2022c020c069036600140ae8040802f066c04a8175000a05bc00b4037800200da01cc00101e600fc01c803b001213648aa404f800a057403d8166809b386c0c98e04803b02246ec8c8f112a0072020c089038a04fc64b80411abd00de4f08d6f03a5006600c8009013a031a00bc4c3002d00561c980868027004c00a402981422a52013c187170d008e1b48106802f01e46b340018142008c01b8001004e06a44c98023006e00140d481ad141e27ec1bb85411632278c00b89f30d16087c7fa9231001e014440840178352008c4fd81ad141e0ddc2a08b1913c6153c29485270a32148c792800f287250cc50186d900c6191c3bc80172189008e01b8001004e06b4011800515422764065935916960d4c52580290536010e77c87770e661854155800e804700dc1be8001004e1464291802313824bfc399804300c62a52021c001006e009c02c89c0804700dc00293a706fa068c000802701964bfc5a591bb237a1ccc324864b0d061ca477e83550c66033c00fc89f19f2268200bcb170755000600f8001002e020401b85250a32148c01190d10c06109421b84b721e616ac0b580e304e2081413682348047005c02f80370352039405c401f802e017c01b860522263dec03f80b88003005c000801f00460004021801700be00dc25380db13063dec7be86208087005c02f80370352443408a82b50172007e01b804c8003008c00b805f006e06a4000910d022a0ad405c807503c5000601180170102017c01b8005035200042d7816f00fe0ad41f78d6f1f923eec7bd84a7065a16ac301842527122b349f8816d08b5000605c82bd010200dc0d490d12226180c2128455086e00c42f580bd2052007c16d93db1fc2367c2e493970fb21f5c7d58f0b03ea000402180928047017c02981332052008c00b803700fe013a029c05f00a6129c029910b06620cb428c81bd002e020401b81a903064fcc14c40538046005c01b861d009f3dec2d685a10cfd008e00b80370046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30547 : (runProg 6 (evenMask 217) (s30547,get4 s30547 0) p30547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h62 h64 h72 h80 h84 h87 h92 h102 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z5276,Z926,Z926⟩,⟨Z1826,(R Z6496 u92 92),Z1826,Z1826⟩,⟨(R u113 Z2602 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4318,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1177 87),Z5693,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z6764 u16 16) u80 80),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2999,(R Z7651 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z459,Z4586,Z459,Z459⟩,⟨Z1400,Z6106,Z1400,Z1400⟩,⟨Z2260,(R Z7030 u64 64),Z2260,Z2260⟩,Z3335⟩,⟨⟨Z574,(R (R Z5047 u56 56) u120 120),Z574,Z574⟩,⟨(R u93 (R u87 Z1581 87) 93),(R (R Z6313 u16 16) u80 80),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨Z2475,(R Z7369 u64 64),Z2475,Z2475⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4062,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),Z5443,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1848,(R Z6542 u108 108),Z1848,Z1848⟩,⟨(R u124 Z2662 124),(R (R Z7476 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z200 1),Z4446,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1229 87),(R (R Z5749 u56 56) u120 120),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2150,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2150,Z2150⟩,⟨(R u124 Z3032 124),(R Z7707 u92 92),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z499,Z4692,Z499,Z499⟩,⟨(R u29 Z1468 29),(R (R Z6173 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3430⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5098 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4106 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1051 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1951 102),Z6586,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2770 102),(R (R Z7521 u64 64) u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4497 u56 56) u120 120),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1317,(R (R Z5969 u16 16) u80 80),Z1317,Z1317⟩,⟨(R Z2188 u108 108),(R Z6882 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7797 u108 108),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z522,(R (R Z4933 u56 56) u120 120),Z522,Z522⟩,⟨(R u93 Z1494 93),Z6218,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3491⟩,⟨⟨(R Z721 u80 80),(R (R Z5144 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6386,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R (R Z7425 u16 16) u80 80),Z2522,Z2522⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4202,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,Z5616,Z1111,Z1111⟩,⟨(R u102 Z1976 102),(R Z6644 u108 108),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2942,(R Z7590 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z366 8),Z4536,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1356 u92 92),Z6036,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2235,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2235,Z2235⟩,Z3259⟩,⟨⟨Z554,Z4996,Z554,Z554⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6276,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7301 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5217,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,Z6436,Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z936,(R (R Z5299 u56 56) u120 120),Z936,Z936⟩,⟨Z1830,(R (R Z6508 u92 92) u108 108),Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z159 8),Z4343,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1186 87),(R (R Z5704 u56 56) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6779 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3017,Z7665,Z3017,Z3017⟩⟩,⟨⟨Z478,(R (R Z4658 u56 56) u120 120),Z478,Z478⟩,⟨(R Z1407 u92 92),Z6122,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2268 u60 60),(R Z7061 u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3352⟩,⟨⟨Z581,Z5061,Z581,Z581⟩,⟨(R u93 Z1591 93),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2485 u80 80),(R Z7380 u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4075,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1025 84),(R (R Z5450 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1856,Z6552,Z1856,Z1856⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7481 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z244,(R (R Z4453 u56 56) u120 120),Z244,Z244⟩,⟨(R u29 Z1255 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,(R Z6828 u64 64),Z2159,Z2159⟩,⟨Z3037,(R Z7740 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z503,Z4706,Z503,Z503⟩,⟨(R u29 Z1475 29),Z6182,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R Z7120 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5121,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1655 u80 80) u92 92),Z6352,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2510 113),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4119,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1961 102),(R Z6600 u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u39 Z2801 39),(R Z7538 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u8 Z305 8),Z4510,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1327,Z5980,Z1327,Z1327⟩,⟨Z2199,(R (R Z6932 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7814 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z536,Z4955,Z536,Z536⟩,⟨(R u93 Z1498 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3498⟩,⟨⟨(R Z746 u16 16),Z5156,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1736,(R Z6400 u64 64),Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R (R Z7429 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4214,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1133,(R (R Z5639 u56 56) u120 120),Z1133,Z1133⟩,⟨(R u39 Z1987 39),Z6664,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 Z2963 62),(R Z7613 u108 108),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u8 Z376 8),(R (R Z4540 u56 56) u120 120),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1360,Z6048,Z1360,Z1360⟩,⟨(R Z2239 u108 108),(R Z6958 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z558,Z5005,Z558,Z558⟩,⟨(R u93 Z1531 93),(R Z6290 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z7313 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3582⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5243 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),(R Z6448 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,(R (R (R Z7446 u16 16) u80 80) u108 108),Z2574,Z2574⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),Z5431,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,(R Z6518 u92 92),Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R (R (R Z7468 u16 16) u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z177 84),Z4426,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1196 87),Z5732,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z2115 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3022 u60 60),(R Z7670 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z488,Z4671,Z488,Z488⟩,⟨(R Z1411 u92 92),Z6138,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2302 45),(R (R Z7070 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3393⟩,⟨⟨(R Z590 u16 16),Z5068,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4082,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1034 84),Z5459,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1865 u108 108),Z6564,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z259 8),Z4466,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u93 Z1286 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2179,Z6850,Z2179,Z2179⟩,⟨(R u124 Z3079 124),(R (R Z7753 u64 64) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z507,Z4909,Z507,Z507⟩,⟨(R u93 Z1486 93),(R Z6190 u92 92),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R Z7154 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460⟩,⟨⟨(R Z693 u16 16),Z5132,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1659,(R Z6360 u92 92),Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4151,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z5597,Z1095,Z1095⟩,⟨(R u102 Z1966 102),Z6620,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7550 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4515,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,(R Z6004 u108 108),Z1341,Z1341⟩,⟨Z2211,(R (R Z6936 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3211,(R Z7824 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z543,(R (R Z4962 u56 56) u120 120),Z543,Z543⟩,⟨(R u29 Z1502 29),Z6244,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z7271 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3506⟩,⟨⟨(R Z771 u80 80),Z5178,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u102 Z1751 102),Z6414,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2530 49),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4231,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z5656,Z1140,Z1140⟩,⟨(R u39 Z1996 39),Z6704,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2975 124),(R Z7631 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4563,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R Z6074 u108 108),Z1368,Z1368⟩,⟨Z2244,Z6979,Z2244,Z2244⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z562,Z5011,Z562,Z562⟩,⟨Z1553,(R (R Z6298 u16 16) u80 80),Z1553,Z1553⟩,⟨Z2435,(R Z7325 u108 108),Z2435,Z2435⟩,Z3595⟩,⟨⟨(R Z905 u20 20),Z5253,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1818,Z6460,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z5437,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1838,(R Z6528 u92 92),Z1838,Z1838⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (R Z7472 u16 16) u80 80) u108 108),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u84 Z187 84),Z4430,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1200 87),Z5738,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 Z2128 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3028 124),(R Z7687 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z495,(R (R Z4679 u56 56) u120 120),Z495,Z495⟩,⟨Z1419,Z6156,Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3413⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5090,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1628 u64 64),(R (R Z6338 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2497 49),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4098,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z5469 u56 56) u120 120),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1871,(R Z6574 u108 108),Z1871,Z1871⟩,⟨Z2734,(R Z7505 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z283 102),Z4476,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1299 93),(R (R Z5859 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2184 u108 108),(R Z6862 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7775 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z511,(R (R Z4917 u56 56) u120 120),Z511,Z511⟩,⟨(R u93 Z1490 93),Z6204,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3465⟩,⟨⟨Z714,Z5138,Z714,Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6374 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3741⟩⟩,⟨⟨⟨Z88,(R (R Z4174 u56 56) u120 120),Z88,Z88⟩,⟨Z1102,Z5607,Z1102,Z1102⟩,⟨(R u102 Z1972 102),(R Z6628 u64 64),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2927 113),(R Z7571 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4528,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1352,Z6024,Z1352,Z1352⟩,⟨Z2230,(R (R Z6940 u16 16) u80 80),Z2230,Z2230⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z547,(R (R Z4987 u56 56) u120 120),Z547,Z547⟩,⟨(R u29 Z1506 29),Z6260,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7295 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3525⟩,⟨⟨Z776,(R (R Z5189 u56 56) u120 120),Z776,Z776⟩,⟨Z1762,(R Z6421 u108 108),Z1762,Z1762⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4239 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1145,Z5666,Z1145,Z1145⟩,⟨(R u39 Z2001 39),Z6729,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z2987 124),(R (R Z7636 u92 92) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4572,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z6096,Z1380,Z1380⟩,⟨Z2251,(R Z7015 u64 64),Z2251,Z2251⟩,Z3325⟩,⟨⟨Z567,(R (R Z5038 u56 56) u120 120),Z567,Z567⟩,⟨(R u29 Z1565 29),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7346 u92 92) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3615⟩,⟨⟨(R u84 Z921 84),Z5263,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1822,Z6476,Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z927,(R (R Z5294 u56 56) u120 120),Z927,Z927⟩,⟨Z1827,(R Z6500 u92 92),Z1827,Z1827⟩,⟨(R u113 Z2603 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z141,Z4322,Z141,Z141⟩,⟨(R u87 Z1180 87),(R (R Z5694 u56 56) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6766,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z3011,(R Z7653 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z471,Z4587,Z471,Z471⟩,⟨Z1403,(R (R Z6110 u16 16) u80 80),Z1403,Z1403⟩,⟨(R Z2265 u60 60),(R Z7035 u64 64),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3337⟩,⟨⟨Z575,Z5050,Z575,Z575⟩,⟨(R u93 Z1582 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u108 108),(R Z7370 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4069,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),Z5447,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1850,(R Z6544 u108 108),Z1850,Z1850⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7477 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4447,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5768,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2151,(R Z6805 u64 64),Z2151,Z2151⟩,⟨(R u124 Z3033 124),(R (R Z7711 u64 64) u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z500,(R (R Z4694 u56 56) u120 120),Z500,Z500⟩,⟨(R u29 Z1471 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R Z7088 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3433⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5101,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1641,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1641,Z1641⟩,⟨(R u113 Z2507 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4107 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1065 u23 23),Z5493,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u102 Z1953 102),Z6588,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2779 102),(R Z7524 u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4498 u56 56) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1321,(R (R Z5970 u16 16) u80 80),Z1321,Z1321⟩,⟨Z2189,(R (R Z6902 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7800 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z524,Z4936,Z524,Z524⟩,⟨(R u93 Z1495 93),Z6220,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3493⟩,⟨⟨Z722,Z5147,Z722,Z722⟩,⟨Z1712,Z6392,Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R (R Z7426 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4203,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R (R Z5634 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u39 Z1978 39),(R Z6648 u108 108),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2946,(R Z7596 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4537 u56 56) u120 120),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1357 u92 92),Z6040,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2236 u108 108),Z6950,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3260⟩,⟨⟨Z555,(R (R Z4998 u56 56) u120 120),Z555,Z555⟩,⟨(R u93 Z1527 93),Z6280,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),(R (R Z7304 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5218 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,Z6440,Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z957 u20 20) u23 23),Z5302,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1831,(R Z6510 u92 92),Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4354 u56 56) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1190 87),Z5710,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2083,(R (R Z6780 u16 16) u80 80),Z2083,Z2083⟩,⟨Z3018,(R Z7666 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z481,(R (R Z4659 u56 56) u120 120),Z481,Z481⟩,⟨(R Z1408 u92 92),(R Z6126 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2297 45),(R Z7067 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3357⟩,⟨⟨Z585,Z5062,Z585,Z585⟩,⟨(R u93 Z1592 93),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7382 u64 64) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4078,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1027 84),Z5453,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1857,Z6554,Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,(R (R Z4454 u56 56) u120 120),Z247,Z247⟩,⟨(R u29 Z1266 29),(R (R Z5785 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2161,(R Z6847 u64 64),Z2161,Z2161⟩,⟨Z3042,(R Z7747 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z504,(R (R Z4718 u56 56) u120 120),Z504,Z504⟩,⟨(R (R u29 Z1483 29) u61 61),Z6184,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),(R Z7136 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5123 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1656 u80 80),Z6354,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2511 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4138,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R Z5505 u56 56) u120 120),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u102 Z1962 102),(R Z6602 u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u39 Z2804 39),(R Z7547 u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4511,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1328,(R Z5988 u92 92),Z1328,Z1328⟩,⟨Z2205,(R (R Z6933 u16 16) u80 80),Z2205,Z2205⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7816 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z539,Z4956,Z539,Z539⟩,⟨(R u93 Z1499 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),(R Z7220 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3500⟩,⟨⟨(R Z747 u16 16),Z5173,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1737 u38 38),(R Z6406 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2527 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4215,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1134,Z5642,Z1134,Z1134⟩,⟨(R u39 Z1989 39),Z6668,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u62 Z2964 62),(R Z7615 u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4550,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1362,Z6052,Z1362,Z1362⟩,⟨(R Z2240 u108 108),(R Z6970 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3297 124)⟩,⟨⟨Z559,Z5006,Z559,Z559⟩,⟨(R u93 Z1532 93),(R Z6292 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z7320,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3585⟩,⟨⟨Z883,Z5246,Z883,Z883⟩,⟨(R Z1814 u103 103),(R Z6450 u92 92),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R (R Z7447 u16 16) u80 80),Z2575,Z2575⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 (R u84 Z967 84) 87),Z5432,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1835,(R Z6522 u92 92),Z1835,Z1835⟩,⟨Z2628,(R (R (R Z7469 u16 16) u80 80) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u84 Z181 84),Z4427,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1197 87),Z5733,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z2116 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3023 u60 60),(R Z7671 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z489,Z4673,Z489,Z489⟩,⟨Z1412,(R Z6142 u108 108),Z1412,Z1412⟩,⟨(R u45 Z2303 45),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3395⟩,⟨⟨(R Z591 u16 16),(R (R Z5069 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1606,(R (R Z6328 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2493 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z5460 u56 56) u120 120),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1868 u108 108),(R Z6568 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),(R Z7494 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4467,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1287 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,(R Z6855 u64 64),Z2180,Z2180⟩,⟨(R u124 Z3080 124),(R Z7767 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z508,Z4910,Z508,Z508⟩,⟨(R u93 Z1487 93),(R Z6192 u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R (R Z7157 u64 64) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩,⟨⟨(R Z694 u16 16),Z5133,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6364,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4152,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,Z5601,Z1096,Z1096⟩,⟨(R u102 Z1968 102),Z6624,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2895 49),(R (R Z7551 u64 64) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z354 8),Z4525,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1343,Z6008,Z1343,Z1343⟩,⟨Z2212,(R (R Z6937 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7826 u64 64) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z544,Z4965,Z544,Z544⟩,⟨(R u29 Z1503 29),(R Z6250 u92 92),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7277 u64 64) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3517⟩,⟨⟨(R Z772 u80 80),(R (R Z5179 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1753,Z6416,Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4234,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1142,Z5658,Z1142,Z1142⟩,⟨(R u39 Z1998 39),(R Z6706 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2976 124),(R Z7633 u92 92),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4566,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z6076 u108 108),Z1369,Z1369⟩,⟨Z2246,(R Z6981 u64 64),Z2246,Z2246⟩,Z3318⟩,⟨⟨Z563,Z5014,Z563,Z563⟩,⟨(R u29 Z1554 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u64 64),(R Z7332 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3596⟩,⟨⟨(R Z906 u20 20),(R (R Z5254 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1819,Z6462,Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4050,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z979 87),Z5438,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1840,Z6534,Z1840,Z1840⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z189 u72 72),Z4431,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1201,(R (R Z5739 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2133,(R (R Z6788 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u124 Z3029 124),(R (R Z7690 u92 92) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z496,(R (R Z4680 u56 56) u120 120),Z496,Z496⟩,⟨Z1425,(R Z6166 u64 64),Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3417⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5092,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6340 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4099,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1041 84) u92 92),Z5472,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6576 u108 108),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u62 Z2743 62),Z7509,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z290,Z4490,Z290,Z290⟩,⟨Z1304,(R (R Z5865 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2185 u108 108),(R Z6863 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7776 u108 108),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z512,Z4920,Z512,Z512⟩,⟨(R u93 Z1491 93),(R Z6208 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3467⟩,⟨⟨(R Z718 u80 80),Z5141,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6376 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4175 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1105,Z5610,Z1105,Z1105⟩,⟨(R u102 Z1973 102),(R Z6630 u108 108),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2928 113),Z7576,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4531,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1353,(R Z6025 u64 64),Z1353,Z1353⟩,⟨Z2231,(R (R Z6941 u16 16) u80 80),Z2231,Z2231⟩,Z3242⟩,⟨⟨Z548,Z4990,Z548,Z548⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6264,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2394 45),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5210,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,(R Z6424 u108 108),Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4240 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,(R (R Z5668 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u39 Z2002 39),(R Z6730 u64 64),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2988 124),(R Z7641 u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4574 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R Z6098 u64 64),Z1381,Z1381⟩,⟨Z2253,(R Z7017 u108 108),Z2253,Z2253⟩,Z3328⟩,⟨⟨Z568,Z5041,Z568,Z568⟩,⟨(R u29 Z1566 29),(R (R Z6309 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7355 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3616⟩,⟨⟨(R u84 Z922 84),(R (R Z5264 u56 56) u120 120),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1823,Z6478,Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z929,Z5297,Z929,Z929⟩,⟨Z1828,(R Z6502 u92 92),Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z146 8),Z4327,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1181 87),Z5697,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u8 Z2048 8),Z6770,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z3012,Z7655,Z3012,Z3012⟩⟩,⟨⟨Z472,Z4588,Z472,Z472⟩,⟨Z1405,Z6114,Z1405,Z1405⟩,⟨(R Z2266 u60 60),(R (R Z7038 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3339⟩,⟨⟨Z579,(R (R Z5053 u56 56) u120 120),Z579,Z579⟩,⟨(R u93 Z1583 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7376 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4070,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1021 84),Z5448,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1851,Z6546,Z1851,Z1851⟩,⟨(R u124 Z2668 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4450,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1238 84),(R (R Z5770 u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2152,Z6809,Z2152,Z2152⟩,⟨(R u124 Z3034 124),(R (R Z7713 u92 92) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z501,(R (R Z4695 u56 56) u120 120),Z501,Z501⟩,⟨(R u29 Z1473 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z7099,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5115,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2508 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4108 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z5495 u56 56) u120 120),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u102 Z1954 102),Z6592,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7530 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z300,(R (R Z4499 u56 56) u120 120),Z300,Z300⟩,⟨Z1322,(R (R Z5972 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2197,(R Z6925 u108 108),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7802 u64 64) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z529,Z4953,Z529,Z529⟩,⟨(R u93 Z1496 93),Z6224,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7199 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3495⟩,⟨⟨Z724,Z5150,Z724,Z724⟩,⟨(R Z1733 u38 38),Z6396,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2524 49),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4210,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1116,Z5637,Z1116,Z1116⟩,⟨(R u39 Z1983 39),(R (R Z6650 u64 64) u108 108),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u62 Z2952 62),(R Z7604 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4538 u56 56) u120 120),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1358,(R (R Z6042 u16 16) u80 80),Z1358,Z1358⟩,⟨(R Z2237 u108 108),(R Z6952 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3261⟩,⟨⟨Z556,Z5001,Z556,Z556⟩,⟨(R u93 Z1528 93),Z6284,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5221,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1811,Z6444,Z1811,Z1811⟩,⟨(R u113 Z2557 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z5303 u56 56) u120 120),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1832,(R Z6512 u92 92),Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4356 u56 56) u120 120),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1193 87),Z5712,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z2084 45),(R (R Z6781 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3020 u60 60),(R Z7668 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z483,(R (R Z4660 u56 56) u120 120),Z483,Z483⟩,⟨(R Z1409 u92 92),Z6130,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2298 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3359⟩,⟨⟨(R Z587 u16 16),Z5063,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7398 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4079,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1028 84),Z5457,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1860,Z6556,Z1860,Z1860⟩,⟨(R u49 Z2687 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z249 8),(R (R Z4455 u56 56) u120 120),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u29 Z1267 29),Z5838,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2170,Z6848,Z2170,Z2170⟩,⟨Z3044,(R Z7749 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z505,(R (R Z4719 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1484 93),Z6186,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z7150,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3456⟩,⟨⟨Z671,Z5126,Z671,Z671⟩,⟨(R (R Z1657 u80 80) u92 92),Z6356,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2512 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5588,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u102 Z1963 102),(R Z6604 u108 108),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u87 Z2828 87),(R Z7548 u108 108),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z340 87),Z4512,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1329,Z5992,Z1329,Z1329⟩,⟨Z2209,(R (R Z6934 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7817 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z541,Z4959,Z541,Z541⟩,⟨Z1500,Z6238,Z1500,Z1500⟩,⟨(R u109 (R u102 Z2364 102) 109),Z7230,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3503⟩,⟨⟨(R Z748 u16 16),(R (R Z5174 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 Z1749 102),(R Z6408 u92 92),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2528 49),(R (R Z7431 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4227,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1137,(R (R Z5643 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u39 Z1990 39),Z6680,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u62 Z2965 62),(R (R Z7617 u64 64) u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4551,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1365,Z6056,Z1365,Z1365⟩,⟨Z2241,Z6973,Z2241,Z2241⟩,Z3300⟩,⟨⟨Z560,Z5007,Z560,Z560⟩,⟨(R u93 Z1534 93),(R (R Z6293 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z7322,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3589⟩,⟨⟨Z900,Z5251,Z900,Z900⟩,⟨Z1815,Z6454,Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u84 Z968 84) 87),Z5433,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1836,(R Z6524 u92 92),Z1836,Z1836⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7470 u16 16) u80 80) u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z182,Z4428,Z182,Z182⟩,⟨(R u87 Z1198 87),(R (R Z5734 u56 56) u120 120),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z2121 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3024 u60 60),(R (R Z7672 u64 64) u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z491,(R (R Z4677 u56 56) u120 120),Z491,Z491⟩,⟨Z1414,(R Z6144 u108 108),Z1414,Z1414⟩,⟨(R u45 Z2306 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3397⟩,⟨⟨Z593,Z5072,Z593,Z593⟩,⟨Z1617,(R (R Z6330 u16 16) u80 80),Z1617,Z1617⟩,⟨(R u49 Z2494 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z5463,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1869 u108 108),Z6570,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),(R Z7500 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z281,Z4474,Z281,Z281⟩,⟨(R u93 Z1292 93),(R (R Z5853 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,(R Z6856 u108 108),Z2182,Z2182⟩,⟨(R u124 Z3083 124),(R Z7769 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z509,Z4911,Z509,Z509⟩,⟨(R u93 Z1488 93),Z6200,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨(R Z695 u16 16),(R (R Z5134 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6366,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4162,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1099,Z5603,Z1099,Z1099⟩,⟨(R u102 Z1969 102),(R Z6625 u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2916 u61 61),(R Z7567 u92 92),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u8 Z356 8),Z4526,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1350,Z6012,Z1350,Z1350⟩,⟨Z2214,(R (R Z6938 u16 16) u80 80),Z2214,Z2214⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7829 u64 64) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z545,Z4980,Z545,Z545⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6252 u92 92),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2385 45),(R Z7291 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3521⟩,⟨⟨(R Z773 u80 80),Z5182,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1755 102),Z6418,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2532 49),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4237 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1143,(R (R Z5659 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u39 Z1999 39),(R Z6708 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2982,(R Z7634 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),Z4567,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,Z6084,Z1370,Z1370⟩,⟨Z2247,Z7004,Z2247,Z2247⟩,Z3323⟩,⟨⟨Z564,(R (R Z5017 u56 56) u120 120),Z564,Z564⟩,⟨(R u29 Z1556 29),(R (R Z6302 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),(R Z7336 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3613⟩,⟨⟨(R Z907 u20 20),Z5257,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1820,(R Z6466 u108 108),Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z980 87),(R (R Z5439 u56 56) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1845,Z6536,Z1845,Z1845⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7474 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z194,Z4441,Z194,Z194⟩,⟨(R u8 Z1215 8),(R (R Z5743 u56 56) u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2136,(R (R Z6790 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3030 124),(R (R Z7696 u64 64) u92 92),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z497,Z4690,Z497,Z497⟩,⟨(R (R Z1437 u20 20) u60 60),Z6170,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3422⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5095,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6342 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2502 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,Z5488,Z1042,Z1042⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6580,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u62 Z2752 62),(R Z7511 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u102 Z291 102),Z4491,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1307,(R (R Z5894 u16 16) u80 80),Z1307,Z1307⟩,⟨(R Z2186 u108 108),(R (R Z6868 u64 64) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z7781 u64 64) u108 108),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z518,Z4930,Z518,Z518⟩,⟨(R u93 Z1492 93),Z6212,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7193 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3488⟩,⟨⟨(R Z719 u80 80),Z5142,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6378,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4176 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1107,Z5611,Z1107,Z1107⟩,⟨(R u102 Z1974 102),(R Z6632 u108 108),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u113 Z2933 113),(R Z7577 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4532,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1354 u92 92),(R Z6026 u64 64),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2232,(R (R Z6943 u16 16) u80 80),Z2232,Z2232⟩,Z3254⟩,⟨⟨Z550,Z4991,Z550,Z550⟩,⟨(R u29 Z1508 29),(R Z6268 u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5211,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1770 39),Z6428,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4250,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1147,(R (R Z5689 u56 56) u120 120),Z1147,Z1147⟩,⟨Z2030,(R (R Z6749 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2992,(R (R Z7642 u64 64) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4575 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R Z6100 u64 64),Z1383,Z1383⟩,⟨Z2255,(R Z7018 u108 108),Z2255,Z2255⟩,Z3331⟩,⟨⟨Z569,Z5042,Z569,Z569⟩,⟨(R u29 Z1569 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7361 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3617⟩,⟨⟨(R u84 Z923 84),Z5267,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1824,(R Z6490 u64 64),Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z934,Z5298,Z934,Z934⟩,⟨Z1829,(R (R Z6506 u92 92) u108 108),Z1829,Z1829⟩,⟨(R u113 Z2612 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z148 8),Z4331,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u87 Z1184 87),(R (R Z5698 u56 56) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u102 Z2067 102),(R Z6778 u64 64),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3016,(R Z7659 u64 64),Z3016,Z3016⟩⟩,⟨⟨Z475,Z4656,Z475,Z475⟩,⟨Z1406,Z6116,Z1406,Z1406⟩,⟨(R Z2267 u60 60),(R (R Z7053 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3351⟩,⟨⟨Z580,Z5060,Z580,Z580⟩,⟨(R u93 (R u87 Z1590 87) 93),(R (R Z6320 u16 16) u80 80),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7378 u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4074,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1022 84),Z5449,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1854,Z6548,Z1854,Z1854⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7480 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4452,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5775 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2156,(R Z6817 u64 64),Z2156,Z2156⟩,⟨(R u124 Z3035 124),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z502,(R (R Z4696 u56 56) u120 120),Z502,Z502⟩,⟨(R u29 Z1474 29),Z6180,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z7110,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3451⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5117,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1654 u92 92),Z6350,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2509 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4118,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),Z5498,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1957 102),Z6596,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2787,Z7534,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4500 u56 56) u120 120),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1323,Z5976,Z1323,Z1323⟩,⟨Z2198,(R Z6931 u64 64),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7807 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z531,Z4954,Z531,Z531⟩,⟨(R u93 Z1497 93),Z6228,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3496⟩,⟨⟨(R Z745 u16 16),(R (R Z5153 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1735 u38 38),(R Z6398 u64 64),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2525 49),(R (R Z7428 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4211,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1117,Z5638,Z1117,Z1117⟩,⟨(R u39 Z1984 39),(R (R Z6652 u64 64) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u62 Z2953 62),(R Z7611 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4539 u56 56) u120 120),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1359 u92 92),(R (R Z6044 u16 16) u80 80),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2238 u108 108),Z6956,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3263⟩,⟨⟨Z557,Z5002,Z557,Z557⟩,⟨(R u93 Z1529 93),Z6288,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5236,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),(R Z6446 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z5309 u56 56) u120 120),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1833,(R Z6516 u92 92),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z176,Z4422,Z176,Z176⟩,⟨(R u87 Z1195 87),(R (R Z5713 u56 56) u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z2110 109),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3021 u60 60),(R Z7669 u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z486,Z4670,Z486,Z486⟩,⟨(R Z1410 u92 92),Z6134,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3392⟩,⟨⟨(R Z588 u16 16),Z5067,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 (R u87 Z1594 87) 93),(R (R Z6325 u16 16) u80 80),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u49 Z2490 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3644⟩⟩,⟨⟨⟨Z35,Z4080,Z35,Z35⟩,⟨(R u84 Z1031 84),Z5458,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1863,Z6560,Z1863,Z1863⟩,⟨(R u49 Z2688 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z4456 u56 56) u120 120),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u93 Z1281 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,(R Z6849 u108 108),Z2171,Z2171⟩,⟨Z3051,(R Z7751 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z506,(R (R Z4720 u56 56) u120 120),Z506,Z506⟩,⟨(R u93 Z1485 93),Z6188,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R Z7151 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3458⟩,⟨⟨(R Z692 u16 16),Z5127,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z6358 u92 92),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2513 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4148,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u102 Z1964 102),Z6614,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u87 Z2831 87),(R Z7549 u108 108),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z343 87),Z4514,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1330,Z5996,Z1330,Z1330⟩,⟨Z2210,(R (R (R Z6935 u16 16) u80 80) u92 92),Z2210,Z2210⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7819 u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z542,Z4961,Z542,Z542⟩,⟨(R u29 Z1501 29),Z6240,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z7267,Z2382,Z2382⟩,Z3505⟩,⟨⟨Z750,Z5177,Z750,Z750⟩,⟨(R u102 Z1750 102),Z6412,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2529 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4230,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,(R (R Z5649 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u39 Z1993 39),Z6692,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2970 u60 60),(R Z7626 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4552,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1366,Z6068,Z1366,Z1366⟩,⟨Z2243,(R Z6975 u108 108),Z2243,Z2243⟩,(R u124 Z3309 124)⟩,⟨⟨Z561,(R (R Z5008 u56 56) u120 120),Z561,Z561⟩,⟨(R Z1552 u126 126),(R (R Z6296 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2424 109),Z7323,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3591⟩,⟨⟨Z901,Z5252,Z901,Z901⟩,⟨(R Z1817 u103 103),Z6458,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u84 Z969 84) 87),Z5436,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1837,(R Z6526 u92 92),Z1837,Z1837⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z7471 u16 16) u80 80) u108 108),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u84 Z183 84),Z4429,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1199 87),Z5737,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z2122 109),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),(R Z7686 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z492,(R (R Z4678 u56 56) u120 120),Z492,Z492⟩,⟨Z1416,Z6154,Z1416,Z1416⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7073 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3399⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5089,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1627 u16 16),(R (R Z6332 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2496 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1039 84) u92 92),Z5468,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R Z1870 u108 108),Z6572,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,Z7503,Z2731,Z2731⟩⟩,⟨⟨(R u102 Z282 102),Z4475,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1293 93),Z5856,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2183 u108 108),Z6857,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3089 124),Z7770,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z510,Z4916,Z510,Z510⟩,⟨(R u93 Z1489 93),Z6202,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z7189 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464⟩,⟨⟨Z696,Z5137,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6368,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4172,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R (R Z5604 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u102 Z1971 102),(R Z6626 u64 64),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2921 113),Z7570,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4527,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1351,Z6020,Z1351,Z1351⟩,⟨Z2215,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2215,Z2215⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7831 u64 64) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z546,Z4981,Z546,Z546⟩,⟨(R u29 Z1505 29),Z6256,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3524⟩,⟨⟨(R Z774 u80 80),(R (R Z5183 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1756 102),Z6420,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2549 113),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4238 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1144,Z5662,Z1144,Z1144⟩,⟨(R u39 Z2000 39),(R (R Z6716 u16 16) u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u124 Z2986 124),(R Z7635 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4568,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z6092,Z1376,Z1376⟩,⟨Z2249,(R Z7008 u64 64),Z2249,Z2249⟩,Z3324⟩,⟨⟨Z565,Z5037,Z565,Z565⟩,⟨(R u29 Z1557 29),(R (R Z6304 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7341,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R u84 Z920 84),Z5261,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1821,(R Z6468 u108 108),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1016 84),Z5442,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1847,Z6538,Z1847,Z1847⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7475 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4442,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z5746,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2146,(R (R Z6791 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u124 Z3031 124),(R Z7697 u92 92),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z498,Z4691,Z498,Z498⟩,⟨(R (R Z1439 u20 20) u60 60),Z6172,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3427⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5096,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6344 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4105 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1050 29),Z5489,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6584,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7515 u92 92) u108 108),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z292 102),Z4496,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1316,Z5968,Z1316,Z1316⟩,⟨Z2187,(R Z6877 u64 64),Z2187,Z2187⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z7795 u64 64),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z519,Z4932,Z519,Z519⟩,⟨(R u93 Z1493 93),Z6216,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),(R (R Z7194 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3489⟩,⟨⟨(R Z720 u80 80),Z5143,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6384,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4187,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1108,(R (R Z5613 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u102 Z1975 102),(R Z6636 u108 108),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2939 113),(R (R Z7581 u92 92) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4534,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1355 u92 92),(R Z6028 u64 64),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2233,(R (R Z6944 u16 16) u80 80),Z2233,Z2233⟩,Z3258⟩,⟨⟨Z551,Z4995,Z551,Z551⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6272,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5216,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1782 39),Z6432,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2554 113),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4251,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u87 Z1175 87),Z5692,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u39 Z2035 39),(R Z6763 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2997 u126 126),(R Z7645 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z455,(R (R Z4576 u56 56) u120 120),Z455,Z455⟩,⟨Z1386,Z6102,Z1386,Z1386⟩,⟨Z2257,(R (R Z7021 u64 64) u108 108),Z2257,Z2257⟩,Z3333⟩,⟨⟨Z573,(R (R Z5043 u56 56) u120 120),Z573,Z573⟩,⟨(R u93 Z1580 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,(R Z7363 u108 108),Z2469,Z2469⟩,Z3618⟩,⟨⟨(R u84 Z924 84),(R (R Z5273 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1825,(R Z6494 u92 92),Z1825,Z1825⟩,⟨(R u49 Z2591 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30547 ok30547)
