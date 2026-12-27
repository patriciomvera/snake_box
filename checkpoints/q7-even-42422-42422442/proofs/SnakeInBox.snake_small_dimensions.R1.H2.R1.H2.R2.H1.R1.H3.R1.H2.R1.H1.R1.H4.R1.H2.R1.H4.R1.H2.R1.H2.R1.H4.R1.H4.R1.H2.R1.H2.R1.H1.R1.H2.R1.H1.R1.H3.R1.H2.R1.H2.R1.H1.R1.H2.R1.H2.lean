import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s29251 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12215148598) (lf 57349) (lf 57349)) (node (lf 8486285992611741450374) (lf 117661166649416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047159881) (lf 1130534358420930582) (lf 7047159881) (lf 7047159881)) (node (lf 16040943819) (lf 118758262374436) (lf 16040943819) (lf 16040943819))) (node (node (lf 1188959098322862084) (lf 94568939372588) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 35737416605713) (lf 98967321428020) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 138001863180336) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815065) (lf 8560118002699601379364) (lf 7986815065) (lf 7986815065))) (node (node (lf 96217938927759) (lf 117660831105102) (lf 96217938927759) (lf 96217938927759)) (node (lf 4362543159) (lf 7896107283534492270646) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 140753058881640) (lf 123159866687688) (lf 123159866687688)) (lf 3490077)) (node (node (lf 963870386419851410) (lf 116558836432926) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226783) (lf 891797947766325260) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 7969669057857863204878) (lf 827427) (lf 827427)) (lf 3391835))) (node (node (node (lf 1597579) (lf 14227767331) (lf 1597579) (lf 1597579)) (node (lf 8560118005452542083208) (lf 138552827412566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044953874296258696) (lf 15570526312) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13503516619794991923246) (lf 15570108464) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 900812293645844612) (lf 1135002774548742190) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987412517) (lf 954875282463555660) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834291348) (lf 1130512370469748792) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 208915598639164) (lf 9076770953051996094502) (lf 208915598639164) (lf 208915598639164))) (node (node (lf 26939175837705) (lf 11275468816) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548467) (lf 1135024762163740750) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 9127198728) (lf 1728667) (lf 1728667)) (lf 3326247)) (node (node (lf 1288081174635470870) (lf 95669054717996) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1614019) (lf 10403037198) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 8560027918612425900046) (lf 1990819) (lf 1990819)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 900806791725080606) (lf 10000343173) (lf 10000343173)) (node (lf 11611234469) (lf 7822230222052832739358) (lf 11611234469) (lf 11611234469)) (node (lf 5302214671) (lf 1130512369127571492) (lf 5302214671) (lf 5302214671)) (node (lf 8389566549) (lf 134153572876356) (lf 8389566549) (lf 8389566549))) (node (node (lf 5167521805) (lf 918839888039215168) (lf 5167521805) (lf 5167521805)) (node (lf 9002839869819446395028) (lf 900814488709169196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1130534361507938372) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 1153056756886061112) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 774711504548495376) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 1130504670667014152) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 7969885227341442498568) (lf 15101305037) (lf 15101305037)) (lf 3473723)) (node (node (lf 1368227) (lf 11677581358) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1130538755930636302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 9932505108) (lf 16443547845) (lf 16443547845)) (lf 3359103))) (node (node (node (lf 2617368583) (lf 112163273637964) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 9298167906335885885470) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510157841) (lf 1130511269750145062) (lf 6510157841) (lf 6510157841)) (node (lf 2023543) (lf 135255500439656) (lf 2023543) (lf 2023543))) (node (node (lf 918828891648401540) (lf 963880277192015939) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104703966975552176150) (lf 8265060175009817395246) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 1130538759688732742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 1153049062452035672) (lf 3326217) (lf 3326217))) (node (node (lf 954862087049461892) (lf 9297969740255699828752) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 698136016963354636) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 101164465455116) (lf 15101321431) (lf 15101321431)) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 112162400469046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 1130537656821645332) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 130851950936086) (lf 15638257831) (lf 15638257831)) (lf 864780748316999696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885450816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 116561923440716) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 11141341222) (lf 128106595147973) (lf 128106595147973)) (node (lf 2072805) (lf 135250937036836) (lf 2072805) (lf 2072805))) (node (node (lf 1188989885118226438) (lf 1008913530458210348) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1369129474381414416) (lf 963870387090407478) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 119311307530437) (lf 138003205521456) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852597305) (lf 9002893903664964468772) (lf 7852597305) (lf 7852597305))) (node (node (lf 711647915559436422) (lf 138551552344142) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106115288719529) (lf 8265105215404137693238) (lf 106115288719529) (lf 106115288719529)) (node (lf 1558297154291384394) (lf 1130538762373087342) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3490079)) (node (node (lf 1302683) (lf 11544100908) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702576) (lf 1044920335097200652) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 9529851918) (lf 1925349) (lf 1925349)) (lf 3539291))) (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 900812295054622750) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 16846323828) (lf 13758980235) (lf 13758980235)) (node (lf 1958121) (lf 2097200) (lf 1958121) (lf 1958121))) (node (node (lf 1006739467) (lf 954862087988478004) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 138549740404814) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 1130534360702631992) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345000124) (lf 140749836845104) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 79724190736521) (lf 100065222246416) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564851) (lf 698134917183275016) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 118756383326216) (lf 1810525) (lf 1810525)) (lf 3457327)) (node (node (lf 122606218043535) (lf 109962706092076) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 1130494775464869902) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1153012773601722382) (lf 7047258181) (lf 7047258181)) (lf 3252619))) (node (node (node (lf 11074117765) (lf 86866653634590) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 864777995108745246) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731087) (lf 1130531060825522212) (lf 7449731087) (lf 7449731087)) (node (lf 139104664576213) (lf 127556637229126) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5167751181) (lf 954868679756505152) (lf 5167751181) (lf 5167751181)) (node (lf 31339772796967) (lf 8265060173910305767468) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 1130538759554515012) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 1153040265016705092) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 918826692624613392) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 1130512367248523272) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1153040260990173192) (lf 16980353229) (lf 16980353229)) (lf 3375425)) (node (node (lf 10773132750418740527108) (lf 138550143057966) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47834058006599) (lf 747682760227078164) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 135249863294996) (lf 7449944167) (lf 7449944167)) (lf 3473791))) (node (node (node (lf 4765048839) (lf 116561320149076) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 918828893258481708) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256455483408) (lf 1130522264866586662) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 7986667575) (lf 135256305746036) (lf 7986667575) (lf 7986667575))) (node (node (lf 43433863553039) (lf 112161125417036) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669479) (lf 9298167915131978907694) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 1130531064315183192) (lf 6510288983) (lf 6510288983)) (node (lf 3162383) (lf 1153052362060709992) (lf 3162383) (lf 3162383))) (node (node (lf 30238650327059) (lf 7896107262643771342864) (lf 30238650327059) (lf 30238650327059)) (node (lf 532543) (lf 10403020812) (lf 532543) (lf 532543)) (node (lf 1585320401457348696) (lf 134149814779916) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211601)) (node (node (lf 10847144907794593103878) (lf 123157516910646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286983) (lf 738675561106538518) (lf 5973286983) (lf 5973286983)) (node (lf 16577781959) (lf 738672805482364950) (lf 16577781959) (lf 16577781959)) (lf 10940039198)))) (node (node (node (node (lf 1335429) (lf 13423370312) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 14227767374) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 12349300792) (lf 128106595147913) (lf 128106595147913)) (node (lf 2072749) (lf 118758396592166) (lf 2072749) (lf 2072749))) (node (node (lf 110512261111943) (lf 864786796906020910) (lf 110512261111943) (lf 110512261111943)) (node (lf 12148170899) (lf 1008911880922333248) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 138004682096688) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338862694456) (lf 9076689887159191650340) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 783713206178758790) (lf 1135023662652096579) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105565532897448) (lf 1135012667535769664) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056413) (lf 140754334679156) (lf 2056413) (lf 2056413)) (lf 3260709)) (node (node (lf 6241296397) (lf 12886278208) (lf 6241296397) (lf 6241296397)) (node (lf 1153027620231151800) (lf 1098963530625744908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 127552879132686) (lf 1925351) (lf 1925351)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 7084324430306089467934) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980293) (lf 2097403) (lf 13758980293) (lf 13758980293)) (node (lf 17181819112) (lf 127555697705016) (lf 17181819112) (lf 17181819112))) (node (node (lf 13624254603) (lf 864791194952532022) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 783720898397323308) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 140754334187576) (lf 65426781003799) (lf 65426781003799)) (node (lf 210014103650366) (lf 140753058463792) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 9731932296) (lf 9664315408) (lf 9731932296) (lf 9731932296)) (node (lf 1466539) (lf 1130485978969063432) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 17180983304) (lf 794717) (lf 794717)) (lf 3244337)) (node (node (lf 999903581552459918) (lf 117659287601196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 891797947900542990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 9076689875064563744782) (lf 6778560549) (lf 6778560549)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 1134993975838007326) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060971) (lf 7896107270340352737310) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510207053) (lf 1130537657895387172) (lf 6510207053) (lf 6510207053)) (node (lf 139104664461493) (lf 17181491270) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95117487743109) (lf 1135012670153392192) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424767508519) (lf 7084369475098456277038) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 1130522267014070342) (lf 122609976533143) (lf 122609976533143)) (node (lf 3449251) (lf 8781623065464292442182) (lf 3449251) (lf 3449251))) (node (node (lf 5704425477) (lf 7527046280379342618640) (lf 5704425477) (lf 5704425477)) (node (lf 8389107757) (lf 1130531058946473992) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 1153056753664835592) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 88255274414894044026257412) (lf 112162266251316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768159698950) (lf 882790749048438804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927751) (lf 1153029266679037972) (lf 7449927751) (lf 7449927751)) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 138551552704636) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260774) (lf 864786797241565230) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 1130534359494672422) (lf 16309199059) (lf 16309199059)) (node (lf 135805928259766) (lf 8781397866791225835556) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 43432789794823) (lf 1008918479804039244) (lf 43432789794823) (lf 43432789794823)) (node (lf 9076653869361651925158) (lf 8265006135112823734324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 1130538760896692312) (lf 6510288969) (lf 6510288969)) (lf 3195157)) (node (node (lf 118208171532435) (lf 94568603549726) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243487) (lf 747682759690207244) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095064) (lf 7305649320498383061004) (lf 123709958095064) (lf 123709958095064)) (lf 3375445)) (node (node (lf 96218610196615) (lf 12885540928) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964745) (lf 137998776008726) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 9076626829067826954262) (lf 1908841) (lf 1908841)) (lf 1376419)))) (node (node (node (node (lf 1335431) (lf 13691805772) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 117661971955796) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 13288824902) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135035764260307116) (lf 12348489776) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 110512261177481) (lf 918841538044854318) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 963880282695057480) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 138005219033136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056427) (lf 7969822193439333613606) (lf 2056427) (lf 2056427))) (node (node (lf 1140973581) (lf 1135024762163740739) (lf 1140973581) (lf 1140973581)) (node (lf 516139) (lf 963880277192065096) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 78074452492296) (lf 2056415) (lf 2056415)) (lf 3211559)) (node (node (lf 156136825651212) (lf 14228455508) (lf 156136825651212) (lf 156136825651212)) (node (lf 565315) (lf 140747891376140) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 6125057700878335901710) (lf 1990891) (lf 1990891)) (lf 3178857))) (node (node (node (lf 2483200005) (lf 92369916772382) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 9297933719155262193694) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 137999715532836) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880243) (lf 108864805060676) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 963877534855512118) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 8264961094718503436332) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 1130522266879852612) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224555201) (lf 9076689898154307928120) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5570207763) (lf 138548129792016) (lf 5570207763) (lf 5570207763)) (node (lf 2056363) (lf 747682759421771784) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 7305793433487435923464) (lf 8389369933) (lf 8389369933)) (lf 3424567)) (node (node (lf 319523) (lf 100067235512366) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 1071941932995690510) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 1153040261392826382) (lf 15638241445) (lf 15638241445)) (lf 3441021))) (node (node (node (lf 1543577607) (lf 95668787241006) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 7896161313535881281566) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510206993) (lf 91269867372582) (lf 6510206993) (lf 6510206993)) (node (lf 1135041812513849524) (lf 135254426697816) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 918813498284261508) (lf 918844288233209928) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65425170161703) (lf 864786791201767470) (lf 65425170161703) (lf 65425170161703)) (node (lf 8191327264458147414166) (lf 1130534361642156102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 1153052359779008582) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283269) (lf 7527055287578597376016) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980123837) (lf 1130537656016338952) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 675616913140924428) (lf 6376054815) (lf 6376054815)) (lf 3293509)) (node (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035937878814244998) (lf 1044920335634071572) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 10066722838) (lf 6912794663) (lf 6912794663)) (lf 774708755769425936))) (node (node (node (lf 11208417415) (lf 900814494413422636) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 963865989043896366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 1130538757541249062) (lf 1744981) (lf 1744981)) (node (lf 1112522164304265398) (lf 1098968476816900132) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87420906365067) (lf 116553870327875) (lf 87420906365067) (lf 87420906365067)) (node (lf 9076653868811560468630) (lf 9298167918430513791028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 1099005862830047336) (lf 123709622509769) (lf 123709622509769)) (lf 3375389)) (node (node (lf 118209782210711) (lf 105563719991326) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 828747552983023628) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652184) (lf 1153030365653811212) (lf 140752589652184) (lf 140752589652184)) (lf 3424599)) (node (node (lf 100617059360903) (lf 138551351017536) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899512329) (lf 891797948437413910) (lf 4899512329) (lf 4899512329)) (node (lf 15638012073) (lf 11006246948) (lf 15638012073) (lf 15638012073)) (lf 11677319203))))) (node (node (node (node (node (lf 90117) (lf 12214362166) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 123158724870216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286921) (lf 1130538756467507222) (lf 5973286921) (lf 5973286921)) (node (lf 2072811) (lf 127554355527716) (lf 2072811) (lf 2072811))) (node (node (lf 9740205138888510980100) (lf 107213927071788) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1369129474381430828) (lf 1135006073419169844) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726248130400632900) (lf 108862053597232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986815033) (lf 7305793448880598712356) (lf 7986815033) (lf 7986815033))) (node (node (lf 96217938911371) (lf 123158389325902) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362543157) (lf 8265060179407863906358) (lf 4362543157) (lf 4362543157)) (node (lf 123159866671304) (lf 1099009161364930670) (lf 123159866671304) (lf 123159866671304)) (lf 3522845)) (node (node (lf 963870385950048390) (lf 117658348077086) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 1130512367516958732) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 9076473702282449567758) (lf 843843) (lf 843843)) (lf 3440987))) (node (node (node (lf 1335443) (lf 14228414548) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468488) (lf 138553498501216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044953874296242312) (lf 16846225512) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943791) (lf 15972810800) (lf 16040943791) (lf 16040943791))) (node (node (lf 900812294115631238) (lf 819754099167117364) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 31339638464533) (lf 963882481718313036) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130522266074546232) (lf 1761367) (lf 1761367)) (node (lf 1711436585662906428) (lf 1153040263003439142) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1140957193) (lf 94567664025616) (lf 1140957193) (lf 1140957193)) (node (lf 1548459) (lf 1135030259721961550) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 101164197019656) (lf 2056395) (lf 2056395)) (lf 3375405)) (node (node (lf 1288081174635470862) (lf 98967589650476) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630403) (lf 16845488142) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8781388847497343172622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244399))) (node (node (node (lf 11074084997) (lf 900827138461597726) (lf 11074084997) (lf 11074084997)) (node (lf 12684992677) (lf 9297969747952281223198) (lf 12684992677) (lf 12684992677)) (node (lf 7449731143) (lf 972867689868099620) (lf 7449731143) (lf 7449731143)) (node (lf 8389566517) (lf 135253084520516) (lf 8389566517) (lf 8389566517))) (node (node (lf 42334217707533) (lf 918839882200670272) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857884217955877012) (lf 7822320301741961707564) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1098986071620747332) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 9076689904751377694788) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 783718703803252752) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 882790748243132424) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 8560181037701221892104) (lf 16980386013) (lf 16980386013)) (lf 3506491)) (node (node (lf 1400995) (lf 116559910174766) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 140747891392526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 107762072190996) (lf 16443547813) (lf 16443547813)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 11275624526) (lf 4764852231) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 783720904437121068) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513252360850833424) (lf 891803996086911014) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 974935) (lf 17181769832) (lf 974935) (lf 974935))) (node (node (lf 1171471) (lf 963880284506996808) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 963865983540903982) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 140750777180230) (lf 1777753) (lf 1777753)) (node (lf 3457291) (lf 1153052360986968152) (lf 3457291) (lf 3457291))) (node (node (lf 954862087049461892) (lf 7379517363785671557136) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592311) (lf 698139315498287116) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 108861046964236) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 1368103) (lf 12214452278) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 1130538756333289492) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 134150485868566) (lf 16577847527) (lf 16577847527)) (lf 918841536031588368)))) (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 117661435084876) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 16845684774) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876173) (lf 17181212708) (lf 1876173) (lf 1876173))) (node (node (lf 1188989885118226436) (lf 1135001675037114412) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1466419) (lf 1008906383364194358) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 127553751547952) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852466233) (lf 9076680879959936892964) (lf 7852466233) (lf 7852466233))) (node (node (lf 783705509597364358) (lf 963886874261880899) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106115288703145) (lf 9298122883533751631926) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 140753461534830) (lf 1827037) (lf 1827037)) (lf 3178789)) (node (node (lf 1269907) (lf 11678318638) (lf 1269907) (lf 1269907)) (node (lf 141300197744825) (lf 1130531059214909452) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 107761669537806) (lf 1990885) (lf 1990885)) (lf 3318163))) (node (node (node (lf 872488965) (lf 15033172003) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 963862689837924382) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 16510050422) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2105583) (lf 107764488110136) (lf 2105583) (lf 2105583))) (node (node (lf 9814001136676590682123) (lf 963869287243235380) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 101716973740197) (lf 1008923975550238806) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1098979474550980664) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652382) (lf 140750776483888) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 79724123619464) (lf 105562780467216) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564843) (lf 1130480481410842632) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 127552476479496) (lf 6510321749) (lf 6510321749)) (lf 3506479)) (node (node (lf 855771350710796430) (lf 112161729380396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734412161093) (lf 85221681004558) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 140747018207246) (lf 7047258149) (lf 7047258149)) (lf 3424633))) (node (node (node (lf 13221601413) (lf 954849988058832926) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 7896071241543333707806) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 1071946881670430756) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664576181) (lf 130855172161606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 81000834017446539126980612) (lf 963875879145463872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772796951) (lf 1008900880974069804) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 140750642962500) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326211) (lf 1153049061109858372) (lf 3326211) (lf 3326211))) (node (node (lf 3556941843) (lf 92368641048592) (lf 3556941843) (lf 3556941843)) (node (lf 499765) (lf 972862740790706184) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 1153049057083326472) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 10773348927599370608674) (lf 100067638165556) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98530627489893313900199942) (lf 1130494775867523092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986815079) (lf 17181081620) (lf 7986815079) (lf 7986815079)) (lf 3506559))) (node (node (node (lf 9597689991) (lf 117659019796566) (lf 9597689991) (lf 9597689991)) (node (lf 105015105872015) (lf 94569274916908) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 1044926383417786406) (lf 5839167571) (lf 5839167571)) (node (lf 135805995245751) (lf 17181868148) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 25840603750411) (lf 112163272900684) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669463) (lf 7379517383576880857140) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 1071975468972752984) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 1153055660595642472) (lf 3211535) (lf 3211535))) (node (node (lf 47832447049751) (lf 918813494055895056) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309039) (lf 16845471756) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490649) (lf 135249326424076) (lf 141302345490649) (lf 141302345490649)) (lf 3244369)) (node (node (lf 10847144912192639614982) (lf 138550679928886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028807) (lf 747682760361295894) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 7231862349700968775702) (lf 16577781927) (lf 16577781927)) (lf 10603749406)))) (node (node (node (node (lf 1597573) (lf 13690830883) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 14362001486) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 16845832248) (lf 128107668906181) (lf 128107668906181)) (node (lf 1679533) (lf 130853024677926) (lf 1679533) (lf 1679533))) (node (node (lf 92918464454789) (lf 900815593925050414) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308936883) (lf 918844286421270600) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 134150821412912) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693417238545760312) (lf 1153030367264423972) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1187857) (lf 1135023667417153620) (lf 1187857) (lf 1187857)) (node (lf 105565532881064) (lf 9298113881832055013440) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810587) (lf 140753998405750) (lf 1810587) (lf 1810587)) (lf 3309861)) (node (node (lf 156134677839884) (lf 13423149128) (lf 156134677839884) (lf 156134677839884)) (node (lf 140750441922748) (lf 1130537656284774412) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 130851414065166) (lf 1990887) (lf 1990887)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 16912769148) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 774706002561171486) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 747687708499165220) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896979) (lf 130854232637496) (lf 7986896979) (lf 7986896979))) (node (node (lf 11476787339) (lf 900827140072210486) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 8264925065921484406828) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 891820488761327684) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720439936224313406) (lf 140753461166128) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1204243) (lf 116557896908816) (lf 1204243) (lf 1204243)) (node (lf 1466523) (lf 10402988040) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1153012773199069192) (lf 6241820749) (lf 6241820749)) (lf 3309873)) (node (node (lf 8191210140077751713934) (lf 123156845821996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 1130512367651176462) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908965) (lf 1153030365788028942) (lf 1908965) (lf 1908965)) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 1135014319085289502) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189316623) (lf 918821190637289502) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231057) (lf 1107975678689460260) (lf 5302231057) (lf 5302231057)) (node (lf 139104664330421) (lf 127557845188696) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112709673787525) (lf 1135012667535679552) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508503) (lf 819750794927980590) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068439) (lf 1044943975603830854) (lf 135804653068439) (lf 135804653068439)) (node (lf 3514795) (lf 9076770970644182138950) (lf 3514795) (lf 3514795))) (node (node (lf 5704687637) (lf 774698305979777040) (lf 5704687637) (lf 5704687637)) (node (lf 1024061) (lf 1071941932593037320) (lf 1024061) (lf 1024061)) (node (lf 6510338079) (lf 78074720927756) (lf 6510338079) (lf 6510338079)) (lf 3178821)) (node (node (lf 99517413531813) (lf 12080234548) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 1130511268542185492) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1153030366190682132) (lf 7449927719) (lf 7449927719)) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 783720904101576748) (lf 10134610055) (lf 10134610055)) (node (lf 1071952929991475342) (lf 900815594260594734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 1098969578946330662) (lf 14295916691) (lf 14295916691)) (node (lf 135805928128694) (lf 1153012775078117412) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 43433863667727) (lf 1135019267223158860) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925142) (lf 9298023803242437673012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438565960) (lf 140751985139800) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3277077)) (node (node (lf 118209782145171) (lf 95668115193886) (lf 118209782145171) (lf 118209782145171)) (node (lf 516143) (lf 1130494775330652172) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 747674507178983436) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424597)) (node (node (lf 127005338443943) (lf 116561118134336) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 1130504671606538262) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 1153030366324899862) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 1597608)))) (node (node (node (node (lf 1597575) (lf 639011) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 123159530176596) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044953874296258756) (lf 16845946950) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 13153894448) (lf 1957999) (lf 1957999))) (node (node (lf 756683911430455428) (lf 95668451000366) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339638579237) (lf 1008916278968844360) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 882806692436803640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072701) (lf 9076626837863919976486) (lf 2072701) (lf 2072701))) (node (node (lf 26939175854089) (lf 1135024766928781398) (lf 26939175854089) (lf 26939175854089)) (node (lf 417835) (lf 1135017065582280776) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 7969633025762309292040) (lf 1826971) (lf 1826971)) (lf 3227943)) (node (node (lf 1279072875734794252) (lf 14362673238) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 581699) (lf 140754333827084) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 6789140487533087719438) (lf 1925315) (lf 1925315)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 810737553727979550) (lf 4630683653) (lf 4630683653)) (node (lf 90671650296583557193433100) (lf 7084333437505344225310) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758931085) (lf 1130504672546062372) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056519836713138) (lf 118760409858116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020005387) (lf 1008906383028650038) (lf 3020005387) (lf 3020005387)) (node (lf 6936804533563976614036) (lf 8265006130714777223212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 1044942876092203076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248821441) (lf 1153030368606601272) (lf 17248821441) (lf 17248821441))) (node (node (lf 3422740499) (lf 756691608480759824) (lf 3422740499) (lf 3422740499)) (node (lf 2056347) (lf 1130494775062216712) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 7969876220142187741192) (lf 761933) (lf 761933)) (lf 3506487)) (node (node (lf 352291) (lf 105564793733166) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 1130534357884059662) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007269) (lf 1153049057485979662) (lf 2007269) (lf 2007269)) (lf 3473789))) (node (node (node (lf 2617319431) (lf 98967322124340) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 8265096195010743402526) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510190665) (lf 137999849750566) (lf 6510190665) (lf 6510190665)) (node (lf 1103514964915290292) (lf 17181638744) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7527046280383705464964) (lf 109962102161480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 8265006131814288850990) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1098987171132375110) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 1153055658313941062) (lf 3227913) (lf 3227913))) (node (node (lf 98966046916740) (lf 783705505234534416) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685058221) (lf 1107970729612066824) (lf 12685058221) (lf 12685058221)) (node (lf 778319) (lf 90169349013516) (lf 778319) (lf 778319)) (lf 3342661)) (node (node (lf 99517413499013) (lf 138550545711156) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 1130531059751780372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 101165136543766) (lf 16040927463) (lf 16040927463)) (lf 878296495001272336))) (node (node (node (lf 13355901063) (lf 900827139401121836) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622125) (lf 1008901985317683246) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610181) (lf 140748629696550) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913385) (lf 1107975676205858852) (lf 7986913385) (lf 7986913385))) (node (node (lf 96216999387275) (lf 116561319460942) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515577) (lf 7379562420672666271798) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 1130537662458789992) (lf 123709622493385) (lf 123709622493385)) (lf 3391773)) (node (node (lf 118209782145159) (lf 109961766567966) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575583) (lf 1130504670935449612) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 6051198666989325418510) (lf 843877) (lf 843877)) (lf 3490135)) (node (node (lf 127005875364007) (lf 112163608428616) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 1130512368188047382) (lf 57730333745221) (lf 57730333745221)) (node (lf 1049465172316979368) (lf 101166076067876) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 11678277678))))) (node (node (node (node (node (lf 90119) (lf 12885426211) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 138551887888456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028745) (lf 11007123492) (lf 7047028745) (lf 7047028745)) (node (lf 1925325) (lf 130852890460196) (lf 1925325) (lf 1925325))) (node (node (lf 9740205138888510980100) (lf 954857684640227372) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1369121227842879504) (lf 900819992307105846) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400632852) (lf 138001997414448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986683961) (lf 7969876235535350530084) (lf 7986683961) (lf 7986683961))) (node (node (lf 96217938911367) (lf 138549404860494) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288719541) (lf 1008906378532208694) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 1130537662861443182) (lf 778333) (lf 778333)) (lf 3359007)) (node (node (lf 963870386419851398) (lf 123155906297886) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11806208975238779568176) (lf 972862741059141644) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 90169483231246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473755))) (node (node (node (lf 1597587) (lf 14227767363) (lf 1597587) (lf 1597587)) (node (lf 1044936279962452104) (lf 783718704742776862) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 15973179502) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 16375513136) (lf 16040911023) (lf 16040911023))) (node (node (lf 900812294115631236) (lf 864790095440904244) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 64325255864357) (lf 1135019267558703180) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587207) (lf 1130531062167699512) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249050869) (lf 1153049059096592422) (lf 17249050869) (lf 17249050869))) (node (node (lf 3288473613) (lf 95667175669776) (lf 3288473613) (lf 3288473613)) (node (lf 1548443) (lf 9298122900026426048596) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 107761266884616) (lf 1663131) (lf 1663131)) (lf 3457325)) (node (node (lf 10551960982613777367054) (lf 100067101294636) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 738675560569667598) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 9002749776382260445198) (lf 1876069) (lf 1876069)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 918823944785068062) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 7379517371482252951582) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 1130522264732368932) (lf 5302181903) (lf 5302181903)) (node (lf 7852433461) (lf 17181474884) (lf 7852433461) (lf 7852433461))) (node (node (lf 5167489029) (lf 105564055650368) (lf 5167489029) (lf 5167489029)) (node (lf 9002857885867424645268) (lf 918828887218683948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1130537660042870852) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 1153030369411907652) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 819747500822282256) (lf 14161207443) (lf 14161207443)) (node (lf 532541) (lf 1130511267736879112) (lf 532541) (lf 532541)) (node (lf 14832804045) (lf 1153030365385375752) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 1466531) (lf 117659421818926) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 738675560972320788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 118757188632596) (lf 15369543845) (lf 15369543845)) (lf 3408255))) (node (node (node (lf 2617434119) (lf 13087604814) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 864785697729937452) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513262256589733904) (lf 1130512369261789222) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 974903) (lf 135255903092846) (lf 974903) (lf 974903))) (node (node (lf 25840603766799) (lf 1135017065582231619) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802505339063) (lf 1008901980485697582) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 140754334302278) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 9076897081329353392216) (lf 3195149) (lf 3195149))) (node (node (lf 116560313360516) (lf 7527172381168909221904) (lf 116560313360516) (lf 116560313360516)) (node (lf 4362592303) (lf 1130484879725854732) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 127552744914956) (lf 14967038111) (lf 14967038111)) (lf 3342663)) (node (node (lf 10846928735012479320070) (lf 116560447045686) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 140747891441684) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 135249997512726) (lf 16040911047) (lf 16040911047)) (lf 954842291477438480)))) (node (node (node (node (lf 1138821) (lf 13422362659) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 123158993305676) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 1269808) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876141) (lf 11140464678) (lf 1876141) (lf 1876141))) (node (node (lf 92918464454791) (lf 1135014320024813612) (lf 92918464454791) (lf 92918464454791)) (node (lf 3691421747) (lf 105564391194688) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771141) (lf 138004279394352) (lf 134704738771141) (lf 134704738771141)) (node (lf 7047159865) (lf 7969885242734605287460) (lf 7047159865) (lf 7047159865))) (node (node (lf 783713206245908618) (lf 1008922877850550356) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105565532897460) (lf 9298167919530025418806) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 1130538762775740532) (lf 1810643) (lf 1810643)) (lf 3195173)) (node (node (lf 1269899) (lf 12080971828) (lf 1269899) (lf 1269899)) (node (lf 141300197728441) (lf 1071941932861472780) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876163) (lf 108861181181966) (lf 1876163) (lf 1876163)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 1008898686111711262) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 16846340214) (lf 1679437) (lf 1679437)) (node (lf 17248936169) (lf 108863999754296) (lf 17248936169) (lf 17248936169))) (node (node (lf 9597722763) (lf 1008905283517022260) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 1135030262674980960) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 1130537659237564472) (lf 65426915254295) (lf 65426915254295)) (node (lf 210014640652350) (lf 1108004263508508720) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 9731948684) (lf 109960827043856) (lf 9731948684) (lf 9731948684)) (node (lf 1564827) (lf 698136016694919176) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 130851011411976) (lf 6510321741) (lf 6510321741)) (lf 3178801)) (node (node (lf 999886538786652302) (lf 11543363628) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926090784102505085681668) (lf 1130504671069667342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1153029266276384782) (lf 7852564549) (lf 7852564549)) (lf 3449251))) (node (node (node (lf 11074183301) (lf 963857187447791646) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349415) (lf 8265006123018195828766) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 1130534359360454692) (lf 61028197523471) (lf 61028197523471)) (node (lf 134706483601589) (lf 134153707094086) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 95117487743115) (lf 1008911880586788928) (lf 95117487743115) (lf 95117487743115)) (node (lf 34638441930791) (lf 9298122878036193493036) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 140754334285892) (lf 118211661586583) (lf 118211661586583)) (node (lf 3350935) (lf 1153056757691367492) (lf 3350935) (lf 3350935))) (node (node (lf 5704425491) (lf 6420241635954756255760) (lf 5704425491) (lf 5704425491)) (node (lf 8389107765) (lf 1130522262853320712) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1153052355618258952) (lf 6510338135) (lf 6510338135)) (lf 3506497)) (node (node (lf 10773348923200854310916) (lf 105565196386356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 137998641790996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 738671705970737172) (lf 7047274567) (lf 7047274567)) (lf 3539327))) (node (node (node (lf 10134560903) (lf 123156577935456) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 1008900885806055468) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 1130531060959739942) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805189939383) (lf 17181884534) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 43432789794827) (lf 954875276826345539) (lf 43432789794827) (lf 43432789794827)) (node (lf 135801968320663) (lf 7379562419573154644020) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 1130534362850115672) (lf 6510288981) (lf 6510288981)) (node (lf 3244303) (lf 1153056760107286632) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044238822162438) (lf 9298113855443775946768) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228309023) (lf 738675560435449868) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474265) (lf 17181016076) (lf 141302345474265) (lf 141302345474265)) (lf 3293521)) (node (node (lf 88859811120685952352403462) (lf 109964048269376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528713) (lf 1130494776001740822) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 7305739397988488773654) (lf 15503777959) (lf 15503777959)) (lf 13087522846)))) (node (node (node (node (lf 1138823) (lf 13691543628) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 15033172046) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 13154607172) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980418733) (lf 135251071254566) (lf 16980418733) (lf 16980418733))) (node (node (lf 110510650499205) (lf 900827139535339566) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282388627) (lf 109962437705800) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 138005084799024) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072827) (lf 1153049058962374692) (lf 2072827) (lf 2072827))) (node (node (lf 9346855575561) (lf 1008923977362178134) (lf 9346855575561) (lf 9346855575561)) (node (lf 516157) (lf 9298167925027583557696) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 76974940848136) (lf 1827027) (lf 1827027)) (lf 3326245)) (node (node (lf 156136825323532) (lf 13691584588) (lf 156136825323532) (lf 156136825323532)) (node (lf 140750441922744) (lf 1107970729880502284) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 135249460641806) (lf 1892547) (lf 1892547)) (lf 3539297))) (node (node (node (lf 2483134469) (lf 16912449603) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 7895981169550786134046) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 1130494776941264932) (lf 13758980237) (lf 13758980237)) (node (lf 16577896691) (lf 135252279214136) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 100066497511478) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 9297942734051098345516) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 1130512371275055172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249050849) (lf 1153029269094957112) (lf 17249050849) (lf 17249050849))) (node (node (lf 1543675923) (lf 117657408552976) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 738675560167014408) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 140746615554056) (lf 8389369941) (lf 8389369941)) (lf 3359031)) (node (node (lf 1335331) (lf 138550008840236) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 972862741193359374) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 8781623034677966864398) (lf 16443580645) (lf 16443580645)) (lf 3391869))) (node (node (node (lf 1105927) (lf 94569275613228) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 963857187447881758) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510207049) (lf 1130538757407031332) (lf 6510207049) (lf 6510207049)) (node (lf 1135041812513980628) (lf 130856380121176) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 112711552868493) (lf 918844280247222307) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 7896026214343152943150) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 1130531063107223622) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 1153040265150922822) (lf 3547567) (lf 3547567))) (node (node (lf 10182981059645083369476) (lf 9297933711458680799248) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559221) (lf 1130534357481406472) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 6051171644292049518604) (lf 6376054863) (lf 6376054863)) (lf 3195205)) (node (node (lf 95119098552453) (lf 116560312827956) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575462789314) (lf 891797948303196180) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 1153049057888632852) (lf 7986798663) (lf 7986798663)) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 810742501865848876) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260750) (lf 918829992770109486) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 1130537658029604902) (lf 16309215443) (lf 16309215443)) (node (lf 1112522164304265398) (lf 882795691481890852) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 81604190059559036492267526) (lf 1135019264605519939) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9076626847213796245654) (lf 7527172400960118521908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 1071984265065775208) (lf 123709622509781) (lf 123709622509781)) (lf 3211543)) (node (node (lf 100615985488007) (lf 98966650126366) (lf 100615985488007) (lf 100615985488007)) (node (lf 516127) (lf 85221546786828) (lf 516127) (lf 516127)) (node (lf 140752589668572) (lf 1107962482066325516) (lf 140752589668572) (lf 140752589668572)) (lf 3359063)) (node (node (lf 127005875314855) (lf 117660629778496) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286981) (lf 882790749182656534) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 1153056754604359702) (lf 15638257865) (lf 15638257865)) (lf 11543085091)))) (node (node (node (node (lf 1204363) (lf 639043) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468516) (lf 138552693194836) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 972888033719779464) (lf 14496784472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449960527) (lf 13288128560) (lf 7449960527) (lf 7449960527))) (node (node (lf 900799099506311300) (lf 107214061289518) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 1135017068535447624) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 1130511270958104632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 208915598835804) (lf 1153029267886997542) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 1140973577) (lf 1135030262339436640) (lf 1140973577) (lf 1140973577)) (node (lf 1414164371881738282) (lf 8265096220299510841420) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1728715) (lf 82472499068936) (lf 1728715) (lf 1728715)) (lf 3260711)) (node (node (lf 1302559) (lf 15033761888) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 698140415144149006) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 7231862345302922264590) (lf 1925283) (lf 1925283)) (lf 3228009))) (node (node (node (lf 4630814725) (lf 864780749256523806) (lf 4630814725) (lf 4630814725)) (node (lf 11068316686594672508940) (lf 783713201815928862) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 990904631520952460) (lf 882795697320525860) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157))) (node (node (lf 5167489035) (lf 1135007172595253302) (lf 5167489035) (lf 5167489035)) (node (lf 9002857885867424759972) (lf 9298023798844391161900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1130531062973005892) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304157438144) (lf 9076770962947600744504) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10109185075051545919507) (lf 6346391609265000529936) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 9224227824150015983770) (lf 137997836484616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1024093) (lf 8560172030501967134728) (lf 1024093) (lf 1024093)) (lf 3359035)) (node (node (lf 417827) (lf 109962840309806) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 1098963530759962638) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876165) (lf 1153056754067488782) (lf 1876165) (lf 1876165)) (lf 3506557))) (node (node (node (lf 4764803079) (lf 100066833752118) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810447) (lf 9298113863140357341214) (lf 61026049810447) (lf 61026049810447)) (node (lf 5167980561) (lf 1130504672680280102) (lf 5167980561) (lf 5167980561)) (node (lf 9298262528114529304756) (lf 130857453863016) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 918828891648401546) (lf 109964249645128) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855654) (lf 7527172397661583638574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 1130537660177088582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260681) (lf 1153056757825585222) (lf 3260681) (lf 3260681))) (node (node (lf 116558232961156) (lf 7895990169053459496976) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980091061) (lf 1130538755527983112) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 91268860657676) (lf 6375989279) (lf 6375989279)) (lf 3162439)) (node (node (lf 8412490009117514285188) (lf 105565330604086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 1071941933398343700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 108861718052886) (lf 16577798375) (lf 16577798375)) (lf 783715955024183312))) (node (node (node (lf 13356032135) (lf 918828892922937388) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365777) (lf 1135002774884286510) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972254741) (lf 138001057775664) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913369) (lf 7231952429390097743908) (lf 7986913369) (lf 7986913369))) (node (node (lf 87420906365063) (lf 117658683621454) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737953558581) (lf 7896071254737473241142) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687700) (lf 1108013062084804712) (lf 123159866687700) (lf 123159866687700)) (lf 3440925)) (node (node (lf 819742003734659206) (lf 112160789856286) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 882790748511567884) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 6051207674188580175886) (lf 876645) (lf 876645)) (lf 3277145)) (node (node (lf 6715398561535624495238) (lf 13422411848) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166948361) (lf 1130522263792844822) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958123) (lf 107763145932836) (lf 1958123) (lf 1958123)) (lf 12080930868))))) (node (node (node (node (node (lf 155659) (lf 12886237248) (lf 155659) (lf 155659)) (node (lf 101716168335525) (lf 13690847308) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125765) (lf 16845668388) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925293) (lf 134151425392676) (lf 1925293) (lf 1925293))) (node (node (lf 1188989884648439812) (lf 1008900885470511148) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1369129474381430800) (lf 100066833055798) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 102762974726248130400518164) (lf 118757658394672) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852597337) (lf 8560172045895129923620) (lf 7852597337) (lf 7852597337))) (node (node (lf 6420178585566483398790) (lf 138546787237955) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107974313) (lf 8265096208204882935862) (lf 101717107974313) (lf 101717107974313)) (node (lf 761939) (lf 1108016360619688046) (lf 761939) (lf 761939)) (lf 3408159)) (node (node (lf 7896026205551422750854) (lf 138549069316126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702584) (lf 1130522263121756172) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 91268994875406) (lf 1892581) (lf 1892581)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 14362001475) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 864783498035593246) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 16846274670) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877742) (lf 16509747248) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1138699) (lf 900818892459933748) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 117659019165774) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232775721031) (lf 1071957876786708536) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249050813) (lf 1153056755678101542) (lf 17249050813) (lf 17249050813))) (node (node (lf 3288473609) (lf 98965710602256) (lf 3288473609) (lf 3288473609)) (node (lf 2056381) (lf 9298167936022699835476) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 108860778528776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359023)) (node (node (lf 105014031999119) (lf 105564659515436) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 747682759824424974) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 9076536752677232869390) (lf 7852597349) (lf 7852597349)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 918821190502998046) (lf 10000375941) (lf 10000375941)) (node (lf 12684992653) (lf 8264961087021922041886) (lf 12684992653) (lf 12684992653)) (node (lf 6375989263) (lf 1044925283906158628) (lf 6375989263) (lf 6375989263)) (node (lf 68727329169461) (lf 118760544075846) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42334217674757) (lf 105558351306816) (lf 42334217674757) (lf 42334217674757)) (node (lf 1499191) (lf 7896125292435443646508) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1107993270875504708) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 8560262135479863541828) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 864783497096069136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 891797947497889800) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 8560262102494514708488) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 1351717) (lf 123156980039726) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1130493676355878932) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 134150351650836) (lf 1892455) (lf 1892455)) (lf 3441023))) (node (node (node (lf 4764917767) (lf 116559508168788) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943849737030778894) (lf 900814494748966956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513262256589701136) (lf 972868789379727398) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 7986667575) (lf 17181818990) (lf 7986667575) (lf 7986667575))) (node (node (lf 43432789811215) (lf 1135017070347386952) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107859607) (lf 8265096203806836424750) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 1044953871208480856) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 1153056759033544792) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 900799095546380304) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 698140415009931276) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 130851279847436) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 10847144912193109418018) (lf 117659958689846) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 40136939708425) (lf 16845553686) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 17181098006) (lf 16040911015) (lf 16040911015)) (lf 963849490866397200)))) (node (node (node (node (lf 1204357) (lf 13422362691) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 138552156323916) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125705) (lf 2056240) (lf 119310502125705) (lf 119310502125705)) (node (lf 2072781) (lf 108862791794726) (lf 2072781) (lf 2072781))) (node (node (lf 110510650499207) (lf 810743601377476654) (lf 110510650499207) (lf 110510650499207)) (node (lf 12282405043) (lf 963875884648546368) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 130852286480432) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693418338862825528) (lf 8560181053094384680996) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 783713206245908614) (lf 1135023665269669972) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101717040857256) (lf 1008911876090347584) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810635) (lf 140753864188020) (lf 1810635) (lf 1810635)) (lf 3227941)) (node (node (lf 4093812749) (lf 12215189558) (lf 4093812749) (lf 4093812749)) (node (lf 106115624304824) (lf 1130534357749841932) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 118756785979406) (lf 1876131) (lf 1876131)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 1134999475678314526) (lf 15772016811) (lf 15772016811)) (node (lf 5167947789) (lf 2097307) (lf 5167947789) (lf 5167947789)) (node (lf 2105577) (lf 118759604551736) (lf 2105577) (lf 2105577))) (node (node (lf 11476770955) (lf 1135006073083625524) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 7379481350381815316524) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003847) (lf 1130538758749208632) (lf 65426781003847) (lf 65426781003847)) (node (lf 210014640521278) (lf 140751984590896) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 9731948680) (lf 112159850332176) (lf 9731948680) (lf 9731948680)) (node (lf 2056383) (lf 1130484879457419272) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 135249057988616) (lf 8389402717) (lf 8389402717)) (lf 3211569)) (node (node (lf 999903581552459926) (lf 116559775957036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 882790748645785614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 7969885230639977381902) (lf 7852564517) (lf 7852564517)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1134996726899245086) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349391) (lf 900806792127774750) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231113) (lf 1098968479434702884) (lf 5302231113) (lf 5302231113)) (node (lf 139104664461525) (lf 135253218738246) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 112709673787531) (lf 1008913531800387648) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772698647) (lf 9298167914032467279916) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 972886381565771846) (lf 135804653068487) (lf 135804653068487)) (node (lf 3416479) (lf 8560262136579375169606) (lf 3416479) (lf 3416479))) (node (node (lf 3556941829) (lf 7379472327789397770256) (lf 3556941829) (lf 3556941829)) (node (lf 499757) (lf 1044920334828765192) (lf 499757) (lf 499757)) (node (lf 6510338127) (lf 1153055654153191432) (lf 6510338127) (lf 6510338127)) (lf 3522881)) (node (node (lf 10773348927598900822020) (lf 109963242962996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 1130504671472320532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 7305649324896429572116) (lf 7047274535) (lf 7047274535)) (lf 98966985793588))) (node (node (node (lf 11208302727) (lf 138549740724348) (lf 11208302727) (lf 11208302727)) (node (lf 855780147877691534) (lf 819750800967778350) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 1071947981182058534) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259798) (lf 7305658340891777351716) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 25840603750407) (lf 954875284275494988) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010591510958326464662) (lf 7822284277342989189172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1130537661385048152) (lf 5973385289) (lf 5973385289)) (node (lf 3490067) (lf 1153056760509939822) (lf 3490067) (lf 3490067))) (node (node (lf 100615985488019) (lf 11275583518) (lf 100615985488019) (lf 100615985488019)) (node (lf 516151) (lf 1130493675819008012) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 738667307924226060) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342675)) (node (node (lf 100617059377319) (lf 112163071557696) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745223) (lf 85222217875478) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 7969822184643240591382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1376291)))) (node (node (node (node (lf 1204359) (lf 13690830915) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 16912449614) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 16845930564) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980222125) (lf 17181229094) (lf 16980222125) (lf 16980222125))) (node (node (lf 110512261111941) (lf 918829992434565166) (lf 110512261111941) (lf 110512261111941)) (node (lf 16308953267) (lf 954873083440300104) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 135250333057072) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056435) (lf 140748628820006) (lf 2056435) (lf 2056435))) (node (node (lf 26939175854093) (lf 1135024764781297750) (lf 26939175854093) (lf 26939175854093)) (node (lf 516147) (lf 918844280381472840) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 9076428662987640897544) (lf 1827019) (lf 1827019)) (lf 3162407)) (node (node (lf 156136825651220) (lf 1376334) (lf 156136825651220) (lf 156136825651220)) (node (lf 140750441906360) (lf 1130538755796418572) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892515) (lf 17181032462) (lf 1892515) (lf 1892515)) (lf 3162467))) (node (node (node (lf 4630618117) (lf 16913031292) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 8264916051025648255006) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738501) (lf 90170355744804) (lf 14832738501) (lf 14832738501)) (node (lf 16577880275) (lf 17181376568) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 963870386754863158) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 7379517379178834346028) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151126) (lf 972885282054144068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249050817) (lf 7969885253729721565240) (lf 17249050817) (lf 17249050817))) (node (node (lf 3422724115) (lf 123154966773776) (lf 3422724115) (lf 3422724115)) (node (lf 1400987) (lf 1130493675550572552) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 1153022668803866632) (lf 761941) (lf 761941)) (lf 3408183)) (node (node (lf 303139) (lf 98967723868206) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 1044920335231418382) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 9076770939857856561166) (lf 15638241477) (lf 15638241477)) (lf 3416479))) (node (node (node (lf 1006706695) (lf 107213927809068) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 1008893184392675358) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302198289) (lf 140748495478820) (lf 5302198289) (lf 5302198289)) (node (lf 1135041812513980596) (lf 134154915053656) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 774698310208405636) (lf 918844280247222339) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424633258007) (lf 8264961095818015064110) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 1071965573368102982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 1153049061244076102) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 7379481334988652527632) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559213) (lf 1098963530357309448) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 81373255860236) (lf 778327) (lf 778327)) (lf 3227973)) (node (node (lf 99517145063557) (lf 117659824472116) (lf 99517145063557) (lf 99517145063557)) (node (lf 963880284776317062) (lf 1130512368053829652) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 90170020102166) (lf 7986798631) (lf 7986798631)) (lf 92369916657680))) (node (node (node (lf 13355835527) (lf 819749701120606252) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 95668786544686) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1107976778201088038) (lf 14430134419) (lf 14430134419)) (node (lf 135805122822326) (lf 891802890870849572) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 81605370723237347941498886) (lf 116559171977294) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9076653869361651826838) (lf 8265096207105371308084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764553) (lf 1130534363923857512) (lf 119311441764553) (lf 119311441764553)) (lf 3277079)) (node (node (lf 118208171532423) (lf 100066161770526) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575607) (lf 137998104920076) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668568) (lf 140746883989516) (lf 140752589668568) (lf 140752589668568)) (lf 3408215)) (node (node (lf 127004935774343) (lf 123158187999296) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047028805) (lf 1130511268676403222) (lf 7047028805) (lf 7047028805)) (node (lf 15638257833) (lf 91270471270436) (lf 15638257833) (lf 15638257833)) (lf 11544059948)))) (node (node (node (node (lf 1335435) (lf 1597518) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 123159664394326) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044945627757707400) (lf 16846094424) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449731119) (lf 14496235568) (lf 7449731119) (lf 7449731119))) (node (node (lf 7379454313395251101828) (lf 954858784151855150) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 29140480991253) (lf 112161460961356) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 891813891691561016) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585662906428) (lf 1153030367398641702) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 3288473615) (lf 86871082516496) (lf 3288473615) (lf 3288473615)) (node (lf 1564861) (lf 963886874261880910) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 91268592222216) (lf 2056403) (lf 2056403)) (lf 3309863)) (node (node (lf 1288063580368977934) (lf 16912810108) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 680003) (lf 1130485979371716622) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 7305649321597894688782) (lf 1990851) (lf 1990851)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 864777994370547742) (lf 9463472261) (lf 9463472261)) (node (lf 11068316684945203691532) (lf 8264925058224903012382) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5302214727) (lf 891802896575283236) (lf 5302214727) (lf 5302214727)) (node (lf 64329148440629) (lf 130855037943876) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3020038157) (lf 900825483422752832) (lf 3020038157) (lf 3020038157)) (node (lf 9002857885867424759956) (lf 7527172396562072010796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1071964473856475204) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 1153049060304551992) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 7379409277394614468624) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 828747552714588168) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1153029265873731592) (lf 15101305045) (lf 15101305045)) (lf 3391803)) (node (node (lf 1351843) (lf 112161863598126) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 1107970730014720014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876133) (lf 90169885884436) (lf 1876133) (lf 1876133)) (lf 3539325))) (node (node (node (lf 1543626759) (lf 105564391891008) (lf 1543626759) (lf 1543626759)) (node (lf 34637770711055) (lf 9298122870339612098590) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510190609) (lf 882796796832153638) (lf 6510190609) (lf 6510190609)) (node (lf 1135041811574325428) (lf 134155988795496) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 918828891447050372) (lf 954873077803057219) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 900815588220796974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 1107994370387132486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293449) (lf 9076843038133824847960) (lf 3293449) (lf 3293449))) (node (node (lf 116560313360530) (lf 7822230214356251344912) (lf 116560313360530) (lf 116560313360530)) (node (lf 16980091053) (lf 140747891343368) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 9395634188) (lf 778271) (lf 778271)) (lf 3211591)) (node (node (lf 8412526037914533249156) (lf 109963377180726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 1130534358286712852) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 118757322850326) (lf 15638257863) (lf 15638257863)) (lf 810737552788455440))) (node (node (node (lf 1122313) (lf 918841537910636588) (lf 1122313) (lf 1122313)) (node (lf 35737416622097) (lf 900818892795478068) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 107762541953072) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913337) (lf 7305739405685070168100) (lf 7986913337) (lf 7986913337))) (node (node (lf 96216999387271) (lf 117653516173379) (lf 96216999387271) (lf 96216999387271)) (node (lf 3825655861) (lf 8265006136212335362102) (lf 3825655861) (lf 3825655861)) (node (lf 119311374647496) (lf 1130538761970434152) (lf 119311374647496) (lf 119311374647496)) (lf 3473693)) (node (node (lf 963857191810515078) (lf 10603839518) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292319) (lf 1130511268005314572) (lf 12819292319) (lf 12819292319)) (node (lf 827459) (lf 7305586271203111387150) (lf 827459) (lf 827459)) (lf 3359067)) (node (node (lf 8486322024707362447522) (lf 116561655005256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 1044920335768289302) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925323) (lf 108862657576996) (lf 1925323) (lf 1925323)) (lf 12214255651))))))
set_option maxRecDepth 524288 in
private def p29251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41be31a866ea0d7013c835506d837217640f54f9d8bc23e72835c41307853fb60dc82cf1fda0222070c48f01c141a612981e8a0cf092c08850658ec641740f450638736175425483cea0c3128c339505f8016006c2e0848d078541763c5871ea0b7178c33c84c38b32189a25fc4c3097e149a82ccfc90f31415e12a81e8a0ab166432a44df873216b423d83b089bb137428a84de9ef701f47bd505388de136a828c6350b82168a827c47d076141362e0848d1f991d3e1d0874ea0970b6c81a50498baa12cc1e750478f3e021c822c78b0dbd410e03680a085ef17a403883da85eb0bd419482f6a08300fc094900c9f7306dc7dc5035837240d281fc71b0ddb1ea4376503d801e002c0be503b801605fa81cc1b903d240de7f58086a06b173c03281ea87ab0e8c1ea5033837204d416781eb02da1c74818c7a50ded40be10c841901450b1603b83d885830b1419082c0a05b15441ba902b8d5e40a678081a0a04f14fc812c5610ae13d6e03e8f5a830b13141ea4181830a005c0c04dcb9cd6382c1548dcaa0470d9c2a98fa8a04304fc0ad465f8a7e13ec2b846598cbe162c32c501f8a861ad42ba40c38a72030c7d5823d0f761c963d387249627190c3228b12a03b17140f0448b8916149a80dc0ad01ad406631a8656a02f18d42e08656a02b0df41775013827e05fa3d0c7470f41404609f8160a01f02b4083500d815a036a33bc6950d7919ce33985930ced3ca60c48f290a4d402e0e082058bd60812804c3791ee115e61d0853f0a820f122bbc5790a1615da3a2c7cd063a1d443a242df85be1f1c39cc7ad0e71401e338866f05da1362802c5630ae1400e0c680d8a00311c431d4fff815a04227fec05d1fbd3fee77e815a9ff30b440f54ff786f20e3a7fac5d9079b0e6c1e64ff3873601a41e74ff1851e0cf27f7c1c10bce168a7f6c1eb1fd7043c36b47b587da1ed27f4c12d0145345e09281271a2d257e7f489610c82257a7f4c6430c8a25b27f3c0850e1b1c347f2c7b10db11cc63d487309fc717cc0f48fdb821e1e623b6c78b0ed91cb63d7872c8f6b1ed47ed80849fc33f243b34fdf87360f347eec0850ebb1d747edc7af0dad1f063e087c30ee13f6600b801d02113f5e20283eb16913f5665682a317c13f4e3208be09fa3120c7e7c7b90ee71eb43b94fcd8742105402283c28c6f168c34b86370a4d1ed61cd81b90e2e1d740f58667079d1eae18089ea8d9f1ed4367878f0ad11a463dc86910da31b443d54fcb8a5e1a721d7c399075d3f263d7875c9f8f144c292843c9f8b0b4454241cd836e07327e1c06d01393f0649a892902d6247a7dfc4e109fd3ef61cc85a907ee0eba7ddc6e70e1d3ee615185ab0072073a7dbc22b0166041a7dac125023e354a7d9c6530d51038609f815c81bb037400680e09f533ea42b44fb18a8a0ecc21e4faf86e203cc0d14f9386ca3e4a327c64f0c92168a7d6c6630d553eae1a886a09f530e247d3c7910f261d320d7c189035d0e5e2b4847f032d059634a86a90c6a16ec2d1415f82be003c0b24395837e010c2e182b30426077a052c397063e0e52051c0a50016028a7d2c04f077d1b1636c86c380121b1436146018c0210aa1eec07b07b93e8e3588fa19dfe1e321eec3a309aa17a41ee4f9f8b6e0ef27cec1c105ce083c1014f9b8b5607327ccc5e90ceb18d417586749d370a5c19e4e999d321a0474d4f978d1a1a0c7504f95851e0bc27c9c34707113e4600e817e9f1f04fc0c14f8d874206fc02880269f1710247c046f18f621bc25ddcbbb1772149a7c4c5c500a20f023acc78b0eb13e1e3d8870c9f0b18d433a4f8385320c327c0c5df1efd1c5626286748d9b1b3438a40b7831a02da3bec7a50ef90f5e1d183d69eff0e8c1ec4f7b87463dea7b9cf4f17551c167b987049efb186c13a4f7b8bda0f627bcc5eb04053dde0e082048287050c0be4f75827e05f27b9c7c30f193dc611582749edf151424c4f6d8bd23dae1d183dc9ed30e8c2f683dc9ecf07042f682049ecb11bc24f46e78f521b9a7b1c35907251bce3d286f29ec318d432a4f5f8a8210f27aec7b10ea93d6e2f682029eb31bec3c74f579e1a1e3a3bac7750f861eca3bdc7930ef53d5636887789ea71d643c587129ea31d543d8879a9e9f06240c681089e9b190c1a6869e9e9708ac1384f498b0e19c27a3c6d30f793d162f186709e871abc7a0ceff0f653cfe3e28f3d9e1a3cc279dc357071d3cc61a58f3084f30be419882789e73070c0e2833c9e6f0e1c77b86b09e6b19f433d8e529e6701cc0844f318a7a190c34f4f2f9e360e1a796c74b0df71edc37d4f2b83a60d6c1244f29828a06ba793c3a5074e149a792c4e708d61212155c2ab1e3d3c8e0cb869f029218f424d4f21851e3c7e115835b06793c7629e81969e373c343a54f198606273a49fc96701e624fa78bc28d05bd1e5e29e869e8e9f17041e146d58e16043e3d78716821b043400a810e8d831b543a745858d821e5c2c24f1584ca1f24394c7a70e513c4e2af86b08e4f1f0c3934f11827e009a0d8c18903613c3e237849a9e1b1edc3da4f0b80d60422784c1a31e0f1d24782c7c30e093c0e0d18f018f961c263c987089dff1f0c3e04efd86163bee1aa838e9df30e2477bc7c10f861d2277ac365068a09ec1c480bf0e9a0664369c6d30e013bce2988345032d3bc62a983670341) (ReplayFast.packedGroup 6 0x1d84300c4451b0910ce05884330c0139f688685a900761e6c7ae83b08ec33a3c6cf8e6f1cee173c864810f0f3244348418e828b4b01b41eb809d0226445c1068d9b1d0239fc03185cd079a1d847e4876b0f32118c2f9910d085a16941e08e7ca22f0f5c8775115858e3e3a889c4e9140144462e683cca1930184864510f8b9e07a23b6c76d0f3d44362d485f2a21717941ed51099b420fac6cf51079b420fdc6ce51058b9a0f347f084669f5b01b41eb8fad2086428c04e51039fea440682e906ca14736146ff812d088a428c1f090831bf940fe07a903f03c9428e10890ee9f5b01b41eb90fd21463eb404e50ff885e3ef27d6c1131b0a37fc2228faca1fb01b487dc3d720a13a1e1f583e11d0d43be6c28dff1bee37e403185d904a61c863908ff4a15716f41e04fad9b0a380c6ff80630b9a3eb2851ce010d1a380a832c37d05e11bae73b8d9f1cde373c6b881b904a6018401980a901ee1bac376871b03ca07a41638583030604cc36150519c060fac6ff504f9c020fa46ff5049a1f617641298720a0731aec052500786fe3f8e2b181b09b4711142218da29f6703dc81f81e88e431d9439081e89d1b179c1004e859f663a341f08e849f670fd41f48e829f5b0f343b0876b08ce159c2804f9b8de600227cbc5ed07b51ed62ef83da8baf175c3da43978a620e5a74cc5eb200d1f0e03c90ee8f6f01ac7bf47b180b640e23d7c5cf1fc51ea62e890648f4f01a485140c386a2030a3c9cf971d311e4602b90c88f17016c8344789874241423c3c39b20911e1603490aa8f0706dc7cd47818d2a3eca3bfc5571f59072e0db81ca83a306dc0e841c9836e07220e7c1b7039d0eb61cc83ac83db06e40f641e5837207921e7c39b079d07a60dc81e883cf06e40f343cb87360f2a1e8c39b07a11d461fd904e8e071d44381473f8f261cfa09ec79302791d1e3c987908d971d1c36546e18e8e1b823b1c78b0ec502ae3d380aa8ddf1edc37746c98f6e1b223a0c7c30e811cd63e187348ed71ea43b546e58f621b9235fc7af0d7d14263c485088edf1e0c28447438f0a14223a0c77f0a111cfe3c385088ddf1e04284446d8ede11b218ec74306391b8e3a0831c8d931cfc18e413d8dde04f2055c6e30155002636480088d8f1b1c00446bf8d7e0022365c6cb001143ee2ec806921f311141e650f78bca0f52856c0632159409e27a9026a0db01a483642f787460bda840c3f121010b161d182c4a03b06fc80e50018d2e40027fac0691fe918061d286009f5f15747d74fa587423e9279dc3791e753e7e1d08f9e828f062c0a3463b8d2e18ea118c1c3046108060e0820088570e9421541e1837e07820efc1bf03bd07760df81dc83fb07040fe43bf87420efa1e2c3a107891aa634a86a887b70e8c1ed41ad831206b20d9c189036506ae0c481aaa1eb0d4c3cb43c187420f021dec3a107793de603c8f78a17717a485d4f9d80f23e727b3c07d1ecd3e261d08f88a1e7018c0348d98a1e30c3c1aa8310a1df07040c0810103f93d6e1068f5aa1db102c7bf50eb80e23daa870c509063a43843c3504f8076413a874c01d01ad439e2f28f7ea1cb103c1d184c505ed420e2de9082a1c7158c2804f2186fa3c82380c701063a43863c98742a1bf0a640b0507b80de083483d47218e8e1c8286ec5e309863d1286dc5e30cdd3f8e0dc82551fc5436602284152085042e04d800d02153de60e082ed1ef1435e82c85f283ff070417485eb03fd41ee0e0907a830b17a40c250778b8241dc3528479202e435614c8154a09f0e642d4904ea1a73cb41c250cb8736432a868c5eb05d23e12249c07d1ed1122e249848a87630e641d841eb837207aa846c1b90b9e4232867c35d067941960dc90ad04c2419208ac1150109081603c81c105da0812866c5bb20ed3d6e0e08f5aa19712ac1e750578372415a3d6c48f09fd1de628487790f5a1e0a7adc2e71eb543262e79068a18f01dc7b550c58b5217242f947178f5e1c5c81a507b8bd641ea861c635218317ac33747a18dc21e842f950bf8f421b82267cfeb0101132e26784ca8dbf1b7c142878b0e6542f62ef83df1efd42ee1d1807b09aa0f6a819c065206542e62ef83d9874601c41ec46e98f5e1ba23d1c7a90f4542de3968284a16b04441258284a1670074088509983724262858c04101411e962db87a4a0d708b413747a5891e41aa39ec7c30e7a0c7237bc6f70f4a1b72857c1b90236094c0448feb03c941a60dc9068a14712ac85150ad8ba211341e650a38736176485190ab859e41b2854c0410139429e1d185df08220f62250c1c11eb5127624e850d094142961538926a0c701a483143c387420f0a851d05d079d42861e6909f81ee1bb43b0509d866209ba84dc5a3045e188c13a509983d20a1c396c72d0e2d425e2fd90958b1619ba849c37705de0c841c750918bc20844847c41720f9423616781eaa1070e840259082a0c7418c82e808b8372022a845c2b502bd422609a816ca10f16542cb8026a10b092c085505da0ba1d8a841c43b078110e621c84330a4d132e2658526a103017483142038382080a83fc5df081241f62db85fa9ff306e402d808b8bae3fe2044c0890002022a83dc2e9040541e61cc8031076141ae1d0906aa0ef18d435286549fcb1bec38347559fca1d5283ac1b90bae0b6c0f550738bbe41c61d1840d07b1)) (q (ReplayFast.packedGroup 6 0x6c289ec5c500a23a4289dc07905ce080a89cc04d0b860ae40ef42f7880e0bda89bc4d11ed544d62d590a4a267171402883c4a26317341f9802f225f16ac3d0512d8062021a895c5ab0b92421485241158056015c08a512980a20f0a3d0c7a10109449e26084bd0a4d1c4638881ce9f4b123c7d250cb8b92110c8654f6980a23da2375c04f0dd5449611c82849ed3082c7b450fd8b6e43f282bc5d320ad448e11c80caa24308542dc911f8562077a88ec07d1f15446e2d883ae833b16c40ce5119851e0bca38ec5df05891c4638881548de71bcc38e51178b6e104c2fd5115859e2a12884c5d300b604741309107810a44167f581e8a20717842fd50ff80f23da287ec409078143ee2f682009fbf174402e802b0886048c7ef50ef80ae3f7485650e380de0282870c3eb0be5437e2178a92a1af018436a9068a197435c1e64f51875e3d442f94e0180d604a40568e00a18701ac094809ca14b00d411c81cca14700ec84fc2a3039d426e03282cf03d5425e2638600a11f16e40ee508d86f23bf2842cf870f3617ca83dc5ed21d9413e2229104a09314fc24c903f8a2a15c27f4c0690bb2415a7edc47d07613e6622889309f0b16c40e68f5307613da62f085b91d23080c10081df1e420772746c5c503bd3a2e2e281dc9d1301b404d4e879f0e0bfc0e74e8180e2429a388c6f30e212a2617d82f5059e2a2273ac03d0b5617cc3cd8f5d1f0e0ebc0e6842d04664102701c03d0762073c23c90de9b3f173c6cf418f821e3804836801d031d1c862ec806904aa110c3904deb807637aa700c5d900d2043c84281e89bfb09b42f38f769bf709b47464df79d0e35f26dfc5cd0f361e647ae8fc91f7a114c1e6475f80ce432a09cc1391b091d3e1bb8390832300dc21781908dc71c9437147178ad21bbc3c7419188c61da43b38f5d1f9206422dac063215a095c84f41398e2e04e473a85b50e9e18bc705474f888a018c1ef907b1c1217541e6875f1eba380c6fb867b1c02381c20a8dfd0b523a44882856709fa11e424883b1007636fa2dace75088a0f1c38b806f038204e46fd8e81083208442f08e010402080c345868506fa381c70485b50c6a3de484d874f12013a066fd8e030d061a2470490c31c0d39ee24a83c49cf302bc1184e759cea37fa6fbcdf71c0539d638b806f1ed137de73c868120f6382238bcd851bee04e41ef87171b4a37e26cdcd551af91c5e6fb81390e2e10446ff4161892e058238bc1390e2e38042078dfe8e2f04e41ef84e31cf239d420d80711c06173c34086871b361c5c864810f0f3244346fe4e799c061a346fd4e758272102c6ff4deb88fa0eb26f4c0652119373e2f28f6a9b9b0b6c2568a889b4f14fc24c4da580c2412238bc5cf1cea39ec73c910d0bd23e143cc82c70e2d368627489349b3f3a048644d9b8b9e018434086871b3616a42f9879b0f323d740878751219207ac6e691151bd1366e6f58e8b1f323a226bdc5fd0f11063e16381828273361409c818f00de3e5c6bd8dfe9b33055c0a34d7d806e43fa6bdc44513f916962d683b0831f063c6c2444783d641741e742f7891e0f0a0c7c601027243f48774139888e04e46cc806f1f2e063c88480450422028209cc139088e35f46e7806505ee16946cf818f0bb216dc7d6842d1af6028c0898e830a02423c6d385670bb612cc6d183d11fc211926bdc139088e35f46e782f70b4a063c3d28d7b209a36946cf85d90432366c16082a720660f244e942f7a212368488382f7209a369c33d8da48ddb0c7c17c46c78d8e03da223c4470c02028c09690830dd93eb60228e8f8b6e0f02223c601088e373c74890a31d1d3a4608f8df89d1f0864376904d0f4a0b046fd8dbf214a381a742c5170ae93a0e2ee85fa9cff0dec0d54e77859e440a3a7c74f1bfd39be2ee909695c72b8c0b58ad29baf17748374dcf8c02413a376cdff07c237f2363c6ed0d8d36762a28d71893235be28e843c9aab1dac3ab47b58ac606b23b0c0a90d851d3e70084ab1bad1bae24a874e8c0301c41eb45a580e21ed2223d0fb00e24142220c429016d09e661f8c410a4d097e1be827884b30cc417c41398b4a00fc09c8fe8833b10bc1d74191875e15ec1e6413980da16940078183058e05fc0ce81390f6a00fc10882590c02367c6b88e771cde047c0c84259827208442d2809300da003c0c182c704b21ed4020803f04be440c6b78d9884bf367c6b881190dd5096603681390f6a1694022800f1d0a05fc0c1837f21c606c20c8c0a900c2094c81f418f9b3e0f846ce41398b4a00fc0228029001e01b47ed87611f5a05fc0c180a3222e04e47bc82e71aaa11147478e910d0639fa09cc113033a010401f8045005236142228441088e3a3c6b88e831b9e39bc054839921fe06e403087530d7e1ba409c813701ea06440c7825904be438288bc06d0b4a003c0c1817f06fe011401f87610362142c28b843d162e37f42178d5aa1fb11146ff476180da1d827edc5a5007e0114014806d0ec23eb47ed8d559b42367c6aa8d9d0b9a3a1c87f4fdb9f5a01b42d28045007e1d840498fdb088a35be4b3811f023235ba7edcd71023224b27d6c06d07ad3a1e7a8910c9d033f6c886476187ae3a1c74783f71d0516960368fad0b4a028410c8dfa8b4b01b4050806d1f5a0f5c87e809d025a16943b0820d1b36111473f476187ae) (ReplayFast.packedGroup 6 0x3e340138b7d005201345b18b9524922d9e9298b66972b1b648228f5d0f3e1694862910d17222e342e585cf0bfa2e545b886351fdd1e860c5818d170232ac2e6805d1f1a2df401887a099572db45c08c9b80ba44c263dc08500ba3062608c0a9022e16d622685b496b713147b54b3f898a434233ac3b5004d137e606818b031a137c33a8b2916863e3459a912b16a618ac5af4675981a138c0c5818d0d1a1a1c3408b3f1f1a2d5c33a8b911956313c8a9912b00b6015c6818c73177a0ba46fe4b57972a314c8a9912b00b6015c6838c7724762efa33ac18d03163e341d08675219a2e6462b91532256016c63d4675831a062c7c6867517322d5c62b4675892a18d40c6818b1f1a16f419283330d4a195c15d862b16b645642e485250a36144c29086d9208a1bc43cf85f30b562db45e2802b1fbe41dc13c81350bd22fa426a867496b72e346258b57a47e44d259fc5130a42326c6618ccb1822331a26fc4e307521a34343868109be144c2908b3f16ae2d7c5ad8c118b76433431a86a523ce126226fc68d1a1e137c7ae879b218a1a0434383a909c6144c2908d13092e486c24c8c111a0e342c65386350d4a479a689d259182318ac6084d0f80621a0434385a90db241147ae879f0762431423c9259245217342e79255074618ac6898c7b1a1d49666838d0b219a340a845c05d079d30468a78b9889bf00c42d487510762137c23c8c11229e2d8c8458b9098f716ec31a90cd1a1631ec92bc5fd1fdd495666f8ce3219a336a929c18b0312131c0bf52518b5216ac63f8051186d493e0ed8248a49b0174043508783160634843524b8b6e104c8814951824a10bc4a8524980b20202923c0a9022e032a922c05d031a0624088826d16e2176491052439976317c02d85cf244149061ef84052292334a91fc713208a453a91ec3ed0806333a91dc18d031248e61368110a46f3e1c397523597ea326c919c2e7207948c62a99200a1130164844522f84ae045c142522d82222eea915c5e104011cb612a85d300b60a1439681e8a45342fc8865227a44e095c1298c6ea44f149428d85130a422e9c12a8bbaa44b06340c48110a447317c1298bae90ff062c0c6887ea44306340c481111e9e092c089910690ff07740df858d004d21f61b3838690f7062c0c6887d10fe009a3edc18b031a1f6c9108027110621fc227887aa443220443e844f10f11f6e0c5818d2442009c441887f10ae026422987daa443220443e88550132114c3ec521f80ba17343d0c5a90f411e062a3835d0f0144f62f6807d2279487606481988c1718947bf46058c0a182c2d1521b8b7a16ec24b521983860704137521782e205dc01352158aa214c43774277857209da909c6090c06168a908c64b0ca2168a907c55123863e842b4520d86fe15940bc81aea417164c2c3865aa413108c20e85df1ed5481e1bf81750355481629891ff1eb215a2901c5f507a6106a900c1a30e0b1c142b451ff869e02fc0cc51fd89e213ac50f51fb83de09ca8fcc5870b2218628fbc0b901c604b28efc5ff085546b60f7831286570dd48ef41f186460c7c0f891ac84ef170c0f0427384ee0cac13951bf8ab246fa575c30306022baa8fac663096d47ce3bb8f0d230d099630f8264a3e33bdc35751ef8a5e3d328f6c477028d47ae1ac86b9072547862af83750cd247828f4c07503f9183630687b89e270dd4789519b8292466a8f3c2b50cad1d16332828d0e8a1aba8f2c6430cc6478e34890f4a3c305ac35991df9e0206927bec0e31ef94776132872b8e121caa8bac53f22e9476e0f78270a3b31adc05251d78a721a8a7d5c5391f5512de23584e7096d47562b085748c1b1dcc24246078c1a181c2d151d386d246a62ab91a8a3a318f487a51cf8cc647361b486aea3971efc8c351c98ef612da8e3c309071d471677f91c38aa245e23e0c46b09ce198c24287c10d5d47062ac8eff237f0dd48d44f438ab20dd43318f43230d46f62a08570819b03440668026a37716f41e151b98cc2059c17a51b78f663bfc8dac55f22f146ce78d86a0a36317041e051af88e6051a8d6c0ff04dd46ae35a8576a353198c35751a78f663d328d2c5bf03bd468e1a991a18a7a1a828cfc1d3057946761ab9180a33718f415f4b018cc61994580519986a61a828cbc5351e9946561ac9180a2ef0e048bb519386ea3c0c35751918bd20f528c7c61f0d6146363e2918b9e1a3d328c4c5350c821a7a8c3c64121e946167a0869e8e7f1cfc3e551838ee6120a8c0c379072545fe33486aea2fb3bfc8bc517b8ab645e61b786650d5d0a86150823ea2eb15848ba517782023f8a8bac4f50ae545ce08082748ef71dec3e551718bd20f62349c7b90da21a4a8b7c42b0a4d45b61bb83051df545ae0b3866105e545a60f7826ea2cf01ec1eb516580b60fc42ec875d810e1d741e751638b6242928b0c931124a03cc48f515f8b72457602181dca2b7015c08d8080a147428c38680889e2301cc7885159824e02228abc5d903d1433e32d8655051e433a7f3d0a502423f9a8aad045011142ce03990b3030d454e01781211fce44d28a8c565035d453e0918088a29b173c8a5c5ab0be5452603b90e6a28f0ac40af5145826225222d2c4810b49111e25182c7088d37ee03a8dfaa2870a8c0e451298b8a44a28a0c70d039d448602691209c0716c4701513f8aca))) (q (q (ReplayFast.packedGroup 6 0x76c01584df033a160465986758c521b0a2c0c58109be0c9419b81c7049219d44d583a1064a0cdc0e38249181a049c0c5818d0e1a009c09887d894d316bc66d470d864a0cdc0e38249181a00ac093840d009e0ed41dd894f158604ac5348bd502a6022438681c894d300ac0c6818900ba3f7c7f380850af61b647c381c9022248840a98bc917ba07bc6fe46758316063442a8a6910ae299c33a8fc689bf30340ea840d03b6149428d85130a422bd413c8fdf09bd2bd62c0802b181a049c0ea840d03b614940c58513031a3e3421e8b35132a082c631805b010a1b6436b86e5021e491c82b8af4965332fc5948bae966b01740c6818b1f1a16040158c0d024e075420681db010a3f7c36c86db0dca1cc49238b3515eb082c57a4b358a4a144c21e8c0d031a06244a490b502552ca66fd8c5e95eb18a429283370a360cb42898521031a0624138922c8d873f7c65f45ad8886118a2c0caf50db2303411c802b03aa10340ed8b29166a3f7c26f8fdf07363d74119802b031606347c68629197e0ebc2c085ad1a062d1c3618bdc966b3d7411c82330316063461f8f8d19660e641d785810b5a336c5a38bd50d8702ec3614b29981a049c0ea840d03b614940c58513031a017402d8c63187e3e34105843d22892bd68ac8c0c91ab00ac3aac1270105137e3148c4a83b714940c58513031a2e245a78cd30056049c1f6839b00ba137c0ed8239188e06fc7c6843d083e32ec46a88d90176009c0268bd90d861b6404146c39eba1b0c0a683ac83b72e245a78cd3024e137c02e83ed005614940c58513031a2ca462381bf1f1a10f420f8cbb157e2364013804d03b62f6457a815301061d541d64b2989be01741f6802b031a06247ef80851fce33d436c857b0dca491c5db9221022209b463544df80ba0fb4015818b031a06242178cbb1f1a311c11c80851fce1b6c2bd87311ffa111485a8bb6881b07542068c20833b0fe40ce440da17a3e2c0c6818b0746137c0e08027181a3e042068add0c5e2e6467991590db22e447ae8ccb18ae10bc0268deb17c92b763178b5e89bf137c85e84df0c522fd459c8b2909be303419b818b064a0cb40c6827116a6095456e8f8d0812092459a8239155d2b7659485250a2610f45a1842f14ea17e456e4bf5981a049c26f8bf516e2016c6758cb717d2021436b810f20ae342e3148b8c996f33ac5fa8b7100b63034093818b031a3e3465b8b57171a02147f5905699d72fd45b88c0d024e062c0c683f916fa3e3465b8b57099e2e325fac4df217a2fd265bc62909bd32ae8928c3c899f016c267905697eb303409384df17ea18a401583a30316063465581bf004e013465b805b010a1b6436b8f5d021e415c65f8bdd085e37ac8398cea996f32ac0c6818b074606fc013804d0bbe317c5e4842f01121b647ae8deb20e2319a655c02b1956317c619819da2c63d4c0ce4cab8056016c04286d90dae3e1c08790571896458c65f4bf59f16137e1e381d5181a0cdc0c58325031a2e245a78c6b0056048402d8bf519ea137c65d8f8d0492311c10f8239128204ac9208fe70af6488226fc05b024200ac21783f9010a1b6436b8f5d021e0ebc2bd878b03d2137c5db4bf580b60484015818b031a095482b871b0e3e1cc48228285010a08e41fc8c471f1a32ea5f5c27124492fa6015803116f92e562e88ffc97231b647c3916319952d9e7dd80ca96af00bc0158b6c968f013413b4b2d80ba3f7484041d596ae17f40ea83df181a0cdc0c58325066614840c68b5b074216f47c6824916ce2ca459a8239006a44d41f58401024a1c3c5a38b4b0dce17948a4910b165a04ac26292470fb210b42d183bd0c32192431d4b67880a07525abc1d5031606345ab8f8d16b710141fb8b4296af0754606818d031210145948b53166a08e489a81250e1e1cc49178285165a092c09881068f4333ac8628cb68aff043c3c844df849648920eacc0d1666137c0c68189024e1e8401581d50afe2d5c2e6805d19363ff4221844518962e94910811104da30ca5abc5f10a4a146c289852104f2454c895805b00ae016466b8c6317622fe46fd8dfd05ce08922ccccb3193630f22bfc02b024e17c40c5818d03123e342cc8cb30b9a3ff47ef8445197e2ebc91c924283ab2ccc60684df0f42062c0c681d50afe310c7c68cb70b3335f43ad86e1229d15fe8a9912b00b6015c6758c6724762ed20eacc0d09be2ccc3d0812716ae30142f88c0d1666137c3d08b670c62049c5ab83a3005614940c58513031a06fc7c68027087a01345ad8cbf17a217245c885f30afe16042d38cc30d4a494c0ea8bf500b2492409a86d9172a1b0a0eac5bf03ae075432b85990c312e5605e8994972300ac3cd879f1eba4114924925317212d6e5ad879b1eba35f25add0c5221a171c2e58b5b1a0d2d9e0938b57031606343158b670db23d7462b8f8d1afa332a5c8c18b031a2fa47c68d7d17e92d9e0158115010a016c02c925317d648ec5ce4b57847244d48a9870f00ae016439882850496494c9128b9c8f43049c5c287a107462e545b685ab005e2d9c36c90451eba3e1c3cf81cf229a2dc40e08b910be62df42e485cb080e2e345ab84c522152e4614c8b6d005e16ac19285130762431488684790c8a2e342e385cb172217f43158b5702ca19625b3c08500b22d9a5cac7a10746062c0c681bf0b7e) (ReplayFast.packedGroup 6 0x824192833704921494289843d0cea1d6436186df0e1a0fdc26f46c38a4a30340ce81db0a26070444d843d081a16b419283370412092433a81250ed2024c36189528eb3334c6238cf51976110c11c842f158919d60e0818b031a0e8c2f68027012e3dfa2d6cc0d033a076c20685ad0382226c19b818b065a06340c487590086421c013820104ea042408983a30ce91d66606819d03b610342d685250a26070444d843d066e0c941248769005201043ed85ed21f6092c3ac812510ae254404a8f7e90af32ec61e8cab246e44d23accb8916fa0fdc3ac47db8a4a144c21e8a6b0d871b0c3db842f12a2025455f83e107ee334a3dbccb3088632fa3b4c18b031a009c43d858d0b361864441863108a21ad444445ad846616b4021887e8b5b070444d86df0b5a0fdc5c48239188d16b60e0889b0dbe062c0c685ad0e1a0e8c013802900821d6411c8c47189617246fb475996da2e245c68b630b62172473e90c50f363e1c0a981ce8b5b226c36f818b031a0f1c26f8b6d17122e3436185b110ca2a54865802700c602547a78b6089bf049411c842f188e312c6cd85ac881b06740ed8c0d04221034119915f09bd1b7e36f8b7c881b0cdc19681db0bc20674108820104ea070444d818d0312103408481130ceb2da460c8c25182a0646221842f032116ce2d985fa881b10443db41db83b6103433a44df8ed22da2206c1db09be06742068c190b03102c8a4440d981a06742c08325066e092426f86290a4a144c21e840d16d2305461083f70fb51c36292851b0a2614845c0823904f1076e26f8325066e1604124819d181a215c38692270c52225c01a8239119e44d438787130dce1d640ed8d7d2445076e09285bd008a226c3ec81db01320f0421692471762011484390ec919f2edc1298c6a912f30cc1298ba48e1b303442b832d066e09bc26f83250b0209240ce870d0b2e21cc11c80c9187e225c8768fc68e1b303442b8125065a0cdc13784df033a062c0c6840d0e1a009a44dc18b031a0e84022802690af0cb419b826f09be06746068b8116e22d8408f82530746062c0c6870d210e009c7bf885901321f72386c5250a26011421e870d12b2256c4a1844f012e255a386c095012629dc539844f14e9137e0ce8c0d066e062c196818d09be215c137870d16e22d8408f844504a629dc44d895b0126009a386c32d066e215c137852509be0c942c08249033a3034289870d11b210f4467842f11d2253c11c8abf012a25424a7c125186643cc5d285d9088a02a412990a091d3062c0c6802710f6253c47448d9865a0cdc137870d024a062c0c68045210e009c2ce88d90c4e489a4a7c239129311145d248d98fba224c04c88588e1b062c0c683e1119e0114013870d0c52489c439889b0472368a467cc3d175e317c11c844504a62ac242bc4df064a0cdc2c08249033a3034292851316d219d43148857087a1f6c1f583e119751f6e09287db1132227404990df182922764b280c9129d226604b8095129203244a047db824a062c0c687db004d215e092818b031a0114013870d0fb71f6c602823903b602643ec47db90f21da611c8c048e1b0c9419983df07d60fa48dd8c4719ce1234247823919f22f6416182a910e919d619b832d17d5137e1928581181a146c19685130742137c5be8b7116da0f8403485d9007a1c845c686290c562e24886879b0f323d747c3810f1f923ef43c181e91fea09ec22883930aea233a26fc675064a0cdc2c082490a4a144c1d0843d00260674606818d031204243ed84df0dbf08e461e44df885e0f8426f4675866e149428983a1087a3034196826f0cea1b7c91386290e1a31ac62f87338b9a0fac6fb470d8bb2094c5d783e11bee2eda36fc899113a10bc2228bae8ceb2dc45b0844504a622722c0c18d03163e342928513087a06fc0ce8043004e10346068b69031a062c0df8043004e3e3460a8125085e0f843f184df91b20264430440d874630620edc18b031a215442b802683ab17647fe419d89be1da40ce8c0d03aa10340ed8675089e1b7c386842f17021604361470d9966110c3148cbe8dbf067426f87690cea113c606812703aa10340ed85250316146c2898521031a3e3431486c30dbe09e466b82390e1a1ccc82291588dbf149428d85130a4206340c4805d088611146258bbb04720444042824b0dbd1b0e3618b808ed3062c0c68b571f1a2fa233ac4df081a19d45c083ed181a049c0ea81db1ffa1744685467589be067460681d5081a076c217876919660fb433a476989be30340ce81d5081a076c19b818b064a06347c68249085a18a40c6818b1f1a049c2d985250a36144c2908add04f2335c11c870d14d61da439785f9247a3e1c1de90a5091a29a256ec62f031a062c7c683ed0ed208e462b4769958217e4535419187c200dc23181910ed20014561c6e5019506760ce84df981a10340ea8add03b5067660681d5081a076c292818b0a36144c290818d024e06741f683f9170232cc7c682790472137c386862919ad1c360c68189245e0a148338bb089bf00ac39787330dca020682280cb000a02020cecc0d024e075420681db033a137c5c046c388862e3226fc05d0316063426f8b6d1f1a2fa45be80850db21b6c7ae876b075e16b42bd8b8d1ffa1606222924516c1137e02e802f010a1b6c3b585ad1a15067660681d5081a)) (q (ReplayFast.packedGroup 6 0x17408a81f7831a259406c4115a4a2432a07bc0f503ee070408a80f70f46335c2e48789218a1ea68aa879e8f13062c0c68cb30742012c013878900aa44ba3d1c18d00ba17347fe80850db241147c3879f08861ea413b8cbf0f4610ec3c1823301bd09de2e682768f5317340258cbf04ef16a487040f78382062c0c680010052000c018802f005a1e8c3c485b50c4201d401383a10b322f44122827701ee330a3c4c5250a36144c290818d04f21e2465947a3831a32fc3c48c4a8c4306345d78789174904560fb80f5031a320c64785cd022a225c2bec0290f45045664181c100ea04540c5818d005200c401383a118fd07de07a818d03ee016c2e7857d1906323c3d48bab0c4223647fe87a3806200bc63f8c370f1310ec374c24501bd188602d800b005248822bec1f701ea30942e7805b031a095482b87af0dbe1c6c38f857d0b5208cc3d190450c42021401480df08761eda0fbc0f500fe318c637805d193630cc2df8a75048a012411181e1056631cc07bc5a7219503d607a87db01ed045646c8ffc81ef025c19b832d00ea09c403f889881eb03d404b805503b607dc6698c8317622e040548405022a1b5c374878901ee095c3ed8cd68f131f6c4418bb083ef07dc07a809700aa076c3c483f30b9a2afc56e802b010a3ff436b90451f921e7c222887b00aa01e45ce8787177e17342df801b0bfa3fbc57a90e095bb17341f98b6115ba1b5c7e490f8957f0fcc55f802b16ea2d846d28b70957f025c1f9805503b6149428d85130a42021436b810f157e2eac5d39057177618ac5e14abf87e617340ed8953888a3ff24a4c5a9075d1e2e2ec878a8f13322c5db8b8907da304467a862b1a0107de07a809700aa076c5ab8953010a1b647c381f719a6320c3868783187d07de3c481db16ae03d44a981f70b9a3ff464d894883ef025c03f821f03ee01e40ed805516ae03d44a980850dae3f2436c8f870032322c6238b89176e2ffc8b18fe718221e1c65d85af19ea33f46bd8cf892a70fb42028cd28f1301fc3c44897912e320c5d58c8b191e17242268ffc8f13076c55f809681eb076c04b807f00fa01dc07a821f157d15fe6358c6f218a317a07ac07f012e01f41968077066e09bc03d805503b604ac3c4857f01ea10145db40f5880a2e245ff8c6b119e00ac05480f50dae49222bfc07700f601f402a857f17122ffc5db8c6b119e254a2bfc07d00ee2b8c913895b0afe2e9c5dc8b610056133a2bfcadd08921b5c2bf8c6e95c700642fe85bf003617942d1807700f601f402a8ae3174e2e745b085cf0056021436b9045021e1e7c82585f3177e2bd62d3863517792b8e03e8add0dae043c8648c0895bb04545b44789812e01dc03e807b003231645d58c8b16ea2fbc2e7802b080a442408a8c8f0db21b5c82285fd0bca3d74087879f1afa412c63f8c970f12324c562c5a70be52afe09587a78fb61e9a53ac04914e929de24a8687189d29d62df824503b929ce7a78a6b8252025a4b5c18d12d6025a51ec261089a2b8c51e4a69801600fc04b496ba006259630980d692b348cc74447118b5e0aa438849538056045405480f50dad079612982cf22b63fac0f246bf831606340e0807d004d160e13085d308923eca07ac1b90dd2043c0f481e501ea160c0b486be92a310142e7912e929f421c7bf494b888a3062475c55f034523a603b922491b3110c641489d9f5e226e783838691330624098810c912f322c1f98c8291132a5453980f31451220e224844519ad21fe03e90fa90f7149428d85130a422eec2218bb090af111453b47e387d6413a3edc62b185d1e9e0c4893b0a4a0cdc28d832d0a26148413a894b128603cc5d58bbb244e110c03e8bb08ed344d491b82848eb30fb47ef46df84aa42dc82b46c39f360552305c3f10f4d1036255916483b7025c6068b69022e04845d0806b1665067601e85b10d86458a04bc5250a2606740ed81c1113610f4606833703160c940c68b69024a103410882090492182c1d180270126025c44e875907ee1b7c49147599976311c11c89508c17182c65d8c4719a610bc01b82390b6207341f086c39ea60eba305c5250a36144c29086750c1635f46fb875b0b9a1b3489a82788c1732cc61e85cd0b5b44d42d59084881b06740ed81c1113616b4305840d0ceb0fac1fb8cb2881b182c2d681db081a179c100824b181a2da4092861b033a070444d81e30cea32cc59485cd00c602a422290a08ceb06340c581db038219d40138c0d081a37ec5b481250a4a144c0ce889b087a10bc09687e28ceb182c60685ad03b61494289819d0382226c21e840d1bf62da40928337064a010c1248675085e35f43ab875b0ed61b342319135174a111461f460b981a16b40ed85250a2606740e0889b087a10342f3820116d2049419b818b064a06341d180270086092430586751afa1d6c3669135180919d602186df1132299a305c3df0c1516b60ed85250a2606740e0889b087a10343148dfb181a2da4092833703160c940c68cbb085e16b41d18027008609246238239135516b65db889b1976062c0c68cd307c211144758b1712d6025401344df87060c4a206c19d03b6070444d818b081a16b4106820909be2db45c48b8d16fa2de401e85ab07ee43143cd8f5d1f0e0ec40e78fb908f20a645b1804102c5137e606819d03b6070444d840d0b5a) (ReplayFast.packedGroup 6 0x7de0358a6a831b0cb419b832503b60634199806f04de023403881f7199e321c5da8c6704a6215a0fbc32503b60634199806f00e2044c19283df03ee420c02a83e908022ec45c08c6319a602a4314858319ad0cce1ef8a69012e421c8418f7f03ef305460e83e3183106360ed8a69031606340fb857f1742166401383a312960cca2cccc0d17420cb40e092191126094c604457f94d2062c0c680990afe009c1d187908aff0cb40e0921910b230245d08253181907de047808d1325076e534896b03ee0f7c53483250a361484038806f012201ac03684d91242076c80187a7087615fc09c41f7864a146c29081f7012e076c038806d09b2166433a8c8b19062fbc6438621095625a233ac32503ee025c0ed832d00de0cdc035826f124a166403888cf125a18861f58401199d16660fb809700e2146c290832500da1364196806f066e01ac13781db0c5218849138599042e250a310c32d00de0cdc035826f00e21b3462c4599812e01c4035832d00de0cdc13781db244e1d6c4ab895d12b60f24386457f831a035c1199003085a1e9c2cc87a10b6215fa0fbca6903ed0c963ab832500e2103c534894e864b00a459986210f1229a41928097210619d460c8333088a29cc5d043338316063446d88dd004d0c9653486210f120cdc192832d06660624037806b04de1edc4328c6317624324129811f0e361f6c3988675050a16f48268fcd210608cc386848f03ba078410982be90cb01ac5d087890c421edc196806f066e01ac137818907d6047c3edc889011a24fc4ab47b7865a01bc19b806b04de06246418bab07d611144448adf149e023407289668c43188461047a7831a091406b47a19966317c6d28bae8aff00f42bf4599986e31fc01e85988f1300a459987a107be188420a87a7007e1e240fb8cd31906318c65981291b3e2ec23d3c09703b6023c048806b0f4d1e260c5818d007e07dc04c8129011e1e244318865004d1e860c5818d03821d5c0378097007e07dc013809914d61e464328c190f1311145d0475b83b60cdc192894d1286085c124475780522cca3a8c03d0b620732366cc83191e01ac5d5844d04c2270232dc61301b100a601486218c5e30ba2ccc18d01b2035c2168233048a30dc2d8857f875e3d4c0e6457d88862e5207ac153124d00a603f80f500520f7c8418b5b184100a60148c20822b046c04240f780b61eba014c0f701ea00a408a800b0096011c024857d0afe30342cc923b0c4216a43d490c5221a312c5ee85cb2146341c65382e92016092c32d87570eb61cc43668287039e0e0c7c1465ba18a16943a88d03167e1e82310c189187a2f442d58cbf0b9217cc3cd879f1f0e41147dc924924691666005804b0afe012402383a30c4230f45e88baf0b56015c04286d9208a3e1c3cf81cf0be60aa42e585c91986331c2cc8cbe8c43002c2bf8049008e0e8c03f865b1f7a10b409780dd04661e2436c90451f0e1e7c3c190c5221a2f142e585a50c411e2604280571741196e0c4875b1eba1b843cd8085221a015c02c85cb173a2efc176903c8c43312c6298c4f0b3317f431a85bb1fdd15fe0c48113024e04747ff8baa8afb0454005857d0226049c08e8f728afb022407a81150092011c0258011005203dc822879f0afa15fc02d89508aff41143cf86d91eba0e8c62f857f179217f42f285a5221a31cc2e585bb18ee18d42d1457d987a30cc292c5a90a27173c2f94115805203dc1d180f50316063435f8115085a10ec2be85130a4a021436c86d71eba043c3db8fbd187a317c0df8791004e01dc31045258316063402a805b004e06fc619451381ea00a408a857d01ee0e8c35f85250a2515f60c68113024e1e22292c43b085a1b648228f5d0f3e3ef48a68c5e822b03dc1d186bf005203d40c680df200608cc08981150f061c4c8228513810a016c6044115a006044c0c680df048a0e8c35f8c371866016c2e780850dae4114087879f0f22443c8868512805303dc1d180f500fe06340148031005e00b435f81150b7a10ec84183c501be101c1228c4314ee2f12289c621049623a208acc3d17a216fc53a824503c20ac411140f781ea01fc07b81150a2600a4018802f005a149421d8c148a4b063406f8245187a2f142de9083078a123c21045138afa049c28986d918f5144e09385250a36144c290818d1eba3e1c2cc8c151f7a10b406f8233048a1e0c90f82788b33049c03f85250a36144c290818d0b7a10ec84183c501be10842468233048a1e0c13c8c4f00ba17342d38085217e43822bec00b0096012432d857d085a034c2cc8f5d129232cc61e87a3824e326a32dc049001608cc06885991f0e1e0c60245998b321b640434599831a062402e805b00ae318c5d8826d020d15f602480470096062406e81130afa1b64042805d00b601646598bd5187e318c5fc85a9214648cc64f457d8b323e1c7ae85a9076211e490f8bd5187e16940e78cdb053216ec044865b208a18d43cf8cdf0b96443208ac18d190601742e681150afa021436c90451eba3e1c3cf87a30f6e037c92885f28f6f10b421d8fbd18fd1e8e11982450f0630da2bec18d0af9045602e818d02260454014803101b210ec63f41158226063408a80d90f13035c216843b0466091463f8fbd186e1d6c3668782822b012c63f85cd1b7e443207bc0f501ee044c0938c83191e)))) (q (q (q (ReplayFast.packedGroup 6 0x1be47828a3f06ea33aa51bca2d06aa1adc5598a3706e20e441bb8ab8833f0d54653819e8e571b4c3e546c58d8a021a0cfc3550c7a344c1b98b7d033e0a3c1bb8bdd04fa08a45f48a61187e2e040f1872a97d32fa45a94bdd945a2b3c5ee8c7e833f344c31e8a2d06e630145be8ab9199e30341a8822904fa067c3d991d0999f333c5304be597ca08ea55ccc7f0e121f2c55c4d138c7a28b46874cf38e0633ca687cae917d23022606cbe918191cae39582629a1702fc5674d078a3e144424c4c05961a30145238d038df20dcc67ecf05170133ae5be88ea94f729ec13e8a6c945b18445164ccb9e5a0e1a64dccd3007e326a61fc55f06ea0a3c1788cf517d719840b3902a949b03040ca4a2d987e332c5168379070229341be8aff0cca2fac55f4b9186a619d253bc663157d29ae1a98f1c945b30fc4fb8ceb19960ddc67e8f6706f60ca41ad8233022628b40e98a770576184c2dd8583014a18bc112806f17223ddc2c98b7d0caa36446c68d851b1611e41f58a6a99fb28b40e9821d160718bc0524a2d99960dec1bb8361144628b456b8a4717021c1c37d83530c262c0a516cccb06f628b25c8c06b1721332e61f8ccb13ed33e61ba855f20523c4a584c6631611325e1ba8c9699eb0a3c1774ba786a62e9a61ec3531879310e05c8c4299e71efc3514ccb999633ae185899c8cb7196c1244cdf835e01cc0d84cdb8f663bfc43d4cd79c1a36241308e2299a700fc04d4c5780da05f2516cc57145a333e3328abe99970d6c61f838f13ed331e77f86ac998717743384cbf86a63c7438191ca99771c243e58892996f15641ba887b02d640a2659c3732351042e0d5806b021532ae036818298670d4c6194c97845609bc7a580e30c36325c4754ca786f60e3a64fc06f0405326e00a80d8992f3c047894c3f870630fa649c5390d41323e1be81d3060e07bc7a58629043930fe5118c8f068e08ac61f899c991f316413f89c6974f3c7487a8149174d06b60bb81ac98f7052463d4c8b868e1a7a643c6bd1c6d320e33b8c3098ff28dc5c08ab294b728dc4328a5a98f702e40c9425b84b61ab263bc55b0d5d067e072819e98e72f444324c6f97a219d2635cfe50ce9319e05f8d5e98c70d1433a4c5f8ab6463a62cc6bd1c51315e53d80e5145930861b38b709573308455c4c53912645ac0d04c4f8df60a0460e4c4b838e0b025dac1c51769311e7898f7d11d530fe61f8f2a987b14f461e4c438da61c3261fc53d017230f63508f470e1930de19482ba98673c348d0419f9e0a1c9c0cf873c984346d451b4b818abe2e025b6c85716d92e661a38b99071130763a58388981b2d4c51b4c0996a62aca602cb531571096e18d825b05b92ffe1b881a297f33c343504bf583160a4478f4bef8a7a0d4c5f48196977704145dd4beb81ce2c3a5f4cf4721e92f9639286fe960719d45814bdd91121c1a5ecc65505812f5618089e897a33cb41c4442788d6109a5e4c5c9178b120473e4bc381721c325dfca1f02d626125dec33106460af25ddc103004d2ee60d78f2903052ede149863a976b0a440134bb18992106a5d7cfaf06e247720cfc26305aa067a5d5c74b0df62d4a5d3c63d05852e961408a6c9743012c2114b9d84fe0a045594b8d86ca2e325ccc74b1e1a1c6a061c28101852e567da8d5f023236225c8cfb7201e3caa5c6c36315ad2e260918d5e970f0a4c19e4b8587420e8c20d4b8181ca068a58ec67516392df65be8ae501ce28fa5bec0e501d2295a5bcc04b07892dd600e818283973e1c0e542ab884643ac20d41fd80de07f2118c22b06b600a41558248816702cc1184b7181ce15740d14b6d8d820e1a5b1c55903452d861b381a296b71d2c37d867481870d1c7d580c30f7e0c64360838896af15640d04b538a7a47fa5a1c6230c4a168a0f2c05b03c91f8e08f87e2967f0fc49264b2d87e22cb259cc3eb21952cd62e690e09667082c87f4b2987ee37da58bc3f71b3d2bd602d90ae95c7016c7f6432d8b5e0cb24acc20d12b12b760169248957f157c8c94a7786b6467a539c039228529ae01e8f8494d300ec7ed4a4f89e2444a4b5c06120d111b61cf846c91d30d3c47448938abe224a43dc36f10f51c361a9870c92d300f488d496580d2455a2d2c03b0b4925762f2913692af01b4809495186a2475a17bc04f05ed06161d181848f0f019c3c344378b7e10da2c1c5c10b051afe1d186be929f0144745494d842e457a4a5c4171f5901f603e8f96927f014480e48e98a76487246dc53b21a6487246cc53b070e3cb490e48cf9f1222668418248912f157c3d987bf1e0a3bfc36081a31e26095c7c9489386ea1aba444c3530a7a1bec7868197233643d2441c1ef202921ee2ab917e90cb14dc8ff48578abe3c1477f81a105a61aba33ac53b0ce91f6e2a885688f6f153429885688f4f2e1c5c285268d8702a401986c28f431adc7b147918ac61aec2ba47898ad23e84357475b86fa45a2213c4270a6614223abc5070a0a0da433191c90d5d1c6e1a391888e1b14f40cc46cd8952360233ac0c1033110de024824503c10c5e21884370a4d0b8e2dd925685c30b8c18b82e08c43016c88745999eba3e1c7014583809e39ea2bfc41721710fee01e85b107610cde0368f8e86671314339432d8552073a192c00b1efd076e0398110831b16a41fd87ae805300a459981db031a) (ReplayFast.packedGroup 6 0xd9c900494384fe262a4a0c94112853e0e140827f14c53df613f828113412dd600a8b74928309ec4a04c479dfe3c14115837d188d3dce2ac816b03493cb64748f2d1565193e2a3864f0d512efe1468f3c964f2efc4f44af98b86195a57bcaf7164e2be257bc64315ed3dbe039817e9ecf003400581089ec7312c6554a8b8cca2a2a7a9ceff0efd096e12d91a6853705ac16f423b853608ec0cd4d1386f2344a5c0c37317013d3e2b290529e930df46ac4af78c822bda74bc2611d2d0d361a386a084b70d3412d46378bd218da79ec22906921b22261c59309852fae1be81ef06ea157c4418beb05e131ae6358b709e6f0d7c19e4d8586963612794c1531b8d33d61a58cf50ce9041e00f8019020d2c9e3228b268e030a343804f1f870e3bdc8da4f1d852e0bc2785c1ef06fa325a781c37d1e953bee1b48f369d833c1477f8c469d1b0d046c04e8b86ee471a351c63d0d45096e146825a96b70d2c5ad8d8098df09fc1a28c6e9d1333cc7a391969cf73d1c5c84dfd837e070410e4df786f637ae1ab839284b7199412d4d8186d236026e0c7491b7f3bfc8d447b187e217643d84da386ee0c241c84d9f8f8a224a51bc5df0b451b8e1bf8a3684770a8c14e86e304750a6e1a4829a9b370dec3d04d9181c6059c6c5c75b0662220a6c2cf3d0e96360618183869af70c24052429b8df21bfc39e872505350c6e191838e85370c6c14d823a85bf0dbc33482df10f535d630d877e9ae716e40ef4d599e0a3bfc51f8331188d344e1158c330f8a1c1c6234d0f9e623d048d44d0b9e0a3bfc0d084ad0d5d33f658a851d1f6133d638187bf1e6129b65368f3099e70d2c29b8153032d33ae1b18386988f0dd46234cd38c862fa2667c53d231a46d2653c6fb032d31fe0288e8c9897003c00b809a973b14f41a98cf30e192c2600f801101b128b628b843c8e4703746b642af8cca2c22057cc4b015e1c8c51682af173a357a639cfe511d1316608e8d208e4728b40898c4b01b90b2e1658748815f1c8c0578c5386f21e82625c60f0e45303677f91cc980b002c0ae4bc98ce63b02548c0210026035a42bc36f10ae1be253dc55f06ea0682475c37511d51c8e5118a7b180a1c8c5168a9095cf0eec0ac8f6e8e472b9c53d86bd1c520a04587872315fd29ee5738c05060a29ec5e44c05980a2b9c6068c0513ed1c8e5a987230df12a461838a9118b130fe1ef8968981b0a0462c4c09943613bc5014bd597aa27da602c0af17cb0d547fb4bdd87a610825e4c9e922f628525d2c3690ab60e1c77b9178973b27dc14089b295232e945484b8784e209cc1168f0a96fb186c0718272964713dc2378b1587663dba586cac90f652ba678983750abe3c0a572c1f304e52b861349014959f11bc27b85450766125a564ceff1592186c7894ac986da3c1477f88eb05ae038c39e822704e905d60ba816f004d2ab6102807904dd0b5e1b7855f11260b5c0d04a7b8e562d4a536c7b30e47156c8be42ad8d2e2e1a102c27504de064e2f38202815f02bc5168205032502be51681930e4602bc1828c58815f064c0578a2d040b1c8c1568204855f02fc0608ac8855b044c30780dc815f28b40c98723015e0d5462c40af815e28b40c98723040b357c05f89b2815f28b40c98723015e3162085ccd3007e005406b40af945a064c3918113040a0c2c1bd810b1a4229b41c9818901ba02bc15682af1b823894315862f0876388c7108e1b07f22f22057ca2d03261c8c6078113067a02bc06b804700920b0c31e8aac8217042c0368cd2840b08144e3472394f60c2c3914aad97d22ab2565c6351e92195255dc77b09692ace1a18388947f157c1ba8f051dfe314a39ac37f05e11c8e5ce872315b51c9e5fc870685171f2c359420593d2261433280e5157d067e1ba8b7083270a2c0cf8205138e28b4391835d03262b9a391c27f04fa2aea0c9c34f017e08a40c9873516f90b2e77f88928517081435b87810c1e0a2c391834f017e09f41148ab905951c8e102860f145a2b242298aca851708143078ae108a62b92132c17919e908160cf8a2d040a342c1458b9d0e4628b4567822903261c9c1328b22840b14f414587231dea0a2c3918a2d173a0d941a2836b040a1d22391ca2d173a0d145748c090df61d2c1b5c36907110a2e516828b162a2b6c55d8353017e2c345a9428b938e0d540cf8a2d17ba2b3c685834f04fa08a45be828b032628fc567822906d61cf20c9c34f0df21c8c0c98ab304752df61a782bd057e071c0a48b7c97bb271c1aa819f06a62b9c05f827d04522d4c37c86ff0e4a08ec0e382bd0e6b0a2c1b9873c84b70dac77f873504b61cf25becbe503252ace0a48c4a94c315940d9419f94c2194c0cf8a2d15662b9c05f834f14362c344324ae7945a26ca559cadb15662b9c1a28b9d06d231ca58ecf1b071129860cf863d145a298468780bf069e2c345a98a22961b08a413e8ab98dfe1c9411e4a6195762b3c5598345173a0d941c48a5b9e3643d2132c37301d2099251fc28f161928de2b281790365098e1bd8efa840b3bfc62f8aca833f0d54653819f146e28fc3298355145a1adc307839106ee044c06e8373045209f41a780bf1ac2081416586f90e4e098c67e8a4705921cf2165c34f10ca2c72102c37301ca291c52d86650df21cf416482cb1ae635d41028d58947f28dc3298ae710ca)) (q (ReplayFast.packedGroup 6 0x76610b82090426058464683a30076043c6528c6d0d32148c19d85190a2206fc8a68cf70ba609540f385bf05a218dc67f416180763f24087821304121a64197833517e2058417781d90b9e432426a82770d2e146428f8bf3173e01ac2d28c03212e2fec26c80690cf2415c2f18c008b4b2ff428c851f0cc20b4483184db03ce2fec12a8dcf1801135686485cf09aa2fcc5cf85a518060b4483681e717f609542079149180116968728bfb00d2259477990570496128c82d8c0089ab173c34c827780ca426c82581e920ae32a4657824b19990586104821300762fc413b879b1eba13542e385cf02c244ba26ac209042600ec5f8810f0d2e1e4c0ec81eb058e022c2d285e909aa19e22d2cfc9021e415c0f582c703d2092c339869909460f3c89b408b8076043c82b8fc90426022c6578ca9229a32843348ef2811700ec087808b185907661048c0a82c30cd419782090426425c17883a300861a6434b85110a3e06fc29285a318c2170c0ec8c750b4a2f2c19b813f098e058284bc3a30d32148c19d85190a2206fc2df86368f271e4c1ee9096a26f333466c5097841244da3c9c20904261e4c84b911b00d2450e3418ce0a26f306c0348c0aa12f32840348c5c8f2708241099137212e450c3c9514d87461a6434b81bf0bca16fc2d151458ae219da8a1d097228644c46575143a12e0b443468cf0a26f082401d810f226e079c60551378412084c01d8bf10d32092c89b8c7904aa34242f28626a26f084c84b91318d061a046514bf1821e2fc462d5097881e425a6f4cc7d0d0632625f8cc7d1bd22fc43418c990d1a322487284c9190a437c339403b8426085c34a87532262323463e8689192a170c3418c990d1a32248268c811ec216a423c83b1092200ec5e65131842e0824109879904ee308a884c5870cdd33362f186268a4b1a6434b81bf074217142d142778d32148c19d85190a2206fc13b83a30a4a171431b91088a4b333462e8525193933361d186990a461a5c19d85190a2206fc2df86370b46179466691258d063322666d0c50d06342213bc277224a3334897c5cd0b9e3192666d10d0c563332892c6990d2e06fc1d085c50b46178c884511b8d0631e2884d10922271a343408caea21344246518caf209a443e33d8caca2131a24884910b8d0633c2884d04d0d06343213bc2771942336486286890d1a32d466e904d19a109de8848ca90d12341413b8cc1209a1a3467651098b9a43142f985a721fe1c8463050ff8e42317463a868d209a31a287dc5a90b4e331285bc359216d43e603780430412027a6b7c5451ade127a145c55f06e63ebc30f8709051542d61b4852f216943ce276852b0fb51d363a5874d0df63c343a38397872e43d2675c30119d543ae2b1837b035d411e01885cd208e4432870c06d2161437e163906c9d933b2476283f51da93b261f483e11d91434e42e885f05fa216a868c2c7021e41b2866c06b0139432e01780849fe7016c0424ef38bb23fca0e8c03d03a12f465e88ef286d70da42ab91f106d5147628e850f092d42f628a856e980b005c60250b78d721aa2787c53f09ea3c3a85ac3470fb61e243c787951e1a1b04645867f070d1a463488c8aa15f177c1ea50a38a9a13a42b4460da32e191c30650a18696065a84cc075245506961ba81a48973198c25c508586e61e22526c53b14991f8e03187e2967f00bc59f4abd868a2af27b9c36d1ee5317e1b98c5e865b00e4196495d80f625720c7c073031d1f062ab87c08e8b0dbc3a24a8982ce2a222ebc0690bad236e1a788da876f0edc148802695a30dbc5684ccb868a332a44bc365112d3e8e2a88fa30ad10f6e26383daa0270e8c0e090129a7734ec1fb8d46a1030d4434f5077869e0662839c36106792af61a78abca0e3005400580de9997332c0cc50699e8e3eaa5ffc0e517fd0f6e03d83daa0cf005400580d6a0ab17b42d14fed8aa61be4782811f03452de621d8b789a333de426b4c5998b23fb40938d18a0a714b42958aa09a37047c0938d1a8fbb1f7424f504f8aa2473206dc01d001e036a55ec35315793f9e202912a88e713c4496429188e60a42149c2931fcd23661a788d8a0170954805502b868a06621b5c34706d540a62df8618a03b059c26e50138bda1812807c5bb20aa1862805c5d321313ff618586bc9e0f3c1c55944e5943a13945104fad89d213b452c4d9990aa0a0442f47898aa21e224a0cfad128121ce1588d98843706fc10d47dd9f120b023ecc8730fba09ec3ec4873850209fc43940d381a6009a6cccf891ff90a461488d98a007163c2ce8618a00316fc8ae4fff8302051a7fec2b3093d3fb608f8c589fcf19348004fe582b2026a7efc94f09320ae424b4fdd86b60afa708ce1f1c22394c6c78b171c753f6e04c812e8437070410d4fbd8b7a0ef25bcc5bd16f10ca6194831f058534567de8119023a34527e3c0710086027a7decd530246346262ccc591b111c162a9870503413eee1b38f089f6f13a42768a189f6b263c18089909f6713240d74fad824a049c68a4b8986620c8c16149419712348213ec94104f93e0e038812e94cb095c1298e1284fb29c413e8a6492833e0c4a04fa18b26161c32a4f9b89da260258ec347163a322a512c93b144e09fc5124f978e360d1c797427d84fa251a7c9c4ed13e53e3e27489b09f1b09ec4c54f858aa6) (ReplayFast.packedGroup 6 0x1a5457c865503a611e404386d91eba0eb421686188cf302241058207194a1a5c34a85250bd622e467f41d78112075c29285eb0cf21a24346868319e233a468646798112075c29285eb040e2fcc65741d787e6173402e8089040e2bac33c8c7d193a32b437081d703a64434018879b0f3e3d748228949010a10b4089812102362dec8068bac8cf32b1433c476589922252370c6970d2a2be233ccaeb198a0fcc2e6805d0dc219e484546e18eca1b84043914f005a2dfc5e98437857210da33cc4a301120fcc3c38bf7224a1a5c2f582ed0cf11e1e25186970f0e43046644aeb8112081c562868919392b161f9805d208d225634b90c08eab1a5c44a43e38a320e840df85c50a221a64291833b0c6e31e4459867b18e902260448c0a866722cc63a85a707e60174292805116722cd40938c710f321e7c2f18fc9208a31e43c3808517da00b45e582b1091e4042045c437026102261f18799021e00ec0458089167a1d544598b590cf61a1c5ae8b4d06660b1c175903516610cce34b83331e8a2d247f48b5487c700ec04580890eaa173c34c85230676146428881bf07c62d141d085c511662d642d3867b0be62d7431b8fd691ab10045a643e3807602243aa85cf07c62d643438b4d0d2e19ec5ae910d07ca2d2444ac5e9098a19ba1f1c8b30115022604588b30eaa0224087879907c60fcc57d875507c60fcc044810f0f32173c04588b3112a2b1464a489581161d54044871f208a043c3cc83e307e622cc02d88d50eaa22543aa808b15d6169c59a4895966a169c21b8b9287c7022408787990eaa173c04586970d2a0f8c63088951ff317141d086990a460cec28c8511037e144c2d38cdd19de18dc3408d0c98c322cc2e78c6107fe4432630ccc50d0e32e257ac5a907fe41e21f1c089021e1e6438f90450eaa173c04588b307c6144c02d85a7192a337420288d5080e420c5c94513880a17ca1f1c08b1166022408787990eaa43ec202851281131d54202808b0d2e1a5444a8c290eaa0224607805b15f61e7c82290570b9e07ac163867b07c62bd257dd0fb0a252bd634b8cc91e8a3302459c6970d2a2252044cc0f00b61d542e7808b20ae22cc093808905660ac46828bdf0b4e00b43f6c5f3217e3fca044c05b20ae17141d085cf03d60b1c34c85230676146428881bf0fda342431b8cd901122bb636b8fc920c23bca3f6c05b20ae1a5c34a867b0fd92bae2e286990d2a0acc0e98b9308761862459c7550116173c02d81eb0a4a178c459915911c7173c34b86950dae41147e4879f1de617cc33385a7112a3432459c5250bc6179434b869519c219ec66e889585662be23f6caf91a091d5604582151845111e119852500b632342f28cf7024e1b7a045c08b0076088a045c5f701150cae4ef830113d909de5758afb05fe2bb2045c1bf0b7228dc2238895011600ec34c86970a4a168c13b8cb500620fe46328c8502ce1a5c3aa86610cde19c40bc82c715ea1fb4449855f06551d56632805b19c23fe438f90450ea909de13b83e70bf2204213bc69718c217644598cc90cde19c425184c9058e09dc836905d211522ce63085d91ff21c7c3b1805d0cc60fb41e7444791c62254045803b037e2d442dc85f70a4a2d141d48a3716922cec34c86970b4622cc5ae844704ee132433744478bb201a434b866f088e19c2459cb3b065e0cd433082d105e2418c2fc88b2a0c70f845a44a378d321a5c1d18a36a0b71a64291833b0a3214446648cb5074618da825c68d0d1233ba819c02b005a2d92674c5c50d2e1a542d24cc38d122d62658c68316b9300e2468407225130063468673099233425f9c6950cf644c4656848d1f41225644a8c9d0a4a238c2fb8ca4912b00ec111803b16822fcc65083e7037e16e42fb8c7d18ba1a6419c8697065e168c6008271195209542fc8894980318b46584bf38d321a5c0df83a311c632942dc8a3691c700ec2f88222917319fc3428cfb19d21696246865487c70ffc896408b8076088c2fb81bf066a0cbc177803b044616e404586990d2e14942d182230a32147c1d184e1066a0cbc17785f907c6169445c8b5d19c20f9c66448b989220b4416d8bf28b4b2cec63283e718c1124633188b887c7146428f83a309c20cd419782ef1166238c3348caf18f20b3c601427784ee2d3466883e7197109de13b8b4507e232d213bc3e307fa2d22045c697198500ee104821300760f7c04582770b4a45c42488335065e0bbc28c851f09b219ca248d0e5092241341f58c01194112468978335065e0bbc82583e517ee318464e86970d2a1a243388673198a161c2518655206612445e9504ba25e0cd419782ef0d2e1a546508c6517f619cc251903317ae1a243388cdd0b0e124432a4c1f983e32bc3448d0c983f1a0c8874c018d1233725fec401183d2fc63418c9c8b4b022c1098c130d0630b213bc03b07be09dc2d28b9f898e459a569d11309a91696109803b07be09dc85d808b09aa09dc01d83df042642ec889808a84ef084c01d808b0b4a09dc60d45a587be1e4c894848f0b491e4e1f583f7196916961ef8043064e0cd42e283c1209a0afc30981e089ab442c651427787de307a0ecc5c30ca905862248ad28117085c611403b842e058401d81d919a900ee0b082170076043c1048c6d191a3f24034896520da3bcc82b824b058e022c251905b19ed))) (q (q (ReplayFast.packedGroup 6 0x58402e8787116622e4042802b14ea225245cc03b024e048c53a8b7691671b5c8688aec912b2ddc3908b8e8f0f00ec199cc7114ea1d645b942898be2004c292803b0bc61e1c1448c5b18f229d409387ed165a31a4199868318b90a2600985250bc621a46078161024e0a247f948698be200ec53a87ec8513004c29285e30076253c11981610dae1b6c0878fc90e6241b477982890602199c4718cae8fdb004c2e2803b005640cc02685b88f0f004c29285e3007631fc5ae868316820acc45c45c38a3214448a245b997162e5c3418b7a875b013424d42d38a5e421207bc5cf024e1fb2009c8b30b861d741d1878705a6058401d8697037e29d42df83ad0c0e075c2f28013085e2e2c5c78b7716e616a407b4013837e170c2df875d002616e465e486184aa04823c3c78700261d743178ce48f0f170c01d88690f0e2d1453a8861165617245944861874600ec34c8697037e29d42df85a30b8e17945948b8e8f0f21841d182d30d2e06fc3c388950d0e1a0468683ad0bd2181a44ac3a30d32148c19d85190a2206fc67785bf0cf618dc6784861808600ec430486987460b4c01d869906721a5c19781bf197a29d42df8b8b03ae168c646842f18da179467b827104aa26fa430c071081e02823a9c67b0d0e2d743aa8b4c8e67095431045c38026306a090c12100b6441a2dccaf920b50eb634c869520510afe3158c3083bf179c31341d9972619ec5cb419180c611148884013982e06443c380130292064468383c702c200ec0ec85f108362a5c23e848119dd076600981490322341c169816100760afa0c8c01305a6058401d819103b2077c15fc2bf15f6120454b886900761a6434b81bf14ea16fc5528b8a857f00ec2178aa109020afc3148cfa83bf17345948013032207642e68161178a2bea0ecc6970d2a07620c8c01302920b4c0b0803b0a22147c24f81df032213dc27a8a931536114454a419182c200ec0c883ad0cc62a6427d8aab08a22a9a1d6c663154506462e1816100761a6434a8a750c3208cc1d68cff172e32643148125032234221d6c6971bae22543378c8d18da178c3908cf683bf11e42e68e7c80270b4c0b0803b0a22147c009913903be11e424b8a9d006e10bc5498861075a13dc3a98aa3021e198c2dc8733153d16e634c8697037e16e45524a9f99fe225433990df18d92a7601d80132272147c28881df092e00ec54e85bf00992a7601d9139153e29d454e4afb807629d45c94a9f953e058401d841913252a962fa85a283bf00ec00988b3085e077c53a862f17352a7e01d8a7502c22cac0188b770c52049c2be8b8e83bf10bc01d9139228e077c54ecb7b17261a245c548b380760b4c4ca42bf9a0a110c54f401385a600ec57d82bf00262a8401d8695154a22cc7e942bf95f60b4c0b0803b0a22147c24f8d07153a0afc5ed4afb807610bc53a8b64953b2a4c27b8aa31bae198c5f142bf8b9a077c5948b6483bf00ec53a40138b7e1a5c34a8655078e058401d86990d2e0c9c34a8335037e2f8415f8a9d03be004c02180490b462cbc20f8b650eb2176c5ef4a9d953a2a5c3238a7e8f0f170c3c34a6f85e23f12026c04d223d1e1e01d86970d2a44e4683865482c30f7c0b08a6f1f121e1c1f683e116891e1e0b083df14de3e243c38b4907f232d2537c03b05a621ce309894e85a700ec291851114ea10f20b0c7870076010c0b08d7318fe0b4c3c98cd485a700ec0b08c7f008635cc3c3879315f505865e5806b0f0e01b4037801b07be00ec34c83390d2e0cbc19a81bf04de2ea43c982d3176631945fd8c8519aa094c2dc8e830b460be467085db05b6058466c42d397961e1c5d4879314de01b4037806b00360f7c01d86990d2e1464288851f037e2bec4a685b90b46184c5d6887305a52eb62c38e831f7d0b4e2c38793065e0ce4137851903660f7c19a851f05de0f8465e8bf719023a0c2ed84e105a52ea61ef803b15ab253c3098f8885a70b4c5d48bad17a62f02169cbed18ba31e463884b305a6095c56a4bed947a32a46848bd389662a225e5c04307be00ec0504b3199aa2bee1f08cbc94df29bc1fa83e119a129be65a83e919711e1e1ef878714de00ec021807101411e1e3c3875d080a32f4223c75d037e17140eb8c6d0076111c4a74af98d0619ec64e88b319892bae1d186990a460cec28c8511037e33042e291290c6e1234562cd090cf63412537c1bf0f0e2d142e285190746144434c8523067618dc5ae875d16a20f7c8948401169a28de24688b98cf62d623c3c3f70f0d1c565aa8b3b06720cbc138871516791e1e611875d837e16e451b471584aa29ba044c6970bd21c5201dc03b0112081c10581bf03ae170c6118c290d12304a370d04b195a1a1c65146798bd632848a18cd4807700ec60d41d78d321a5c1d190548077075c01d86e1168a19e4044820b16a217341038b410d2e1a543ae868916b22be432a82b908f239f4597475d8112082c01d81d716a2081c5a085c319851b86044820b0076075c5a88207168214942f58cb08cf30224105803b03ae2d441e38fd683af0fb4044820b03ae1a6434b86790b8e17542e88cff19ee19c40f786268cf30224105820703ae329402e86790b86171467d8cbd0cfe00c43ae46798112082c10381d7194a017433c8cbd00621b8467d867f0ebb33fc44a84a30eb91b8601886990d2e) (ReplayFast.packedGroup 6 0x2cf4417834510e2186c40c845d0cea204437c84f910512d2608086e290533bfc3bf8828967b2cf438a474f86aa1d3a5a2d1810c4d2cf63078a94965f16a401e8f5091bb038c574488d82022372429c45511e1170e4298f130b861f1444686fb20ed12463328490965b3e9c1c34afba3161e3a57cc545093d214e2e18852872330dc1c84aed80263a42575c2170bf52b8e29b86451e492b7e0cb86fb15ab1d2c3f64aab845203cc5d74aa588f63712550c6b70f012a7e78d887c953b0c2c0524a9b86d22a6a3a7c3050e9d0f9e1f38d2a95370d046e08d8085370a3417f829a952f198c79f8892952b170c41b491b86e63e8a434c86909f6239a48ac5c3122523be1b388da90e323bc48a85f90aee1ad42e188709213170c48488531236198c7328449157d23be47785770d6a239a549c56109ad28de2a188e6922b15dc35a8b8511de239e2e188e6920711f46ef44d98ac21362480c37b227d23be48083e9074223bc1d18e3892030e8c1d089031d9218bc480490d84722e72481c3a31c8d24061f583e11d8d23ee71d8e4707ce34a2478c5c3121123761c081b09087158c46e8843088a110c57448e38746238c47d88f107c2306247dc3a307c2306a478c86911c60e941d388ef0ad615b429348ef874623ba471c3a30742305c7228e39182a0fa44718e3a91df0fd41f08e468b87170c459c8b30c5e21a2459c3a3074222cc71c83eb1c7922ce1f083f71c9121a61d183a11c8a0f84728486187ea0fa469c46378c6e29aa3f9d06911d11d7677f8c5e8bdf0e040d745c3902217bc3f988610eba1fcc45985c28fe71d743f983a1116621a44868c171c8a3054471c56d0ad63c9a434c7f30eba21a427d87530f8a240c48a85950746167c1d0866f0cc61dfc2218ec291671a6c2c6859f08f219541d086411c8121a627c882e8ebb1d74228881e8ebb30cc434467986aa0e4a2f7c8110fe619e42f788b30b8614f43ae88b998661e3a3aec4e30ad21d742a784f711f522ce3f984fb0f0e23ba2e1c90d11e215142e145ef8cf220442f788698f1e21843f984e30a7a20bc2b4854f103d1d763ae856890c31e1c40c47f387460e8420d85f90fe51fb61b483868f0f15042e1475d8a9e1534480475386a63c346494715903e114440c4679885e30f231bcf47234517be37d8f0d14d6120487a45d78c7a05245f745c3874a0e8421e85b9817230f2292c03f1741144e02b811d080a021226ac059005e021a23fcd1b1c3d0676217819c87630ec472983eb1c8d11f623e8ddd095a393a23ec4ab0952379223dc47d1b8611ec6e3447d88fe11f47204447893246c424d43e39f1203544a743b188020fa4724433b8a7e15c2168c5ab16690a262ec83ed024e2b8a0ebc03d076105862a190b68077014400986bf2279004e009803b129e01440eb8161082a3e2405080a300d6035409641618676058433980130a4a0cec2f182d10be200ec63f863122da170a0b0c0130a4a0cec2f585e30bd20a2416881d702c2146428f84d90cda0f8c63e8c5d19421c8465443e38d1a1a246008c8921fe33b21d6c3531e5e468a19dc2d10512444c16884d505130a240eb80130b8a00ec288851f072a0eb2199c40b0c010a26009828922650b460eb80130bae105c6114289807621ca0ebc0130b8a00ec14482d1009a0ccc0eb8447002614942e38161007633545eb8a750bb617840168b83190a33644308c6483af0ccc01d80130b8a0b440268c7f05660a2429285c7129e08cc1d081610d321a5c0eb8cdd17ae29d42d3802d170622e464280f70a2631943ce879f1fde1cc48228cd9050a48bc56e824b17662fec17391e883af06fc00985c503ae0b441f180130a4a179401d8c7f066606fc2e288b90a320e8428886990a460cec31b82d105660a242e3894f04660ea40b0805b10d20214822879f1ff217cc20385a715d61b7c64a43338076004c63f82d105660a245a48b590eba1d4c5a842d18512004c29285c5074200ec34c8523067614641978511066a06fc1998b491682075c31b85e516760bc45ae82d10e290cce14480130a4a0ccc2f085ed0cf10cce45c82890076004c4a782330a4a0ccc2238cd5190a31942ed805b0dbe3362199c289002614942e38161007629d41998b83190a3284632802b02421a0c12a8ce10bc63362199c5f11172004c29285c70076253c11985c50742058434c85230676146428881bf0c6e17942dc87ed066631f4654886118b90cce88d805b0d06326436f8d0885130f1c00985250512178419984210baf00ec56a801286670ccc0098525051217ac34c83a10d2e17147f785e10bde1e1c2eb88959a121a0c65445d78f0e22e400981610076175c2be9139091a2de48194787807633dc53a8759171517be01d801318fe0acc14485250bc2308c19980130a4a0a242f5869907421a5c2e28fef158a175e02e87591672169c57d4333878e004c14485250bd6178401d894f16a22d743098f89226628dc2104289802614940b0803b051217bc1998c8d14ea176c5bb875919210cce0b080130a4a0a242f788b900760ccc2ed85e318da33fc53a87ed0bad0cce01d83331172004c292803b02c21c8467b8a750bba2254684802b0bad17be19c832f167a2cec5a885db04e22d5422182550bea2b7a144c161051217bc59e8b3b0e422d522f7c5f1078e004c29285ef0076)) (q (ReplayFast.packedGroup 6 0x24244498a2883e7001415380e10be2004c0f98221132500862978551004107ce00282a701c217c40098697064e1a5419a806b043a42c415d8a7f050606de2dd865681c3170413b85c103e60014153818d1ef603840db80131836301c6138be70b56019c59c41b783e60ce2070c3390eca3dec6f4860d036e22542e5879b152a3e1c31f912b16f63ee45b280410b0a03845bf463f807e430a306c1b7184e172c3068c1a8b97004c8a585ca8c1b1e647e490ad1745172e61d868318a917062e082a686731a640ef41f3854e3dec0f98fd703e609de15385f1000a004c112899283e730c400282a71ef6004c193832f066a01bc2e0838f0cee172c85482bb00de004c19c8697064e028c04e81f303de00fc3388277049230ec6578c7d16f608e448a45cb8ace092c0098113181e306c60387690fc62dac0948ba28b833dec1f58c1a8b4b14d43064599808a0efa0dbc5cb0b9234220c6c18d054e00140db86970a32147c74c8ad28b0b04fc0208598836f3dec0c6c2a70b0a06dc15380050026161434a8c31064e0cd456986e1031a1bac15d9016831b004c0c6868d169a32246228c690b5629ba0c6cca318fa2d0462e8c9d00b606343158ca88b0b0a9c5fe832f000a004c15385f1043a0cd42c290e105de2a145f38c0b059e304a2c2c00500260c9c19a82bb14fe0a0c34b85110d2a147c32b86590b821262153ca3d18450a0e0098283187631441538bc685073f5415282a9179d09e6177911483cf004c61c41d78d2e1a542e085a4836f101446a4005800a303a090c7931661001651e8c31036e075c0908045210642ac216862b0c7e00140ecc20d21c5001629185190a22147c0028b8b0e5a10043d38755209a0762002c339065e09c400985230a32144428f8879000a312420083eb188a161413c4005806a08e40f38c6d024a095436f8285000a2b0c39741e785f61a5460591350e1e1cc4385810f0b9208e412a8ab503ce0a0c1b183ac90f333dc20083eb19da33643aa904d15891cb65c583eb170518fe51e81b7210630c4315863e8c8f14f4665463f952a309c611912b16d516163aa904d18aa19ec6284121836e28f461881210b0918762e6914a8b0b16140eb86990d2a16f484186190c5618745a88b8b19aa1d6467b461d8036187400986971fae21e45338ac10c0a087c2e381f322962abc3cd861f1f0e44d45c7461d802618722c2c013210618ac2c2861d966e31045b787591899161611c8b8b16561e8c5c14121836e28f461881d700261a6434b86950b7a420c30c862b2026087c2c28339065e09c40908013167630d46388fe716e5048600985cf0c3a18fc59b8c4d16de101412a802b024118fe2d5823915222caa30eca6714c6101412a8b548b0b004c6248b51171633dc636812704721cb20ebc01306720c9c44c41b7947a308c6188c170c56309c54a85c907ee16a434c8695165e452c216879b0f323e1c3a882330c3216ec614803d1f0e073c7ae81d7036e0e6434a86470c7e2c6c30e8584952b004c6034a91880a29be01780f694cb09542e9805b220a432a51ec62f186128de2ee866e8c8f00f47ae8f8703ae191c0e749158cca2ada489c1170ed1242619783350cc229ba478c367068a14c40cc86fb1fda3072473c22b06fa238e014833c916700a4790487186620c8c15d476984721da2069c01b019e034a434c99110a70c0c4c64843801e40ea41bcc5f1e023eba417c2fb1e9120a62598e46903f0a0455948198a621f6c3c68eff239d20461a28cea8fdb0a3c51f43a38a620e8a3eac2fb07411c5608083811ee11b3e2248fa28b870e048b9459f8d820df443e82fb1ab1166e7c2902304ae3e8a2c6c5651119006e00d88b310210e8e3ed87950d820e861a287ec80370e8400d88710832170c4148630803720bc00d858d0d7a183c38a43a187460e8420f862f0b1b163440f44e181c61382248c377092116566d58e971d6515261bc8f4a89c3299466b401b952a184400d4491860a44621d2c6412101009605f8d6c80371244012801b105e0e941d08595087a3ec429485490aa2245427684e10ad1165654880250c1e124447885950b862064421459587460e84094841f0c5e16362e183a31ca2110c73344918922006c41780250c1e214a270c78f1e1a468c41b4491804a183c47343a78aa24812012c01b0e2a20ba010c6cf0d41006e35d85950746009400d859f074e1244285858d06ae37dc1c983770ce205f427080208b1b12442a1858d0a82166c30c44918aea15843ea849106ee47aa248c5950b3e19bc2488e6c9087170c1d18d8d0892392a40cc4450886364a405c41901411f562e185950b3e15d42b085630cde2422010c5950b3e19bc1ab919d07260ddc248801b0b2a3ddc01081110b860e8c7778edd1bea36f451e8ea68f0f3d047d545c38faa2cf441786130c1e0e841d28541087a2a4440c80b90c56186c4058787122614dc2e1480b90d221c23eac80b167a20bc3ea86bb0b3616542c68627233a1862405cb3d105e1f5435d859b0b2a0d645a247d58faa202a40ccb3d105e166c2ca91770c4d1f563ea8b3d105e210c5ac88e3146e20625accb3d105e210c43885950b3e13e43378b3d07460e847228e511cda17543148e291cc6107c3f18d9702522ca46b64843967a20bc414c6b5152920662ba83a311c6210c72847d58faa) (ReplayFast.packedGroup 6 0x461c1a283870e923bfc47b855b2399165631e85948b3b1bec2ce4a85838607146128c270679299e1ad89168a3f147c5f74909860e242248bc1c5037e23f615e88b78bae0aea3c9c563035d08de3a4874b0e7a1bec11b90768e6b22dc2d085970cde07043c982fb0e6a0bd23c9c36911fa1e4c48b48fd86d20d140df853d117a21dc396863d0c86052445582c1060e21aa45ec3690f2522de1b488b707421d2477f88fc916f0c0445e88b714c7198c53148fda35222dc8bd88fc94b719944004a3d8a824012514c7491e0a3bfc43a4953868e0c0c54f8f4c91773d5c851488f89f215da445c52f191521de52d838690eb23ac5be8f128c9f13b432747fd9e1a47ba3cbc52f0ad11676535859582923c3a291c1c103860e043e8451f950a208a15bc2b71001025e28f809706161fc204bc1bf012e0c7c28f81c5057a18f4291837b06c247643f4855f0cca1abc3e28f0d10661fdc1a887968a47147c04b8377063e07140df885d06160af415d91d9029218f45f788bc8a3f025c1bd87e9012e147c1bc87fa8a3f025c1bb851f0a4620dc45a452386c21ff41468f3d0fed147e04b83610abe1c1c0d183790b3a165c0e0862709c1144630f80f323c10e3630d859504ae09546d44327891210e204bc0970d2a20cc04b838d0b1e168434a865710ea0c9c1c988771176190c1c7888b0a5e0d443ef80050a46144428f90031f6207040e190030c561a8421d82710f66125c4478eff09ee32cc45548bb800a0f7c34a81c1037e314463a8c9504722e4c801862f085a10ec67d8cc50b9e2cba445c58f0b421a5432b8597156a21b41848671117619946864877812e0c9c35d839290eb0e342c785a1012e1a5432b8a951a221aec1c680970d2a2154445800510ea221c29785510bf23d346fe87b306123bfc8bc8876871b3bf41c6490d8cca22f21c6c09722da21742d085970ce2199461640978022070c00c81c5003e0e341ac833d012e229e30780de8fbf28f43218a288fa30404137438d80523ce44a983550b1e16840df87d1071a216c43788550cae190c486438d94ce0d540088023071a08647fd8ab70fbe22bc43a8099114e30f40df80b9025a18c48a49051047238841f58e1c921b38944868e06956f163c2d08657037e372a3e8cac3156e1f42561cc3d10652ade05c813092a700a479c89530022007c08980d71281254e4a981130022006404d495392a6004400f811301ae2adc6fe838d024a35b255bc2191605254e4a9838d1c51254e008801f0226035c53389531abd04260848b9491c7070c0e2835711c52ad6456864312392a160a987fc91f70d5c00881c3037e007c32d47358382006401181c502fe1cd40c14089811223ea53fc1c1038a4192531c557239a1f6661987c4856f1ff417e8806820f044c0088019003e298c53f8a85020e0adc06b8d61013a17e43448d64856f29fc542821a820f298c15b837706fe0df408981070382004400f80d71aba354c3ec8d5e955f1a3472a42b794c6044c008801f155e035c5b481c30b42163c5b58a85038a0704177833d219e35840df8d5b056e355c15187fd0fee194c5f48832856f0adc8104aaf94c6044c008801f01ae35a23ecc7d904a62242542c1130022007c5318a7f0612035c5424a9590ea190c4454a918ffa190c4194a858fee2a444034a7f90aa298c0e181c514fe2dac5b48a9510be0ddc19e835906aa2a1254aca6314fe2a461408d5e950b216c437858f0b42195c3218d6894ff044c008801f01ad299e5818dfc94c702fc3fb4a3d915e19144874a298c8222a24a9c0bf10a924562ef90c6921307bc7ca439184ea0e4413748d586f647aa0b5c16b05fe199c1b68f169137226c0d048998a76030466548959c6a38bc3408e3090f30d94430c27b1e591f061b383450f8a1f2c3e686fb0e121b040cc88eb022e0e22243c381020206aa1d5c3ab0a66121a3d3c6450f811e4e8d48ef707411aae21f84430dde1f143554765868e46cc1c44755868a02fc62790768e5b0d1456f46498df63c3479142439f3a3d6c20d41fd85ce07f2120c24104860cf2023c0ad008e006a30cc5e30bfa0592030c06120ad0b8e17185fd0c92186208ac05702291b8603b83d68d8743247f5915a823b365408e8d2e8c9f14ac2b446078f8a1f2c37d87090c0d18363d987bd1e0a1b4c303c1a30c0b29ac361870c8bff15042ba45cb8bfe02c4215401b80363c421dbc01b076d170600d8bb48b77006c3274175803605d22d1c01b17750e4600d925685c7006c17143398036181a19ac01b16850cbe00d9216854f006c90942838036181213cc01b2421033600d80cc82cb006c0b242778036168a013c01b004d07ae2e7805b005e09dc0f580870b563a1c36c427780b600bc81b422186aa0e420f9cf7f0b2210aa0ebc1d71b6a111476841d7888611246d7418d9c8e1a34724412180e243b2070c11d12a502262018860800b30c400282a7031a03840f98121173e0484197833505de022411081d704ee0fdc664427787ee075c5f8422182420cbc19a82ef0112307a090c013066a0c9c7eb85f10242413434b832f043a0e3c86c867705de307c33886730b0e409c7e641f381c20a9c2f88005002608740f9800501c2146419783351816304c0d8822114521f2c1ba855f0e1206840b382788443001407081f30a320cbc6058c130362))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71e6e48e350546071c1608926813f37240f48e150b02389c2e987191a5e0844022809e8e33049c201892c8ba73724713803907be105c2048d2f1c9e049c2e945818072044c2c083df082e10246978e4f0ba715f441945818b02396471385d31a5e08442bf8129129637ec7278d6b0c2639941f4823908862b022e9c07f07b51606209909107b7420c09841e9800e389a0cec6891cd1001e0038e4f03d234bc0ce8e430afe39841ed8d950b02399412a85d3022604a43b48d6a8ba7067472181e91a5e001c72785b1808a208a1edc1e91a5e001c727819d1c8615fc730840b04a60bde48982f6833b0f6c6ca81e91a5e001c72785b11cca45241ef8411033a39846b585cf1ce916c61ed8d9503d234bc0038e4f0ba616c40ce8d6b007e04a473a8e6108221e122d8c0071c9e07a4697807107be0fdc7c08e6087b707a469780071c9e01c458b90a71cc107a60f48e4307f20f6c73087fb10650f6e0f48e430b6200bc1ff80f683d300bc02d80071c9e07a473085ab0b9e0f6c82b90c91cca36548a483df01ed0f6e38c810f1f0e228489a83df05ef420c6b541e9805e016c0038e4f08120bdc1ed8d9504a6045436c86d71f0e043c0f4857b210642946b543db800e393c8a487fb1cc90bde0038e4f081216dc2ef805b108a36548a48e65024e100c82b8e590e3e0bdc1ed90451b922b746f24845823600bc385c4cf1065001e422800707da34ba003c845000e0f847214007908a0f7c42785d9008a252c2db83c3085a11e4452811307d2396482687a51cd2372401c832d0e161c3c08786e712d636540948d6b0472032c0038710914b213c2db884507be01141e1847907d239647e1904d0f4a37947348dc9007204d43884845908a213e73085ab114a213c5378d2e909f213c452c3eb1cc122862d587990be5221e0878e0121923652427c5d91b4a36544228e610b562cd42d687991c0235aa422c721106739943168e6c8f0b42e47e18e4f0f0a08648178e5909ba11f454c47859bca078c71a82f50f0a39dc167871912c63d742298968904701c4205809c8ff7049c53247a98b92049c20287a90be5018610482451c4e385482080611b291fc63448e348fd31a3472c46ad8d1a38d232dc5170a2a3ec463d8b148c77003c00581828c2f0d147d444b98aae12e2120c0130481172e0a98ae28b3b004c89e454980263da2269c0131665127602d905683230fac0c841d18b6207420d2c55f03490d7e21a85ca84770d3c11d42bf99be2ee215bc1e315110a5e14b863a84a347043c641cd86ce207a0dac45915510656596856882c71aec6fb40198fee00640da8611038606fc1ab8249017207340b18c3d1141058e1ab81c3037e092405c8c3d038606fc1ab8249017223ec06a88f30a76058c0ca81490b3a0c2c43741cd84a2228447d88af0696070c0df8357049202e406a88f30a7606640b1c6f91dfe070c0df83570492035447982b7123a1aec0b181cd06c20ddc48686ac856f11444824251838606fc10dc3570b7209220fbc6bb1cd506d600c87f7100e06d418f81c3037e092405c8611158506d63fd81c5038600a40fb81b5106507de34a8f36836b0d943088345038206fc8d183ad0f661ef417d86d314ce29ac0da829d05461cf412682511ce618ac738416380523ce40e08c0b186209543158a8480331fdc00c81f702c61f840e181bf0c26230410d8b090491086e08488d10a720cfc73d86a083ef1fdc0e08549057e208a0b1c523107a184446881c118661f14383887480331fdc00c8011038606fc00f8163063e196a0b1c019049607040e182710c2606fc58486290c56398c7058d6d024a1da200cc1c1068a00644408523038607140df81630d2a0d7c30b8249108a02e429d802920e6332a0b1c3450a46213c6198ad480331fc417d81c30a460e0c2c781c10022006401181c51bfa086c04c80050fd20adc0ad875b11ce29fc80a835f02c607dc80c817f0992127423784d3062e252a3f4c1c506b6239c3f44881945221f242ec1c1038609c4137861b11b9200647582571e2507360e08e1704aa38a201ac03516ce0732270c4e110011f3e29d8cca86c7238c04b4119868a0d9c2a9838902323c22084c1090f9e184442e810708b20d8a42ec1130022007c06b88cd110e0a046334363918a220445a8363107714c43aa482386f2238a400cd871b2609546c447df868a2f4233ac34b0ce91f56180885c8f4f0df417c47358a6e054c3d341098d6a1cd42a181130032007c2ba856302111f3e39a81c3037e0d6412480968e6b044c008801f01ae185c06c465d868a14ec0cb460d8a8640120dac1b5114916760e281bf06b60aea28fd1c50e9106d60b1847902ba22b44578a910a621f3c1a281b517de222c3d987bd0f7e3c143a386c1214633ac45588a30a3e20ec1b3855303463bc402f81350c19147e0e081c506fe05e43ea82ee82c705740b188ad115e22a427690b482c7008c00881630fbe163c2d0865d1e520c0c1a2890f06d221da0aec7350b3a147c813815c8fd30c04400415d8b1e004401185a1037e05745ec426586fe099228fc8330e6a163c00880230b42195c0ad8f0f0fbe147a2cec73505f60d1447b88330fd20d9c43e8f9710ee1d2c411863d0b3923de39a88f7241a296a47bc73510660da417d8345070e21dc3a5863d0df63c3453581491e1e) (ReplayFast.packedGroup 6 0x2aa017c003022e015c00d8d2f082a0142015c01b1a5e15fc20580571cc1006e0268e610076379400d8e4f00f63e2a00dc003009a39840178e09224238d4615804f007637942698e1500b606e409f87a51cb206fc0a48c2d07360fc402e8d9500e6011c00d8d6b014e02d4015914f0d8a1ec48b286d90dae128c25286e5021e41b416382cd0592061c09e81a9091644cc216812301960d3c114831c80bb00bc704804d1cc230ac001804f007637942698e150f4a39641f88e270f16046c8aa871e8077000c0268e610f4a39640178e09224238d40b3803b1c9e137423e860b1c2a082c4cd403b8006013473087a5005e38248908e591c6a1024375868b1cd100be0268e61005e393c88e803a805f000c0268e610f4a39641f8805d005e027c6f280870dae3f243af85d11065027e0f48e150382000c0268e610f4a39641f8809f085a00bc03f804f027e01e40138b3f014e1b6436d86e50ed604846ca811d088a118a090c1c1008e389c6b58d172245027e01d8003009a39843d28e59009e43f472785831cd2027c71a85b707820f1423c83df041e3e746f284dd08fa017426a8aa30dae1b747e4877d07961144279409f8b5e00bc59f82a52281013604f8e15009a048472787a31c4d027e04f80e183d2382204fc09f00ae000c15880e10766057a070c0030b0644cc0708e68809b0134704409f80ae0f7c00181330242027a099c5f100fe38d470a822303d6382489c819c813f01347278e35026639942e685f100fe3824112802f1bf6027c6ca404d800617140268e350d12045e73481170b0504ce09987e8809b081c02641338006123c3ac8b791ad5048602b84071cb2000c34686871c6a39a473682b5092a1a9432c41178c262d1a070c48f00a1015e001804f00ae123c8dd405780061bac73480518d0e396201dc1e91c29000e0018e26806b3dec70a40038076382402b80e1082a00d46ca806b00a202840018e6100ae03848268e690076382410987f081c3000c73080571cb200ec70480e1072a045a070c0e11cc1045e3438e6880af000c7308dc91a5e00b402b81171c9e10146978e1500b6398409380850dae043c39986211cca092c2f28120822f34bc02b8e15000639841f987210101015e02b80819cca18ac7364057800639846e4802d0076382461585c900ae41143cf8405024e15f42f98e4f0b4e167473482071c6a1a346018e5880af000c730840522b100ee01a8d95000639846e48039000e16ac70a803b1a5e16f402b879b1f0e44d43c1832d1ad608cc734843b16f20b8c3d48e6480af34bc730808100ae393a040c0071c2a39842f68117010217b413681218bfa189a08bc3df0589015e1f9861c8077001c70a8e6100763e1c3cd805701570b44727405780ea41ea01dd1350f0635ac119843b208100d60018e61007638242d5803500ae34bc2058e4f0322416459a4057806a0f7c01d8e09000e38540018e611b9200e402b811522a61b648228d6b1f0e1e7c2de843b16f21e0c19682331cd20b8c040ce650b92452a01ac03b1c12001c70a80031cc2372417b82571cca179c12585ab0b7a420c6b58117015244d411c80350e2610b482283c1001601141008f771a5e089456e82e71bc900ee07180031cc2372401d8033005a35ac69780810107082453a403b8b8a01440718c2b010634bc055820900de00ec5768e4f0bce399409083df182229d46b54121841243e41f1812c8157020c69780e300063984040ce1504a6432438f87630102000c73085c500a2048420585e51f1209cc0558e3502661fa42058b9e826738d470a8de505ea0b3c4dc40ab8426184c0ee40838006398461586c31c2a020c0558e4f0b3a101c10380e18d5a3962055d15b0dae3f240c84083a2b61b5c7e486c31c2a3dec040c1911c9d000e6e480811b2a389c0018e4f081215fc697802d0236447470a80071c1201447c5912900f611e46f2813503ca2b7471a86d9042a1bc486a8d72800702046ca80631c4e16dc6e4811f088a000c2ed80830156038470a800715d63822070c5b7026502ae6e48e2701023654031811f088a020c69783ed010204bc7138d95023e24b2041c3c718560f7c20b84131a5e396401681d51c2a020c36c86d71f0e3f241e683cb0af611f403c8f9d0a9238d484f8e088007389c0408d95023e399405583df082e16d4697800321dd02ae0408e271b2a047c22280ab0b6e0384099c211220503866ca84451c4e047c697812f07da259a055cd951c4e399412b8e1504e6001c4ad8e09025e04b410b841707c5027e1f680e081033724040807300d601dc03a8de51a5e393c70a81e91c12389c016813500aa002c2068e59082644a423c82891c6a085488b8d730bb60a6473281550de6415a040cdc91856020470485491c2a389c04f82171a5e00b4093870a813f02047048051013e39642098f890c26423a04fcf8b1c9e389c0408e09013e34bc61585491c2a3724016805b185a10348b283f11bca128c25384a5010e1b5c087849d1cca016c04386d71f923fd4087906d058e259412590b30352069c126839b0372038c21f8183031e04cc09886c5017210cc05582bf0a521d0a04fc94d0c26252a040cdc903d2385471380390b6e160404f8e590826424469781272496083c71a82a3038e12341de83c3085a012c6b5823903921c3c38986e70101)) (q (ReplayFast.packedGroup 6 0x5720e0c6bb1bd504fe0dc88d3118e156c09f8453118504fe29e8155107e158c2a085710cbe138c09f88c8837306e40aa81bf80c220fa0dcc15511aa21243078453108d05961cf839b0cc612ea0aac15502ca46aa0d3c7c5235106761a3887c83233c1438487490f9621f434291cc82ab055441a855f073e0e7429e87410dde1ecc3e290f50cfa224a0c7c347073e0e743a087490f6621f43458c8a82bb1aec2bb415582aa209c0ae8834830f0e641cf86410a6a3f4438d415d8abe05740bad027104905061a38c8b0cfe21f2099c1410265049e377812682cb138c27c8155104d057629a813e82ab15641cf839b0cc612d40a0cf550f8e46fa09fc399073e0e7432091830edd049e3bb8126827b3c1477f8800826f0e741cf86ee8267141c28281278cc612d2091c54517de43d40a487bd188635c2090c30105fe273208fc563019606ba08ec369068e42d429783870d0a1a2c8c2904e82371f143e586fb0e1206648fb88ea822f18ec8214115895a12a46f64109851e3f72083ce4b0952395207bc10104e5011e6f68df1095237ba008c011008d0386008861881a7004406940db80220eda066c0110b75032e0088174815700442d140a980220ce2053c0110669027e008832e812f0044153408780220a0a042c01104f1020e00880cc810300440b2405d802209da013c011004d016e12081dc8073019483a402393ba269413d89b8803f187c55540198c5e3882008c039038206fc0088097046600646078e2906c60e2c0404011900e00e4011801f002218443fb8f2d00b5004600c801100ba07040df82fb010318bc10e405d91b2016e3078814803f007c35e81bf1c52382c00c82391585007e403815d0d6a00463088011037e007c7148e0b003208e44538d6c8077199c00040238046016c1b480970075016e04b810706d21f841ba8373107a148c448402380720da4403861104660d842cb858f0382004401185a106c63bf41ab838f06123fec32b80190ce22f3464a81e718b6326415482d9114500ee1b788b08073017442f80390fae04244378369007500e602e885f0072148c42c8365068a00ec437861110aa016c1148ab30e921d2c77f873d0df60204298853710da219c81391a910d502060df805d0072184402d8df91c5207140cb8149053e1a9c35282c310b500ee02e885f00721a6c0ae808110da016c01d40618ac6407a02ec09700720dec1b182330032303a01cc03900ba217c308809680bb20e40e0834500ba006413d8859110221741be87d480bb20e41a2836703820e243a48f051dfe21d442c883710c500e64378839038606fc02e886d0a6200e4030885e80730d9c0408855068e0e0c0e0803904f62164440885d05f60c7c1be891721a500e61a383670aa606fc6fc8b1d07122f4411b874d007204dc3884081868e08cc00c838900f730cc3a5405d80ba21bc0e181bf00c3086c04b405d82ba217a02dc85510be366413d87d70a46216202cc27b04520d9462f861f1e29015e29f84fb0add00de77f8f050abe00dc0d040518cca0002026c6630001012638d803d8f663bfc8e9403b8a5e1d9201bd1b9112500d623784f509b500c62508d18805717f4318401b89f24092003c22300860872001c05f01521b1a000c01b1cc2000c72183f71c4e00ac70a80071a5e000c7218031006e1e7c82281151b2a01d4000801b083e108c09385ed006900de00d8e610006390c8628080806b021402c8f6b098e3792015c0071a5e000c7218031003639842d480f6800f389c0158e15000e3824021801b1cc2173c0018e4316522c5c6b58d950252091480d402b8036398401585c9010100ae01a80010006390c00d8e610b5217cc7a88799085a3f245948d6b0056103c72781911b2a39d482082451c1100ae0018e430036398401a85a90be62ca46b58f510f363d743ce87311f0e10b471380011cb2106c3438a691cd237240158e09039e161473a82991b2a047c3a88233007e380c06d81410132128443f837d04960bcc26f8286806b000c7218037007a35ac0418e08800339b40008d2f0006390c00d8e61006200d47ae8949085e35ac2168af50b5218ac73285c90be61e7c82285131b2a02b401d8e0900921ba201dcf870006390c00d8e610b52073c3228e690d4a00ea01ace270f361b640018e43000234bc018801b1cc216a486281151cca36548a48b351c9d00064c980011c2a00d4727801b1cc2000c72182091c12083471a86891cd239b4352803b0f360b4201dcf5d1f0e25a41fd8751085a11e4119900e806b000401a402f852a47b2000ce270002393c00d8e610b9e000c72185a9166a1e6459488871ad500060f48e091c4e006c73085cf0006390c0268d95000200bc01d404d8006390c00d8b171cc100060f48e091c4e006c73085cf0006390c2d491491cca1ebc86280010f323d44087842d00c200ee5948d6a805f006c73080031c863f1c0948e27162e3652015c0031c860ebc534842f1b9210dc6b5401b8c5e39b2001c01b1a5e00bc730800321223852001ce270056000c0178e610f4a396400d8d2f082e00ec870847d09ba37940038e0922420adc71a403b805e398400d8d2f042e0382017c02f1c12006c6978057082a39641ef802b1c9e1734001803b0f323f243af81911bca36540f48e150382011c71385ad1ad500ee0178e090056) (ReplayFast.packedGroup 6 0xb2c40843af8cca2bf21cfc37d23b507061bc81c0873b14f43e08892873714f463188990e0619fc3df8c8a87330d2c0cc4339926a037419c8d6c859b154c166439586a20a221c5c35106c7154414443619a062e4219cc0c1017e2b1a0eac1d51441088618581d30441075649a82d106d2075419c89b083ab07543098a0a83ab0da463188990df21c0c77f87bf21ea284c2ad81d486730a045d58ab282371a5c74d40038236000a19ac11b0c0d0cbe08d86048013046c004431582361b2a168c2d1126a27d417b82a51306284c0cf87070df62d4c30989b085ef24d4505845314250bce874817e85c713ec09142d98432028a168ca1f05a224d216bc123149d0b4622c8a12842b085458542cd8a9e295208cc8f1024a0462126c30504990b267a4878c856f0dfc08f80ad1fc50ac61ad81d3051e23f2154c4fd1cb50a9e1808efa854b15043c8429f86d20d0c62f827b1df10a268c48f570c9d0a1e3a9874b02390a0e7d782799e0a09de3a4878d0f660e1c3cb868b111509b61b3827b1e0e3eba129c3751e0a3bfc16b873c849b0d5414782459112081a120c28f060e2faa11bc34722f23bdc67540a984560df464b82ad03f602a2112ca7b041223aa10dc7b3234508563398050841714ec1ba87cf10ae40aa104c11b0c86017c7988bef0f7a04d40a786d302da1c343b086f4840f1c1c3e2889314f607a63308167092106e61bb83050fd905d63d98c9282bb0d9c46c411b823614c41cf839d0aa21c5c27181e90e0648543c781b9214613c4413880f08de057418a819702922c5440e8451102d057608d8531073e0e742a88717242a1e3c85188270372138c38387c50d6205d40ae881c83d70d6406641e9823614c41cf839d0aa2142208dc11b105907761828be4839311d45db41c386ca31ba0dfc67d0d3d00461bd8565002224020d9c565013e06ca0bac7eb0aa21abc8e18661100605d47a741b989da20920bccafb0ad1004600881ae82eb05e43f5416581fa03e40134155870202ac0d5413781fa481a093c52f11763d3208dc11b02aa049c0dc853d11a606fc1cd811b026e22fc2758132824f05940aa8175073607742758127038604cc42341c3826e05540b281c30c1e07220eec13702aa05940e1817511ae183c47241c38aae0e7c1ce853d024e1bbc27587c5038507260aa81370736239442884eb0266049a0b2c15521d6059c0b285290f2105560aa882682eb14ec0ba81b9026e0e7c1ce8557024e059437784eb02ce1f1487581c3a37e21020dcc155023604dc45f88cb09d6049a0b2c39f073a155c3bc816482eb055409b81e8824f0e7c1cd839d0aae049a0aac15509c605d40dc81c3106906e60dc85610a8615d20dcc15509ea072435c81b909c60e7c1ce81c303ba1dc43a0855b120d077629b81c902aa138c1cc839f090618f40b088348393046c0aa84f5119207140e488d2838b158480f418f9e26057622488ea82ab057408d85610416234c2b8811b026e22fc29f88c909de070a08dc11b031e07aa08dc18f03ba0da4103834502aa15041cf839d200a15dc0e28209109a1ad448c853d0e82046c3a487b302821aba0c7c561042a138c27a81550a8215d435a818e842b46f40aa41eb89c607aa0aac155102d082647f84570fcd077609b880e839f3c3437d8a6b0b2a43d201ac5610069063e0ee8824827f14f409f418787aa0f5c2c3800b078105560c381552355061e0c381cf02aa0cec2a5902706d204dc1048539031e07a6470844f11fd063e1b481e9031e1faa104c13711ca409c48c820789d607a20e2c55f0389073e2b1818702aa0cea0c3c155026e061c2b18209039e082c10341cf830e158c0aa82150416244429c845d0fca45dc44f88f9073e0e740e7420b8a86082a10ac187041201840ee420984122092108c3011131082609b8210830f061c1048824842313bc407420982aa04dc8d5820909de2102104c5330abe063c41a4187830e212c2af839f073a14ec1a287410df21ecc47488850c22324c4884187830e0554104420b8d6a15ca104d1ab1069081e472818711bd07760c3883482ab138c0aa81dc80770b1c01d42018ce600020eec1dd0732080435a8e44840310b409b8fbc83bb20d427181871049055627a81ea826f04dc0ee8155040246ac4284201826e18340ee8834826f04dc27184f903d70da40f48826807719cc01d41e9873e0e6c33191a90aae2aea0f3c6fb1785048e1d981230c7a14742dc8fb083bb14f40ee855b103907961808f9683bb04dc1b48347073e0e743a086ef0e921ecc3e283870d3e075633f91cc838f02e467e413f86d20d1c396859510ed04de09b87d3101204fc271815c827f04fc2b188090cbe2234875816711aa071c35d888e838f06e41cf839d038e070c44f88f9039f317c2ad873e838f0e7c1cd839d039d06e629e8537122104fe0aa87ea826f05540dc813f026e2144875856302ce197c4888537038e05544288563073e0e6c1ce8541237a006c27181cf9232155c3bc84b8838f06e409f813702aa21441bd8113038e23d209bc13702ba072627181c38a7a0e641cf91870c823f4209bc1c30ac6197c875816706f614f4089813711da071e06086bb1bd61c8a09bc65f073615048de801b09c6242c25c8557026e1dda0e1c53d02aa0e7c1ce81c31096461c3d98741038b156c42441c389f6))) (q (q (ReplayFast.packedGroup 6 0x181e0008f351cae1a0472f46059efe0b147c145fd8dc2179a2fac9f302a627322f3c5e51ef609ca2e9c9e3060227c22c0c5811375173e06080c91245169e4bb815322da25d20bac3531c5204f40ba432f826a0cba2cfc27b06ca1d922c0c303136d147e2c6851e8a8f3d244bf403582ce00d228fc53310f6147c4f44533943e45dc4e2451fa2ee26e2277ca21196e27aa252c22d0b750aa62b382a887cf3c3437d8ba6876f03e406542778d2a22ca0e5c101155a121a0e4c4870b8603dc19182e71fed06fe339804c832304042778df682d3198c84240b3839202cc26d89ab125e05a41db89ee816714c40e4816913de0d1405983e713c102ce0598b49039205a44f78345016606fc1b4855112fa072c04287db0df206440cc91f7034506fe0e4816913de134c507811d868e0da42a890b5023a09dc3a58eff1e1a06fc82743e78a3e33aa0e5c78d0b3e1e52042ceff1e0a21d47a48085235905a60e480b302d225f42c6858082d307245038531039202cc22a83e713f613b45048169141e1adc0e5416986ea15440e48813094612944f08ccf236a199455f902d01e205a419a44a590260b1c112824d13a1091614783050489089679887b31e0a08921f3c3750d9e48c20e4c1c90b4d08264f88453125507260e48565111a02ca0f5c099026107260e485328397096430181ea8393169c10481c907ce184425280c9039512962288375016616b42bd80c90f9e20bc37c43e78c220e4622889ac839711444f8820b13c507261c88451135a114410485670d7a02cc0898c83185e072c1f381c9132d072e6238f0b03963c843a48a1710a60672250c66513d508260598c5304120e46228854684130e4425189b50fea0de41a985c515923c144d28a7b11d63d24104830513450e462288d13142d0b263128ae4850b0df47f842598c4a1292117c0fb01fe009a0e8c1ef04b21d6a0e5cb11188e17120e4c4a11c520a6412582330456074c1ad81cb050a382c46781d10e5d021677f8f0506fa3b044498875045e19840fd80850392025a156c2c90ad108c6107863081072fd430a802904620ab404180ff072117161a981748b7f3b048d345bb825a04bc01f80de8b6b3bfc62f8a068afb23a40648ab885430d4447480c90df21bfc5ce873d0e4a0a822b9c2290afa23a2143c373177d02ce14380b30b010a1e05989bf0b6a02cc14385731b36283a2dac0b3137e0a1c05985b506f615940d7890102e205945038c5f08aa1f1437d89fb012a2f0c09845b5816615ce2b9897c816702cc2d3c45f08c502ce059811b88a22702059c0b302360a1a22dd1f901d1046e2288a17023611442d3411b88a2116c08d837b0aca240466f81af01f205c404f8083026202544fe411b88a225fc1b9855108a2128c3a987c50e0e1abc8e18a7b11d613cc40d866102ce0824248811a8b5f13b44d745a7935a151e3f98a1689bb3dec80e44379dfe13ca1e9c4f112f5095677f8c5f12fd046e4e98faf12e902ce059845b08a227f2070c4f1137902ce22f8463050e11446cd86b706b202cc2a384f70c0607ac1e985f50c62186c07084dd02ce33e44bf40b3850e14b422886b70c2215441ac84090ad21e3c37d85a706e63e8c30d86310bf217d430180970052095420c843706ee046c0598e79025510de20484368b5b23a44d642559d5e095c12a8db921323a8a2d5c37312e5169e4748ab08b4713c427689fe8b433ecc72d405b8b7e016a08fc37f023d00ee251803a8b3b08ac3ad41fd841a07f22cdc37d1211165e18586588b2b156c355458f868a21da2c2c3671135160e1a2859a8aff03cc91842878afe0a1c2bd8a070a9e0da44df8a0f068e1d7413b4581940e1164497457f850e281c2bd89bf053e18444d542878afe15ec2288287142d15fe228857b1382184428e457d869e1c022bdc9ef08a227c22b9c837140d15664be853388a225fa1a6cf0d0699148e1b285228a5323a44d0452384f62aca28ec8791359144e33289dc8447087411180430139141e41b893089b7136c309846281eb196407a815f0a0d14263358f1c8a0f257c6e345058bb20f42279d1c313c513be315900889bf191452e409b80de026a23ac475062d12661bd920d061e0e3a0b9c04500821262017c173005d136e309845907f50e5e3838f050df63c343c6839689032a9472b84811c7513560e98bbd1e55134e297852d141d03a6318802b0c4d039607280e912fd12ee2b4875d0f190fce25d83f3149112ee07380e91475129e20d8045084112962fa863083970a6411981d30bf20a147058e630e5e16ac0e541d19c8a3e1c0e844a18c221af224ec45908be294a24ac6fb0e963a32245cacf0bae2c8a242d20d12510ffe30f8a3a87e7039456c43e7861a048471b43e587e60ffc1f283e687ff39241ff8d2687e738e471e83f31a4903d607a89328243121409089dc890b0484242417b82f605cc01344858606272a241cb1315e61904577447786d21e345b6879488c73e64497445d89da24ca21fc28f05f110de829920f150d10ce320848488270da41b98ad083e707cc293440d803a11dc8b7440989da28421fdc45f140d0fc62b28381036206bc0b880aa83eb114c50b403783ea00da1f1cfb7143d0bde0ea860f05ed0f2e0fd87a683f307e412f42a99f6e0aa20b6c29505f100260b6903100110ede1b4883a8597) (ReplayFast.packedGroup 6 0x27ac2ad861f054d031630880970a72031405c860d0df21bec3818eff0e961efc0a08892818b157c11b853912a602f44dc89b7060e0a3c1ad81d3116e135205ec539068e225c3504097939220c4310834513b60d6c0e9809705f60c044f5828f0576052432e80a786d21be437d813d1839025e29d83690f9e031405e83a10e5a1d247828eff006f32cc09a401f810a007c04b89ef06d226ac01b892f05022acc3a586fb01ba02fc5a98d770d6a283a04bc097006e082204bc037012e029c49189b506d214e463181c31132361437c897105f60c044d18eff131226948d481ef04ca0bda053c09706d20d0c01b80a723520bdc0778281127224847d580810f7e247c3608ceb090903be1b48ab30e963c347d580c783ea24e2053c7c50f9a3c343608fab15660a0449c40978d6a00dc2e7408181021d247468ceb124e090449440819e0a3bfc44988750cca07bc4944037812e26ac8bb897d0abe27bc1b48081141e08dc4f080a7141600dc38d8f97105e1eca053c55f046e278454d80c713a102064f7834322ee25f42a186b5014e282c2b091750ade282427c80810df21d246798ceb13a22784063c241132902067828eff14f623ac43a8f131126059c071861b0cca18c44f086090bc202042fd40a78cc62a6c55f815d13a1025e04b89a7014e1fcc4fc40a78d6a150c8bb897911d21be437e8f051dfe1dcc47580e3014e273406389f50ac245d42b789f309c613e40a98645075627b2063c55f06ea198c14d85cb0d6627744f9861b06fa09cc13a860303f6031a04bd177012e25c429d80ef038626d20f2c5fd07a9070e2af8953046e268c4d28241131103be04b86b50a8645dc4b881c3136215842b784f901de26a20e1c66315362afc4d1815d81c6029a077c44f1359025e04b87f322ee03ba09dc99b132e109c4cc40c391d21be41b4882f11b10206164837d03de47ec3ad862306620c8c04082f8812f0da48bb813b11d2236437c82fb06020c0c77f896f12ee030c8d4837d03de166c4c185090cda025a09dc5430276057405380e318e623aa0aec36922ee23a446c86f90606030a09dd1770d6a1fcc077c369130e23a406488d904161be417d8f4913d5029e1ae86a90ca2192c05380970c6203362f08272818f0c8c06640c385f604847a48974803f021400f80c701de26ec4d089251efa030c09d89c881df082443c80ee827f114c0e1413b8d6a38a2077c92308a626b200fc01f018f27bc4d589bf053e281a01bd0271411007e042801f006e14e406389bb068e0da435087b30f7e3bfc36091a919d614cc90689b8818f031c4d3836501de26c49069027134a07944d740ef86ca167c8d440c78a3e3eac3d98eff18be27c201bc0370fe6268201bc539006e269c3fa8971112e254c38d8c8b135e031c4d8813f039e19fc6cf40c7912e1c6c2af834706ca198c8d48abf06d61f140778257049e1b2419a813b19f100de1a882290a3e20144bc83711f561ecc3dd8f051dfe094c09e873d0e4a29ec47591a9047a04ec07780eb018e002200fc085003e01844fc89b513920a7c50b402393a6113c4e7401f810a008c4f789ab137e25f413d801f140d008e0ae823b0a861ad411882dd06ba1aa43258097068226ec4d0852906ce1be4064820b1e5a23640118f8d05f600da1a0c341106e147216ec9cd134626dc1b3886082bb057411dc9f9136a27244c3827b003e285a0aec15d046325e44b8887912e5057614c815d0b020dc41188303134e23a409e86f884630c0c4d380c9045214ec11d415d8d6a08c416e89bb02ba268216ec2dd0683269c47486f91e0a3ebc4f842dd84f60d62118c2dd0c4e08c44d38349045215f2118c37106820e142af87491e0a23ac0718efb1d52186c118838c85bb0b74313c9bb11de268216ec37105ba269c1acc7f50c410b7646d8990810b283404282dd06b2314c5118627126e02bc67a89d88c4f0644689898486b328344e383591446285430ecc5f0b3f1d4c3e243598c220b760428a0d13660b741ac89d9015e24dc6298a2322da27a42cf89850b1a18722cfc35106f22c347d54359941a0d642cf89b286b3021462982dd810a0b744c2837b06b2276477e899c86b326cc50683590b3f288c32189510f7a1b4c474435985ba26146cd808485bb271c4d98085141a0b74511835913b245b44f4878723690d664d98371054308a415042dd938e021435b82dd13b21d3c4f486650516285216ec9c706e20d644f482ff051a19942af82870f8a1c1c39b86b311d6098416e43598d6e0d646d1899c8a3f14e42cf425d84ba094a042c9f7141a021449b80af16b62762042c64f010a08ac28f8a230a7219ac08086270eb62672335c9f7144626144a9862713b2199e35e8c311165147e3088085936602143f98a22810b27dc4d983430c9e092c042810106d2199c4f48ceb0e923bfc28f46678dc6287c474872b235102164fb89b3068626141b3808513d22f5478f4085930a26cc32788e90df23bfc04291bf143d193e4e3864f1446285432bc7d918bd193e32786111365193e4e3887913ed189e4fb834713d201ec67546218a760d941818a9b1d1a1f3c3968749018a02f47828eff0269187601d8a1e8c330d2c3a246158d724652306c53b2055173e2e78722826b29ec4758893026a03bc33280088c1720dc4f841c3838624c2165c6650595)) (q (ReplayFast.packedGroup 6 0xeba15bc0d302610a9e29881688537165425a428b834e0a2c14d8d9b0c1e0a9a14dc28b034e14c414d89f906a6317c5fc87c4854f11444f7429b86f63bf44cf8c5f0f8a3c3429891988517069c4f8837b1dfa265a133c1231631099622c846284b70d4c010425783aa15342729205127105a62748168834f069c12780b303b22712127c531023a08fe30789c8847b23a44d8423b89c613a45278fb70463048c51041f78706174a0d3c1a70c2207da0d3c2310166069c05984e91f1e21e450541a78aa214c41b281a7210a09ec07742318c1e07de0fb86130a6202cc08e8a21018213a484241f7868a14c40fb827b023a26d20fbc36503ee0e22110c16f052108460598209941607ee2288a1283ef14c43a48eff06ca317c3b28a1683b313a40ec41f588b2274a0ecc54d1031074e30780b283a315440d341c3a14636fc3c641c18a5e04720dec567149e140472d41bb8b3e21ea0d3c5310c2d066e0cd82a3047d06960ce8d3a83470c84376419d87ea10042018d3c830701cc7c881da809f013c1e04175812a023c01341638a2e06ba011c3750452187c07986c90046099a0b0c62d04e505762f38f7e82a30da439a414d892a33ca0a0c60f003d04fe0808137090e1d6c0b7822d004e024c097413d86fe04dc0d5812d02de034a004c14d001104ee1be81d08243427417c41118ce60abc0004109837606f439e40e585fe096a04bc0e51382039c4b940858aae198c25b8775231102061ba85aa8077155c33191f3096d00de0568110804b11ac219402385aa069200fc085003e008c0e08163004a25f44df86110d7637ac1bb89e1141e204c01d8037236a282c50481cf0f89009604081630c221aec0128375012e0d4c08489c118d62492084c3610a0d03164f18669142502a64f586691441025e50b855d127227245ff87070df619d452689db029208844cf40818c221aec6fb8deb06ee02044b9897f12ee187c3328e6721ba0002040c08106a6025c38686f91dfe157c8bc81751371025e29c80b9025a038c39388ea8103272450b80a913d500964bf8453123d008e00f80850046037435d8081135600944974081803e021404b80238d76008c8c08355064645dc30a83790102283c4be89d10a7a16fa040c02322ee185406280230c2a1aec8c0835506460de429d80810df223a44da85bf1345020601186150d7646041aa83750abe0c8c81c857706f23c1477f81a301c609d413785bb025e186c00686b303b213e427d80810181008e01189bf0212283c2da821a8213407c8f5856106ee06fc50540238d76008c2e740a98cca0a2a04bc6bb0b9d0186184903880471aec81c80970046018405490f107260dec062c9710fe6261a054c0970046018435d90390aee0c2c22d8219025e04c483880ad01be044400790eb0f22060c29f84c901021284000406180c2407c4bb85610076260a011c0970d7615dc2af8375004602a422d80c501c6068c38387090df61f2c2948c5f0b59031609685bb025e41c4006880a815340e4187901f15421584339800101de23a4381813a8047025c1ba90390d7615dc18580a9018a02048ba84fb0ce6000407480ef0542008a062c9db139226d42b989ea815340e418583750d7615dc0b0901f0ac219cc00080a909f603a407780c5004503be33189b0818b0d2c47486f90da63c1406240e98cc62712062c2291f5e0c7414689e2815313fc90580a88183198c51040a98bf203a204bc6bb0e9e40e4184837723d6267c2bb808109f6116c8fc85b28103196404087f31345020632181f6803f021400f8097010227bc054892b0c2203044fc40a98c2227e429c917712f202a44ee87d9236902a6115837d0b7e27341ad80290151020604083690c22283c5038d850ab6274411b89e1191e265205ec53f0935020604080bd01de03044904081817a00a40778081018a04241b4821106d2278c2ad8c630736303437c410986d2323c2298d8513a502062af8081027a08ac1be8ec10e9204240ce40818a723c2c2af8347046e02044f18c21069a1c1a077c61112720da444c8301060627ac4cf8c8f13b502f63089177017a0da40778d8512ea03ac4b740ef8c2245dc05e855f01de048409ec237131d04866238749033a00a4084c85306b602a2077c3691e1603ac090807b80f60672075c5b902b902f64c380bd1e16267a05ec2cb13d5025e00f8097140e18445078657137d025e00f80970179031e30589ba817b18444fc89bb0c3a27c2053c3530c9100de1a98cbf231205443d98f051dfe23ac0758036812f007c0538097131604fc49040978c22025c05e89c9124a03060608c3c817b0da405e8c6f018b0d1c1b4891f18661f143a591a919d6121417b40bd8c22031a04bc3690abe025c4e489250a72254c11b89b713720d6c0e9828f060e0af431e8c8b0f663c145b889c0812f02f404b40a7810a007c30880c5014e267c1b4811f060225bc4c7920d1866069c4cd40a7933e262c2af8237068e14e444b80a70d3e197431e8149023e0bec4298109131d031630880c501de16e430880c501de0da40ae813d0281057609a82fb0759050609083ac827b0da46c2811f05f604d44ba856306fe04c409681af01260eda09ac1d31e5613542eb8870823f0da41d640ef86d227244c3834501de02e406887cf056e1eaa077c131025a024c07c811f142e) (ReplayFast.packedGroup 6 0x32e06b8221076615141c081050c9a11c4149849f02b2055405580cb05da41aa082c259010d014e02982990372041408080a8820b0a640dc8189020a159c8b686771e42014c35e835d050a08b42dd80a8820b010406bc4a3037d02a6231826507f5014e2b3805322da05da029c56702ee04ac2a282990372184c020854d09460e0435b908d0ce600040548101020a014c06b8a4f000a079472384b3095e377c0d482bf084a14c438b40d7876648240858fe51b39014e14c81b902561adc84683810152040430980410946159c280805302163d8c0b18fb080a701042718299037204ac35b908d01520404309854d01ae406c4a0805281af04ac02084a30ace14041d984e3053206e435b908d070202a408085450c7605640d78515093e18f40ab40a98082128c33980010a8a0a640dc8613070206c40d585150c76035c097806d066e02841d98b15093e138c31e87b70f1e3c347e580a881af128c5ba863b0a9a3d8c06b8d151b42014e29885690f1a3bfc02941578a9a14c42b4878d0f1e3bfc78680530d3a06d2095c12b22da055a095c12b02af159c0bb412b8082128c14c81b902ae04047db86130a9a1adc29885690f1e010c78684590255055e02084a31f6e159c27e8299037215341c081570c1e14c435e856922da010c0d5812f1b1e1124222806d1caa373c7234157853206e430980410a9a128c1c085670356055c0bbc60f0d79055e2b38fb709fa0a640dc908d22da1adc7b1847f1f6e14c42b4878f1e1a04ae8d1825712a9014e43d894480830a640dc804106aa46040298041053206e435b82f7020222340c8916d0a9614c410a8283046215a409681e70f1d014e02082990372423405981770aca0a640dc812b020604140ab80410b1a0e0405181af020604140ab85450c1e163426d809f06920eec2718053017206cc2a885310ad23d640cc41b388c211641d38ac080a7040c1aa809f1fee05640298f6482ef0a640dc8041211a0a640dc858d241a05da0ccc70d20ee25520bbc3590a6205dc22c892082ef010c3ed415789ee2c8c1a48157004d04ae480804080a70acc0294043886e1e32020c211053206e41a681010ace184c020860f0a621af4509854f04622af42b4878f0df6065c0cc8149017204ac0218db9071201c41c2404389fa140420a8259051635ba020c10107022984371817702e2034c1b0812b0366024c0218041062221c4102438594260e147b5438b84560d6c92743899b72111476a43858892111477185e51da90d861168440869b0a640dc82f701660fc41a684e306920d6622e845908110d362b38299037215941c0920d03a614c435e85a100020be408e8512869311bc573434192f226040248986812f025c8b0432f9112261a17cc93908b2285a0dcc1b9054e0382166ccb713b9096e30782dd13dd074665b89e08373096c0d380e103a21544166898306e206e45058a210b8a3c1477f81a1112646d40b386610922279a166c5670d6e2a843a7853107c6483c4f3428394160a0c4d841b9846206e2141c7f3144108c62b384e307c608c4527425d8f1e43ca12dc0e103a2096c059860f04ba06e419a8837091613c44fe425d8166183c14181b98a620dc42a992310ad203cc3c683350372246c1a9825d13c50a0e41b840884b7069c12d42798166138c1978f9a84b702cc307898704b63e6c24583d284b702cc307825b130d093e4b88987071626020fdc93d08b228ca0e8c24f03f6093c0e88a0a84cf0d4c2a992310e0a15a47ac8032849f0744059420b86a60e5a0e8c2f903a20384166860f04160dc42a98283068e093c13c84e31f5e13c41334283964209b43098acc841714c41b8855306820d1c1a4828304150d26298824f06830dc45928b2109da15fa011cc5f0f8a1f243e587290e12008a19ac837142d0be616681d101c2183c30982f90a6211bc2a2833506823ebc1a1c11d142d0d0627187071e0a1d2429180a713690be617c833f8a5e14ac50e433586e2160a17cc2f90aa63e142b480f30f2a1b0429189ac85f316bc1368408859b074430580e083a303840d381d114960be41b282cd0a620d143ef838902921d2c37d8f0d205602e43078a5f03d2294422a8a54859b29647d682cc85f309ec3098a34859b14ac52a82cd0975074617c897903a2138c197c2d507a5074630981d085ff04c4096806b014107461b2897104f6074217cc60f12f2184c7cd82f913020bfc2b4854f12fd0bfe3c787951e1a1b0438d852314710be6297852b14b9082e2768b1e81930324105425184a2428a144c4e903a9093e2a980bb8a5e22e42b4403380be0cbc0cb4009869e41dc05d819700660022070c0e1136d07a61d986a31add03860d3824f12e6154c298808103862714059860f13920d4c14489c301c2483c382878903d226e2127c1a71376093c05982f8849f093c4dd40e189c6048c07042f9938a25cc4df836705bb14b40e142d587662b3c901828b8c9a021a0d3c28b034e0b544db411b823626fa16acd9b22da27244dc87d92385069e14581a713750b264e8845113a50a2e14582c9054e275a164c2c905aa366c1bd828b0aca02cc48081af19be03e40b8809f01a604c40498499067e14c45408c5f0f8a3c343508a8285ab0a2c0d389cc85930a2c16442d389d2198c16942c983ea249a15ec9f913e60e944d342bb8cc6)))) (q (q (q (ReplayFast.packedGroup 6 0x6d2070c0c1034e038422c845f140e183c50b811309b6190c5f489ac81c303040d3811901c203b40778c5f1426483427940e181c203040d3811901da03246cd8613142e28844da8c5f241a1f1414389ea823314c44988c5f069604643e28f0d0d42183c49c411986e60462070c37301c211644f8853108be1d5450386131359038606081a70386070406081a703860664309860f01c2285a0e3c4551409070e1b9829913e224ac30f8c5f019214c47d187c508aa138c37d89ed21420e640a481c70be906661b980c9023302cc0e4893481c30a7c4da40c181c225cc07080c10332032408c8195130e074c24581c283a703b44c141c392f611544bf41958c1e032208cc98112ea33cc12a86f881c3030408c81c301c21fe40ca41c38232030411f80c88233030408c88370332274c40d819581da063a08cc0c10192183c19a40c1818225cc0608199032a04641c1891f093a070c16881bb091611844bd41bb837625d20e1c2d3032b030448f849d0c1e261a08cc0c106e6247c22c84db0a6229243aa81fa818304640e181190332030208cc507124903065c087071e1a030441b89d323de0cd2060c0c1032a136c0e98925023226ea060c0c103a1074e35b860f01660ce20e8c1d305ed072616e892e838711644e041bd88be26fa0ddce89130106e690289a682d3033c50e4133861e0292010c021124d04ae37d8398824f01b40bf411b86f64542078c101027903b606480090c1e14c4076811b13b503b6093812b019203b4307853109d2070c851920f06ea1e3407889871dfe35d40e4412b824e0324307853102d2272208dc8b9214503b600480ed03b22732063c0c712f103b60768a9b09d225e43318375157e1e24099844513e103c609389ea81db032425180ed020204f40b140ed89460a9c09540c9816608240ca80c9001225d40598983037606e462980c912fa14b405989830102070a064c1b9019206e46cd80ed023606e46cd80ed01e213a410841bb824e261a0dcc009059215ec54d8210836b271409389c88257271454d89ba819306440598487020203245ba85ba8193314c0c8812b039204fc30d81b5132a06e40648faa8373114450b41b5872226aa0d9c0fd1cfe01b4097411b823608441b981b31a1e283a0d9c451135a0a8450b40f1842215641ab837b071e0bec078845123ca285a078d1e5141d03b60cc81a712e9000e001844b01e203b43a08315096218cc23640258a6a00920d5c55723e906a62d18c0881a303441c54199853206e20c5c18b081906562988250831f333c1124153869614ac0a981558aa605542b441778df2055e7828eff031d047614682fd05bd03fe2f490c681df1ff43e240eb837e24d206bc1a7019f33cc37d825c81933d4c3d940c3816e03fa060c53106e2070a05dc029062d020e4498a7b10ea198426e405f868a1612029c489062d010e4a282cb128d0106246815680670404097400980120a640dc8567006609dc0ee86668067002402086130166010c019805302ee0664277808301d6017a041c0430012184c059804100a613bc0198177035215444f385c51a1602ea02fccb71335014e059897d1306261c0dd897680871844004403380120a640dc8021008200cc30980d70166260c6898a2080672f941bc835b04561a54041402189b6002601084e9001204ac00480b300423e3c0198041053206e455081b3008613a405989830186282a021c00900662a8405981b30082035c4c18a0b136203244f34033801202cc7db80218012010406740098012183c11d800909c600cc16a860f004214c427889ed023a2812010c60f001213a41188041001213a402184f1053206e41bc83550066183c2a284e308de0b54502802113be0a3c12082071fbe0f9a010c52f101a11e414c80210371010e13c8982806700240198f930c1e0cfc276811d143900ce004860f00823e6c14c81b906f20d5419f855309da208450e8021048a06d2010c3530cca2b248168abf0df200ca004c0210ace0024307805f0d7a0a6423c85530a6215a43c68eff1cb606e4021837d051e46fc51f82fb00a613dc2a985690f1a3c141ba8fa30f1229ec475861b0cc2059c071825f1ef639442268a17216a27c202fc0210012017c2988305053206e42a982ac80bf14c430784790532010e1ba920f0ffe099c4f540218c1e01044c3852f0aa2483c0d5856912ee0d543c7828f060a0cba004c60f0012010419f824f06ea1e24060802101dd0026251860f067e010414c81b9049e154c2b4878f1e1a010c15e833f0aa615a43c68f0514f623ac02f83750f1e1bec1a2819508ee0bec7a48008836b27ac4f283951349010e3078531008206d42a985690f1a3bfc7828a7b11d6224c78981670cc212442248042801327943ff8009134906d64c3898106a60d8a0d9c04112f227d41ba825a8357010485a8a3100430d4401041a9816607445054199859a27d20bbc36706da27720b1c0d70ce601444f340cf8a6215442b4878d0f1e3bfc37d80cf237e02cc11e8a0a819f25f44748970816f08b407d8429019e02da07fc175025e04c407f80d282b33f647b74157929e123c1604155994e1e3a095c0b30505032e21d812c81530fb47674053874627d2020c04109460a640dc8053037a0aa43c080cb09a6035c0548101026e09646cb8f6b1ca211143a7834313e1) (ReplayFast.packedGroup 6 0x32c8fc41d99f3a0b9c1ef80a9041a045a0dac16902560764332836f0222156c0da86ae83bb18f48f141cb86f2072a0d6c665034d068633281a080133bfc62f800881fb159407e81ac82070cc45704007800e0c84745400783de0c240ee837d047a0bc40398f3b22da0294745832304e218b40038223043a0f7400e8103127e2ec40bf423d8612220a0f8cfa10c0d057e35d804a81a73b7c1f58ed2815308f4054823f1a81012e1bc8393064245dc026815f026607c4025801f0a8217fc8ea82110a2a060421e814701a5012e1bc8393009a04cc0f8815f0642467412a91770132223c0978131030203ec025802701be051c28a85fe84ab0de41c9804d026607c40af832122ee095c12a80b70a8217fc01391d50a2a3ffa12ac257009a0de4099815f07260c8c19080a522ee0efc8ba8181235e08bc12a4257809a0de4099809303f50956137820d025d057e1bc867902be01348ba816283cf162c884404d83ba40e417d81dd03ce013433082550c861aec2bb84e323c5095618481dd06f247ac4cf41e7a2da079c0ee917712e9079e026866103ba0de412a82e9157e038c137832303cd095681c81dd83ba45b40cb41dd82f6070c0268661112606d63e28f0d1e6204120bdc17b009a0de40ee831b090e3de43e8417b9af60c240f7804d22da0de41c78f3b21260c8c3ad91db01f6001e2f1862d043a001c0f0817b212904160018156809b095412b830906f247ac4cf916d04ae0c24082898d0a7a45dc17d8643009a3cc43d98eff1e26186c35d86310aee17c427181b4809b409c026898284ab095c184815283bb04040ee8191027a12920eec37d020239fc17387d0820b09548b6869b003e07742a085ff0aee475428a810509fd077634d81dc84ab095c1848254820b041427d8659052d095e052837d1fee0c8417881ef04ab1aec0a9412186fa0482128c42f1afa35540dd424f86d20dcc08c42459b0a065a11fc23d07d6351a11ec0a908020fa46a140a9880a100c054423b881e180211ac50d207d08c65138a71106e2a32112c2c3051e0c42110d02700360f0a08ac1151d71086e43f9099084108560b287b48423143c742420b8a8228b48de418f952e063a104c7b30f7a3c143698b6123ee40aa0d5c1ab2351081e3bd84b8840b3b7477383ef1dd904ce33c813283f7012c09841f58c8214d434841ab8ef606aa0f4c5610d7617fa0f3c6bb230106d6349869c81e7067407981b483bb19640e78e6a826b0664181819703ba000c0ab8153039a0bec0f381c3043604d47a481bc826b054c0ee81990006055c17d801f0606065c09a81c1039a079c0e1826d0221079e00f800302ae04d40e0853d06d2086c77f81e7037a09ec3b241e786d22d248d48176826b035409a41dd833204ac18181d9815e065a0e9cadd0dee42220a0c417008a0f0a04dc20d0135000e001814083a3000c59341cf80062bda0e6c00317a907260018b8c838f000c3f141c3800626120e0c003136506f600189c68377000c23441b98006119a0dac00315ad069e0018afe834b000c50d41a180062c1a0cec003148d066600189f6832f000c4ec419580062bc20bcc003105505de0018a1e82d3000c4f441578006288a0aac0031405054e001899c829f000c232414b80062c12095c003126d04660018ada8223000c50a41098006295a01ac3750abe073c3e28707112606843308034805f057c01784fe81e30da4323401f8006007a077c4f90ac246f202ec6970d320172057c003015d03b60018110807b00f479840e180ee373a06bc47d10520002067c3671139020e04181cc8193032452086411485032632184de818306940ce840507f23b1a059c003151500962738fcf0049029e66d869e81071d247828c208043000c1574009961e000e00480c100060084053858d0105029e05383530042032400185510a6225d44e98177032e1c340a480b9025a038c475845502ae082c4e787b303d22752053c0210192000c30789da810703b44eb40218042000c0fa40218042000e00180b3019e035c06484e302461514060853101c211bc05387c50e0e020c07784550b1a25ea077c0c10b1a25fa070c0c909c60b5a06bc0b3019e3a2406080031f6e2084076858d031e06ea067c0b301ae032407685311442285c0b480cf2142052459181c6819f03040bb858d130d02ce06b80030166033c27484f109b6075407082f90916190c2398be9135103860b4893319a626ba059c0b30511035e0ca800309d20742001c0c101ae03c400185510a620d2c2b4878d0f1e3c34070810906de0a347d1873d0c36089c2e180ee821325dc076858d13cd000e06b81130aa6030412585310696054c0aa8569029e052c3c6878f000604aa078c0e10182092c06b81130aa214c41a585690f1a1e3c37d839919e642840a7814b00063c3406480f101df3d344c340e1832a035a001ceff1e0a0dd44758a7b1e26224c084800281af035c29880e10a6215442b4878f0df60e6449c80bf09b626d2070c55102f1035e06b8c530181035e2a886110a6215a43ca86c101c2035c0dc40e18a6215442b4878f0df642841cc87950d821d1c1a5892312560da41d18ab3053a08d418e40d786d2207c74689a2818303bc07089c50166270422a89bd0182270c307848b1391030606b80c081df038406081a7094603b449281bd0c1e)) (q (ReplayFast.packedGroup 6 0x57c2bb80250102260468784fb12ea021c115874f0ce63b72028c01f0c1e001c152898706a6260c06186bb017e25d43a7897700a2045c1718980817f14f41a98663003e190c6878f3106321ecc3dc87bb0f7a3bfc36887250da61dfc30d86310c2617c44b8868f017e066a061c01f0c1e001c35d82a5142625fc50b8a9713a62a744cb40338ce63f046fa4007800e05a412181c10006055c1a881770222155402881a5006606f411485110386054c1bd8efd0c32065a019c16902ee21ec3e587090f8e3d5439c801f0066070c0c081d102d63dcc0cb80e7052204ac0618087039612e2003d16d032e000c0ab817702223cfc62f877f037a186c0a9800723f500961a980510b4e0092132c939007624ca12ece1f0952387212dc5d10373110c0dc4259803e264414086131311095e12b8259095a12cc6d742598d9a35fa12bcdb11b6e12ac6c1425592862642128cfb51c5a0714691424d8c5e02a2078c0f1145d092600088950d0a1a0c72941eba20207f20dcc1b903d501e603c84d883733f840dc424780160f0a11ece3d027e394a115c6010dc204ba08ace45039e06ac11e8e62808f011c08a8eb709663af208ac4ab02290346147835b005208ac068837d00b60922121c613003d08fe4cc899b12de3d0c4cf414b9086419c17940f381e6052a012c025231108f68578e508447102c824422188f61202106c0b70001017672b805d1bc508160e781911c75080e29f844684030f7c2f941bb87be06ea0dcc3df037107f61ef83ce83d70f7c1e6403587fa00d20f1c44f006907761fc8034839f0fdc01a41cd880600d20e5c4eb006907161f68034836b0fac01a41b187d200d20d5c3e10069064e20280348323100401a40518a6a01420c4c301174905f61fb825082f70da40d541418b6e05020aac5570535050e30090af015104fe1fa8034823b000c35e40d781ae240a08bc457006904062bc822081ef024c046802680db01b4655900702fd0366117827281a70ec401a400f801e005c05040c1816a04b2044c41d011200d2054c0c1084600d2052c5bd1f99021e1e48034810b11d40434033804206d2018c421015200d2010d177000604041c08487036216340b380d902f600843398105014a034c01984fd022e0f7c01880f712ba04741f18353010a069208ecea11b6e3ab46d28ed2822f13f408b81a90616165c0e78ee481a7040409780a505f645dc06c817b020a16340808673004206441c081b10a2a121c19b8b7501a616ec58a83b309c6077457c40d3806a459c08b85010432034a052d17701b205ec2c681010ce600841c081b1090e0e3c05283230b86072c4ae862d025e026401a850101a747f406940d9823a040406c411d8202047409e801e823b45dc24381670b1a065c0cc8169023a05da06cc12f0b1a121c8bb80030286026409f803522ce03647fe82190a020084339820481b31af40e680d8828745dc0a940d980422f22053c41f013f0f9401a40518c82029a01ac035013e27b2025c4451c9500d60aa804b0a7e1e4401a404b82aa00d48758563003e01448de403592f600d44e7804b19e627fc0aa90271402007c3078a97140900d64bd80d9006a28144ff824d230e46dc4ef40d982aa1ae43a781c5032500d64bd80350e9e09340a18154806b012c0aa8035029229ac06c81438d72281206cc0d902a900d60c9897b02aa3c3c32980351409014627f920d099201444ef404b82aa007c15281550d7625ec37c8f05009625ec496819f13f9012e0aa804b13fa3ebc4de40d9a2ea064a065c307056102de33182f6813f000c5028347013e02dc1c1897b241a277c1958ba513f9027e05b8a0502aa007c1b4803513fe184c165807b0e362e644d489df05f6027c3d98f491f1902de5028a63140102ae5ab8d9116c5027e1c1832b1e3209044de883713f901e628690bc80bb12ac726403180623e740fe80b7084601e42de805c80f300c47ce80b70842032c03c84d1237a007a03cc2e71f3a00c405b84210286032c26684d1084601e40fe8f7701b20ed421c817d02e2027c055836082fb0b9c03c820302fa07ac7ec8d150255050e0c4903d0d7d036601882e700f2050c0f1903d02fa007406c41e3825600c47ce80b7019607f417380791eee0fc42928940828700c409880cb1f3a00c405b842109a207f417380791eee149444682e700f2050c0be801d01be08ac097826b048e0cf205bc0311f3a02dc7bd80a881b304ac06c8940816f3dec0fe82e700f23ddc06580b703c616340da41e3819602dc2b281e3046a135a0f1c1e302ce0bec330820105c21ce43e3836f18ee27f2100c2e713bd02de17380790196078c0b380b70cc208045228cbb14f5080617d82e10e761c2453d897a83fb00c40658f9d05ce01e45ee85ed0bd602a405b856509ae14342b2857102a902de0be814509ae15840aa403181960b9c03c820d03fa44ec05b80310a32146c2b28c5712b240f40a18f752086090c1878311000600742c3820d06f20d545fa833d22ba09a45c48fa1076616ea05bc2e700f2083406581fd028a05f410082e700f205140be80cb08de083489d858703fa3d6c7ce84a70486027c04d80b7078908062c680a283b3196430340cb89263e74065842103b20b9c0c9cb010401032e7ce82e700f208346558c9f03fa06046258193022e1f0c38a841b0006) (ReplayFast.packedGroup 6 0x5561eb83d50b0e091a079c169024d015e76b81931a89009602b80250c0205540798057004a18040aa8e47036a394a0c3cd8b199a362c0ef82f482cb047408d41558c5e046a012c057004a05bc0ba81970b3105160a281cd036235120a2cd49038a3b5202bc3db004b015c0408024824f046c0bb813f022b049c11581151ca207140da8d311cc6424470b80692122385c7148113201618a47334127824e08ac08a8e51038a06d46988e631296183c0a28a1314c6285a0a2c087088a110c5748982824f047c08d8119026a13fa060c527097e05140368165024d005600a8e40809f38c40e78e2a802b073c72f401186be03048ef400d801a00447c0400d8376061c002846f02de04d40aa8527002a0f04027800b001906ee7cf83bd0b320efc2c38325006104060dd8d55187d03e62db8100801b04d40e48155001a07ca032c0650dbd009607c80251c7507ee08f83ff149100261378008807700ec00441e98446002203cc0790011072610180088387369c00440ef81de00220dec1e9001101b60368008817b02f4004415f82be00220d9d1d5001106b610a80088353082c0044101820200220d3c2110011068611a8008833b28f4004406180c200220ccc2a50011065e8de8008832b17fc0044179867600220bbd175001105d6813800882e3197c004416f8ac200220b4c56b0011055e27a8008827f13ec004413789f2002209ac53f001104ae35a8008823f158c004411d8d76002208dc577001104662ba8008822315bc00441098ada0022082c543001103f62a0800881f306c409f8e3881e706c40c88e4881db08ec070c0e1025d00f6331803c81cb431c24982728197177c7bd82c504e5014e02991ba80370024813854100363d7c0a991ba815f2a4c004408b80e2373a023c2f7030219cc023404da0ba07f2013c08b043d00260268105004e00240ce81090fb245ea013c04d004e04141a98c330f8a1c1c0578f1311d60de430d80e304ea089c8d187b304a605a2057c55f0f8a1c1c4759179001203ca026c009015e032c0e1812b009a06f441b8110819706641c18135023e0412059cd350326071475890af1d55009e0cc80af0256041408880090a7a468c2ad8209046e0672008c00b1d1d0026072801100120dec3178678802302cc0138011015e04ac06580ed09ee046c4808171098e05940a98032816704d408e8118804f02bc09580cb01da03f40138009023624040b880f902ea04da013c503002302bc09580cb001206cc076811b120205c407c802702a6055c00882050352394c71d8f81004b06ac7234011804a055c057812b0012032c076890101f206cc08d8171004e054c0ba841d02620f74008800104420682012c1570196002407280250616000c56580b30001055e057812b0012032c07280ed120203e40d9811b02e2009c1a4801e82a701140fd4009804a0bec0044119815e04ac010824f01960414318861b23460eb43d981ad198d0026057812b0042093c08291a3075a1ecc0048118804b0394131800300490396057812b019603940d9815301da046c480817101f203dc09bc2b7003d039607280af0006032c0958021039204da072c0af0256032c082853d004206f40d380e5032902be057819702ae070c08880cb020a29b40b441578006055c0bc80af031e065a0aac155039a06445a74155847a2d2a0a8c5c903761db4100413d9be612b476e4137848a055a065d20d019604d40cc88bd02ed032e9068006807b155c1b48ef9239900ee00f860f003e00ec27c8163007a001c27d80cb143227d44c18a210a6e157c10491868197007c27c803b02c600f427d84f9000e0d0453b80e31fb608fa01ec37f026e04f43c980f902de05d415b403b89f2138c27d800705ee000c0b1803d02a2158c1bf81af02ce099401d89f3143a0da43ab87550cc626bc1b580cb04b100ee0bd803b13f1054600382f70682198c0a889f3143a0e744994151800e0bdc0b1834106ea46a453b87c50f8e3c347aa80970482267c331846b0e3614d40aa89f0807b007c27d84e30c1e128c003815113e6287401e89d482a3128c003846b02a227344fc85f50b490546024815113b509ee8fc90c684f301dc053427782622de4054426f8a7e13ec2478489091a1f72136c8431f8509a6034850484cf13041ea425f9a4a071471c419b8892110c6c640158b0e066c00a8f7e844b0894189423d8326339a114c2291a6e07140c98ebb20fe3afa0e8c1d11a4a073c69541d183260742114cd3703ba3ad20e8c1dd1c7907066a68ee9038a42bc76c41a5a32243dc8b3825e833f067c0d581c51a7d067e6a281dd1d89066e2c483b9085505ae0c98ee08187166405f40359c8a396c01a8d30817f39140d58e508103177c3024057840a08f2019c0331c7a06ac7244033839e06d471c4025826a321a011cfbb0741001e00f860f000e1aec0618025004600cc49c819f0e0e1bec30989b5069e219450e811700ae13ec32d4033803e183c01181d50cc6009406180070d760a948df87cb0e1202043a78181033e00ca040c01f0c1e008c0ea8025237e1f2c38480c3152e067c4934023804a030c00f860f000e057c3098081144227144d883530046279c030899a8103007c0af860f00a2272428889eb00c2267a028c7d9237d0096061801f0c1e001c35d82a51306261c3318051123e))) (q (q (ReplayFast.packedGroup 6 0x184c012806d006608ac302801d0b0e12f401f808d1ef62e7c7c08093006a008410e81e10b82051c15c804f007e01b40468033004a3e048728035000219fc00a4021804a01b400d8109000a00cc115802d0c0a16440c5801d007e02340499087097a149c7bd8b9f05f600bc18585c1060e051c0a48435025a038c00181b30406014c31b802113f222044c340538826080c01280330456055c029863713f1014e012838700a61d2c02c8f0d00c500be012806d003600cc1158157005e0474186406d806a0744019871d025d0116058812c806700d4022803280c7270c8c489c8808b18bc022405389c626bc4d280b31369011601a80be807f00fc022862f00350116022803503910116040803f806a009401f8003000e00cc1ec8fa11332267c3208014807f074401ac01f004a00d4016800502a614840294035800a02ec016c02502de03cc0ef401b8236006c20a8419005a04a46b68e631c8a044c0be402d805a365c22281b2805b006c2078e50803700ac01f801b075206ac016809e803700d4015803f008a006c0898ec51b5a018c222814f0ece3f2409184a309920f442ea8ecc808b078c0d9403f898e045200dc1270c7e13fc0d3801b018500b61d4811b083202fa015c02d005601c48738e810c6100ae05f802d005600d608a816f02ee06542cc402b805600b402280a30b620274866806f006a086403a803f00fa01e4036407d9f4a07dc3d64079805a16c403c821080eb00b405180350432011404e85b120be01e4108806d9dae064476a403f807e3a4c6e98e9f1b663b6c76b806d1d5500fe0da803e80db06c4864403f9dd636ec7528e951baa3ac419685d921ad00d60168045013a01bc051802b006a05dc0a0821c806b00d40168045219a16c401581390236413416081b30422045c6e98ebb0546249a01ac02d008a43342d8802b036600d43d280790712072c17b4035805a0274037821d014500ae016802b0426028a015d12902ee00b487c80451bce028c2d890cd042e084431881b300563aec74f8117059e061c494402d806a00b40368193039e34fc2f8803f00fa13fc2628d511efe417c03a407d82ee0f52036c02d006a064c2f8803f0bd200145af8d51039e34fc03680758cf6353a036c5870b26123432a84ff077a04142189126805b00b46a580351bce007c07e806d00ea01f46a24075805a352c6f3801f00da2d7c00283c70422067c0b7808480db17842ed85df0bba34cc6a68d4501aa0b6c22184b3040900b601a8de700da00b403a80c5822e06ca03ac19f03ba3dec7c090af030a3a7425181771d9a0b6c0e98c051ba100b601a8de7038a1e940628ce31ba600b40d981170c523b642248db31d56133c8418e9f1af2178403a907d0a92083c7498add1d7608e436c8f8714e5031600f80fd0bbe01f6133811880db007c0ee806d007e00d4088807d1d4a1b848c890f71b763bb40e0844904c203140d280e88223340401f800502de12f418b4035828a00d4088816b032207346a5416b828a00d4088816b1a910446857816f02ee044407e8f9e80d701ac13c4125824a05f210ac4cb1ed90846091808705ed0816836905d04d1048e0ef83c7024e048c1024087810e06ca091c01f03be00940798005091202ea024c00302ca25e44c3812313020124012801f01de260a091c0250246007a105c95f01ce0322104c09704ad004e0098c7f17ea253a101c353068a27e20fec27306fa09c4198822d1e660f2a0fcc25d000104f609e8ed483eb180406941b38366047c0fa81f3823203f400f41b383ea007c07e81b3003e183c0f941f781fa06ca0fac12b142e07d45318a1303ee04ac50b41f783ea0da41a381fd1f2e46240fc82fb03ee1ecc4e0920d0a8d07f60ba8a1083f30d1c1b48f97231207dc44b920d12fd07d608e89f083e7284c4bf8051142d07960b781e4801b02a4006803083bf13fc01241ad96f204fc84140df81be41c47c841a3803e00ec0cb414d9ac238c40be8e2a8143028451b413586ea257c2c7896d029a2582021c0431275037633985e30cde0df426140d59dba07146a840b38cca07d2050c4710c6a02f204fced7039e3b12020c041038a064c724406d9a7e064c76540579ece46ea007c00709fd0026307861101b9001e0ab80070002198c4cd4007800e04fc00780a302ae39bc0c2809e800f001c007815705ee04740958921133e2644331825906d5001e0ab80070011010669581b51a4d0026007813f00120c4c43480a30451002609f800f014600241888fb50451002600f8009091e1234147804110e60b0a020c00f027e028c18f8041007f015c01f81c51a9501060ab813f00fa06148b3843e807f06d402b400982ae003c247848d027e028c2db85fb1d06178401f8f891d1e0104004806c808304d418882250346210c08f8118807f04fc00780a30c2600fc020806d90d208a201fc13f0b6e17ec2ed8613129e003c24685e1091e028c0ab831306522e24138827d0165003e09f815703e607f400f80f3025a03540028029064e077c097803f001e01b40d680a1024e00cc10481630c5a39bc0fc8203018d082670e81ab1c3507f6014813f03e6049c0fe812905fe054c102c62f0065080e7c6898883fb04fc002801f01e604c419381f3027e07220f9c13f02ae08aa0efc11d024d072612f81ab03ba349a0d8c6d50659) (ReplayFast.packedGroup 6 0x6cc007816f023e1454009815912ae070c205811b0c560032009c0050016001c00880910366142c28a800f02e6026c0b782f7023e046c095862b0026035c006867305ca2e1c086401382de142c28a833303d23dac24b8593056a06da008c00b001e05bc00881f4801f0014005816f023e05a409f826d0055002e007800b02d204fc015400b8016004a00ac00502de02da009c00502de0832005c01302de146c28c85170a1614543398031042a17a400b800b20de005405e4013800a003c0b782f70026245406b800502de004c08f8f671fb219cc0508015800e0c1c0ad401382de004c00381b30bf2464408d862d0019004e002800f02de0bdc08f80130622083c2fb85f9010e0f5409e81610411004e002800f02de0bdc002816f023e001c2fb85f902760f54104400f800a047c0b7800f030100260028932800f001c08e80150026002200ac007023a1d3c003801f0c1e06644b7898d133e1fbc0c7401386f204ca003c01f0c26001c009400f85d60832006c19b0096364a003c0070076067400f4007800a001c0518009001e00c400681e5032d003e00280070236068405180090c5a032c044907d0bba1784057800f023e05e40cb81ba801f001400481fd0029001e00280a30012003c003801b003207240208f6720fa1894066401b800a001c00780a3241a0c441284007801e05bc00484c70bde001400784c7030a3dec12180070146002400d906700ee34540908042803700147c0815d00ae074200cc04101f2072200ac0050029004e00981b312de26440418988802b0c447da8046801300240198015003e067400440159322004c0038255131626641b2853717323bd44cf86111311004e00289208013001408680150032004c3d0837701d600245ca4013800a005400c8013021a001408e8007003631645ca8c9b0c26042a00dc00501d61d3c07a4019802a06f400f4015800a005408680971b1100560028a250366031c04b8ae90c3e250c4924013803e046c0cb812b02de00140ea899f00a225ba008c2d9000b001400880591cba004c02f8e488027004c00880250031004e0088005004a00fc0978d2d1a56245402f8d268023001401f8629005a34aa002c5f1003600440168004802304c400e80a6800b004400d80150496009401a80050226026404a8027025208bc010802900be358c3b48dff20024694009823301a209ac0c08e0f00ca3772014c005004e008420a8095002a04a404c80110036092c01280350226392c6b387691c0a40048d280d1030201bc4cd40278022006c0d9819b1c96071c6c94021803617c4008812900aa017c71f81251acd006e01280210035006619980188043022c070401b804a124c2f88015007e0014139807701f603fc000801b02a6101c20580d904ee34a40228d1f01b6347403180271b99006e0128493002a09cc07f800101ca171c01f80050226006468f8d2d1a4a16a410081510f3210b4087804f0072347200cc015004a124c13980ff0002038c01a80050036026420781290352057c0d9812b009209ec2ae8f031f6a008c15d4011802a009401f80050226348404780110666124c2088dcf1c3638840108272802300fc690801b003200fc690801b0c5638742e680111bb2019c00281130372388a010c12900d90046002803f1a42025404780990036303c00a8025005200d4089818102fe0df414a805b1bf2008409f8169021202940608e1b002210b40804021806a00940c082c71c3a005412580051c3e008470c82e705d638340fc80690bb201340f64021807e348400d868d00310056010801b0c5e00140108099002a009401a8113005e01ac2058037030601c47168ddb00ce096a038c005004200bc0358415081606cc221818c80d70084089803700d604a470d8e2100db05f46af406b8042001404c8015011e006c0128035022600dc0948183029a01ac2498f6d05ea04747da406b804200dc094802f00aa017e22181b280ab358c72481251c7100de0178037033606ca01bc0050042026400a808f004a103c7b68248805f008401680250226388c72e802f1c7e05f46b381291b26071c58b8e4b0926384a017c0050042026400a802d1c661054557402d8c56006a010c03f000a044c0978131006e01dc02a8d2704b634b4314801d00d5005601780030042046c3158021062201c409680b9002a0bec01681ff09c100b609680b9006a009408d806d132e1554163802d006e000411880f10c5e017c0eb8107095211246c6405f804a0ccc2498e11095a017a038c035004a0bec010806d132e1554071823100460122037cde109563952036ca79151e2a9c5158345019d00de01a812f006e04c2016c03f000a0154047812f1a52011410d80771a3a347c69384ab005900fe02c807f0262008401f80a880c70df40b64059800a014e317803b0235013e0988045035a001409b812f015a00d40ed804f01da18a4053404f806a06041be88431e96037a022c131023601140ba8b7904990116097813100e60014904803f8876007a01ac01f00420672019c199003d00be002803b02c900b62ec81ea804b0014077801e804300ec002401d835a00c200acc3d14f90016036801b000a0094084803f011a024c019802d0456181425e90870a4e005407b80b500890056012806d003600cc302859104560014084802d0316)) (q (ReplayFast.packedGroup 4 0x2492001c001000a0024006800302f2055c0ea8051123d0026002800700c224ac0008005000648341bf81af02ce0754007817b0011003e0008005000648340ea837f035e059c0bc817109c6084410391d2801b0014001893880170004005811d03e5002e0058345031206ca005c005125600040d180c4800300140b782f702de06fc0008061000d0006002816f05ee002c000800703660034073892b001e474c3e58709000a0dd465b80ab1251003e002800d023e025a006c001002a32ec002800106ea05bc5b182f680030014005816f05ee047c33180010ce6003c009800d00220d1401e827f12e5004e002800702de19cc08f90db01ba130c31c81ef05de05642ce814b17290046002800f02de0bdc331811f000219cc005800d021a0fcc0fd8d92801b0014003816f023e47ec1cf81590205002e006803b0015003e002811f123d002e006800b0236003c0958053002217a40f84011800a0034029811f023604ac003800f00160bec0b782f70556431c199834102c60c1c62c8005026a24aa007c005023e046c006800b05f605bc17b854b000e06cc095800f01ae19cc0f38f61060e0174064820b0046120a007c11b0256001c2fc816f023e0604175830703b100360b7800b09fe046c006862f01a500360b781550285002e00280110016) (ReplayFast.packedGroup 1 0x103460314002800b125200140038061125600140018009001a24cc48f807b230e0bec3d988971e92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29251 : (runProg 6 (evenMask 217) (s29251,get4 s29251 0) p29251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h20 h40 h60 h63 h64 h76 h78 h80 h88 h103 h104 h118 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29251 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4074 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R (R Z5015 u12 12) u76 76),Z985,Z985⟩,⟨(R u40 Z1835 40),Z6280,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2719 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R Z4338 u103 103),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1215,(R (R Z5344 u20 20) u103 103),Z1215,Z1215⟩,⟨Z2156,(R Z6456 u88 88),Z2156,Z2156⟩,⟨(R u60 Z3060 60),Z7516,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z334,(R Z4628 u103 103),Z334,Z334⟩,⟨(R u60 Z1420 60),Z5666,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6670 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3456⟩,⟨⟨(R Z561 u76 76),(R (R Z4930 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1593 93),Z6066,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),Z7061,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4093 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1039,(R (R Z5045 u12 12) u76 76),Z1039,Z1039⟩,⟨(R Z1869 u104 104),(R (R Z6326 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2810 u56 56),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z191 u76 76),Z4414,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1316,(R Z5383 u20 20),Z1316,Z1316⟩,⟨Z2188,Z6500,Z2188,Z2188⟩,⟨(R (R (R Z3182 u54 54) u61 61) u64 64),Z7616,(R (R (R Z3182 u54 54) u61 61) u64 64),(R (R (R Z3182 u54 54) u61 61) u64 64)⟩⟩,⟨⟨Z365,(R (R (R Z4735 u12 12) u20 20) u76 76),Z365,Z365⟩,⟨(R u93 Z1485 93),(R Z5826 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3506⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4952 u12 12) u76 76),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z7089,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4215,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u118 Z1128 118),Z5240,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u40 Z1981 40),Z6368,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u60 Z2958 60),(R (R Z7450 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z262 14),Z4518,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1357,(R Z5465 u103 103),Z1357,Z1357⟩,⟨Z2220,Z6556,Z2220,Z2220⟩,⟨Z3318,(R Z7732 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z440 65),(R Z4784 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1501 29),Z5988,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6849,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3594⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z6164,Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4280 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z5305,Z1167,Z1167⟩,⟨(R u40 Z2048 40),Z6412,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2999,(R (R Z7477 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z299 u78 78),Z4567,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1384,Z5554,Z1384,Z1384⟩,⟨Z2241,Z6596,Z2241,Z2241⟩,⟨Z3359,(R Z7822 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z509 u76 76),Z4836,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3645⟩,⟨⟨Z934,(R (R Z4993 u12 12) u76 76),Z934,Z934⟩,⟨(R u40 Z1819 40),Z6224,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2605 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4079 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(R (R Z5022 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1847,(R (R Z6298 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u120 (R u118 Z2771 118) 120),(R (R Z7409 u16 16) u80 80),(R u120 (R u118 Z2771 118) 120),(R u120 (R u118 Z2771 118) 120)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4352,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5357 u20 20),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2164,(R Z6468 u88 88),Z2164,Z2164⟩,⟨(R u60 Z3067 60),Z7528,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4644 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1444,Z5693,Z1444,Z1444⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6696,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4937 u12 12) u20 20) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6078,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3741⟩⟩,⟨⟨⟨Z35,(R (R Z4100 u12 12) u76 76),Z35,Z35⟩,⟨(R u29 Z1044 29),(R Z5198 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R (R Z6340 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R u118 Z2867 118) 120),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u120 (R u118 Z2867 118) 120),(R u120 (R u118 Z2867 118) 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4442,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5395 u20 20) u103 103),Z1327,Z1327⟩,⟨Z2197,Z6520,Z2197,Z2197⟩,⟨Z3207,(R (R Z7642 u64 64) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z380,(R (R Z4739 u12 12) u76 76),Z380,Z380⟩,⟨(R u93 Z1489 93),Z5954,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R (R Z6786 u16 16) u80 80),Z2329,Z2329⟩,Z3540⟩,⟨⟨Z768,(R (R Z4956 u12 12) u76 76),Z768,Z768⟩,⟨Z1712,Z6120,Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R Z7106 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4223 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),(R Z5260 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1987 40),Z6380,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2978,(R (R Z7455 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z267 14),Z4527,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1362,Z5476,Z1362,Z1362⟩,⟨Z2225,Z6564,Z2225,Z2225⟩,⟨Z3323,(R Z7753 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z459,(R Z4790 u20 20),Z459,Z459⟩,⟨(R u29 Z1505 29),Z5996,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),(R Z6868 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3614⟩,⟨⟨(R Z904 u20 20),(R (R Z4977 u12 12) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1770,Z6182,Z1770,Z1770⟩,⟨(R u49 Z2576 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4288 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R Z5318 u20 20),Z1186,Z1186⟩,⟨(R (R u40 Z2056 40) u56 56),Z6424,(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u63 Z3018 63),(R (R Z7486 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z310,(R Z4590 u103 103),Z310,Z310⟩,⟨Z1395,Z5579,Z1395,Z1395⟩,⟨(R u60 Z2248 60),Z6632,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3382,(R Z7839 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z524,Z4862,Z524,Z524⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z6042 u16 16) u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6943 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3690⟩,⟨⟨(R Z959 u20 20),(R (R Z4997 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u40 Z1823 40),Z6238,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2615 113),(R Z7308 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4054 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4084 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1025,Z1025⟩,⟨Z1854,(R (R Z6306 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u120 (R u118 Z2775 118) 120),(R (R Z7416 u16 16) u80 80),(R u120 (R u118 Z2775 118) 120),(R u120 (R u118 Z2775 118) 120)⟩⟩,⟨⟨Z177,Z4378,Z177,Z177⟩,⟨(R u93 Z1286 93),(R Z5368 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R Z6480 u88 88),Z2178,Z2178⟩,⟨(R (R u60 Z3075 60) u64 64),Z7537,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4667,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5730 u103 103),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2316 109),(R Z6708 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3493⟩,⟨⟨(R u14 Z689 14),(R (R (R Z4941 u12 12) u20 20) u76 76),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z1654 u88 88),Z6090,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4113 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,Z5211,Z1091,Z1091⟩,⟨(R u118 Z1956 118),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z7438 u16 16) u80 80),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4470,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,(R Z5423 u103 103),Z1347,Z1347⟩,⟨Z2205,(R Z6532 u64 64),Z2205,Z2205⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7677 u64 64) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z4743 u12 12) u76 76) u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1493 93),Z5968,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3547⟩,⟨⟨(R Z774 u80 80),(R (R Z4960 u12 12) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1736,Z6134,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z7143,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1152,Z5271,Z1152,Z1152⟩,⟨(R u40 Z2032 40),Z6392,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2990,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z285,Z4546,Z285,Z285⟩,⟨Z1369,Z5521,Z1369,Z1369⟩,⟨Z2233,Z6576,Z2233,Z2233⟩,⟨Z3333,Z7778,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z477 14),Z4804,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1509 29),Z6008,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6883 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3620⟩,⟨⟨Z908,(R (R Z4982 u12 12) u76 76),Z908,Z908⟩,⟨Z1791,Z6194,Z1791,Z1791⟩,⟨(R u49 Z2587 49),(R Z7256 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4308 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),(R Z5329 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z6436,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7497,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z318,Z4604,Z318,Z318⟩,⟨Z1408,Z5603,Z1408,Z1408⟩,⟨(R u60 Z2259 60),Z6648,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3413⟩,⟨⟨Z551,(R (R Z4922 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1567 29),Z6050,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6950,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3707⟩,⟨⟨Z968,(R (R (R Z5004 u12 12) u76 76) u103 103),Z968,Z968⟩,⟨Z1827,(R Z6248 u88 88),Z1827,Z1827⟩,⟨Z2628,Z7351,Z2628,Z2628⟩,(R (R (R Z4058 u12 12) u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4088 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1035,(R (R Z5036 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1864,(R (R Z6314 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u118 Z2785 118),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z186,Z4388,Z186,Z186⟩,⟨Z1307,(R Z5376 u20 20),Z1307,Z1307⟩,⟨Z2184,(R Z6488 u88 88),Z2184,Z2184⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7581,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u40 Z357 40),Z4687,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1474 29),(R Z5762 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3500⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (R Z4945 u12 12) u20 20) u76 76),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6098 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z7082,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4190 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,Z5220,Z1107,Z1107⟩,⟨Z1968,(R Z6356 u88 88),Z1968,Z1968⟩,⟨(R u113 Z2934 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z247,Z4492,Z247,Z247⟩,⟨Z1353,Z5449,Z1353,Z1353⟩,⟨Z2214,Z6544,Z2214,Z2214⟩,⟨Z3306,Z7703,Z3306,Z3306⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4749 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1497 93),Z5978,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6839,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4967 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z6154,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z7157 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4258 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,Z5292,Z1160,Z1160⟩,⟨(R u40 Z2039 40),(R Z6402 u88 88),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2995 u124 124),(R (R Z7472 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z295 u78 78),Z4556,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1378,(R Z5534 u103 103),Z1378,Z1378⟩,⟨Z2237,Z6588,Z2237,Z2237⟩,⟨Z3352,(R Z7793 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z505,Z4817,Z505,Z505⟩,⟨(R u93 Z1530 93),Z6020,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),(R Z6920 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3639⟩,⟨⟨Z924,(R (R Z4986 u12 12) u76 76),Z924,Z924⟩,⟨(R Z1814 u103 103),Z6210,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4330,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,(R Z5334 u20 20),Z1200,Z1200⟩,⟨Z2136,Z6444,Z2136,Z2136⟩,⟨(R Z3051 u127 127),(R Z7509 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z328,(R Z4623 u103 103),Z328,Z328⟩,⟨Z1412,Z5645,Z1412,Z1412⟩,⟨Z2273,Z6662,Z2273,Z2273⟩,Z3451⟩,⟨⟨Z557,(R (R Z4926 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1581 93),Z6058,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7008 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3719⟩,⟨⟨Z979,(R (R Z5010 u12 12) u76 76),Z979,Z979⟩,⟨(R u40 Z1831 40),Z6258,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u120 Z2673 120),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,(R (R Z4065 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4075 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,(R (R Z5016 u12 12) u76 76),Z986,Z986⟩,⟨(R u40 Z1836 40),Z6288,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u120 (R u118 Z2762 118) 120),(R (R Z7405 u16 16) u80 80),(R u120 (R u118 Z2762 118) 120),(R u120 (R u118 Z2762 118) 120)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4340 u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5350 u20 20),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2157,(R Z6458 u88 88),Z2157,Z2157⟩,⟨(R u60 Z3061 60),Z7522,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z340,(R Z4632 u103 103),Z340,Z340⟩,⟨(R u60 Z1426 60),Z5675,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6690,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3458⟩,⟨⟨(R Z562 u76 76),(R (R Z4931 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1606,Z6068,Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z7066,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4094 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),(R (R Z5049 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1870 u104 104),(R (R Z6328 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2817 120),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z192 u76 76),Z4422,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1321,(R Z5384 u20 20),Z1321,Z1321⟩,⟨Z2189,Z6508,Z2189,Z2189⟩,⟨(R (R Z3183 u54 54) u61 61),(R Z7617 u64 64),(R (R Z3183 u54 54) u61 61),(R (R Z3183 u54 54) u61 61)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4736 u12 12) u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u93 Z1486 93),(R Z5830 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3527⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4953 u12 12) u76 76),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6112 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z7091,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4216,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u118 Z1139 118),Z5245,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u40 Z1983 40),Z6374,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u60 Z2959 60),(R (R Z7451 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z263,Z4519,Z263,Z263⟩,⟨Z1358,Z5466,Z1358,Z1358⟩,⟨Z2222,Z6558,Z2222,Z2222⟩,⟨Z3319,Z7739,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z446 65),(R Z4785 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),Z5990,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6850,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4972 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,(R Z6166 u64 64),Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4282 u20 20) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1169,(R Z5313 u20 20),Z1169,Z1169⟩,⟨(R (R u40 Z2053 40) u56 56),Z6414,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z300,Z4568,Z300,Z300⟩,⟨Z1385,(R Z5560 u103 103),Z1385,Z1385⟩,⟨Z2242,(R Z6598 u64 64),Z2242,Z2242⟩,⟨Z3366,(R Z7829 u64 64),Z3366,Z3366⟩⟩,⟨⟨(R Z510 u78 78),Z4839,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1554 29),Z6034,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3649⟩,⟨⟨Z936,(R (R (R Z4994 u12 12) u76 76) u103 103),Z936,Z936⟩,⟨Z1820,Z6228,Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4080 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,(R (R Z5023 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1848,(R (R Z6300 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u120 (R u118 Z2772 118) 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u120 (R u118 Z2772 118) 120),(R u120 (R u118 Z2772 118) 120)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4362,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1254,(R Z5358 u20 20),Z1254,Z1254⟩,⟨Z2171,(R Z6470 u88 88),Z2171,Z2171⟩,⟨(R u60 Z3068 60),Z7529,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z349 u103 103),Z4651,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1450,Z5696,Z1450,Z1450⟩,⟨(R u109 Z2313 109),(R Z6698 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3488⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4938 u12 12) u20 20) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1639,Z6080,Z1639,Z1639⟩,⟨(R u113 Z2508 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4101 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R Z5202 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),(R (R Z6342 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 (R u118 Z2868 118) 120),(R (R Z7434 u16 16) u80 80),(R u120 (R u118 Z2868 118) 120),(R u120 (R u118 Z2868 118) 120)⟩⟩,⟨⟨(R Z218 u13 13),Z4446,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1335,(R Z5403 u20 20),Z1335,Z1335⟩,⟨Z2198,Z6522,Z2198,Z2198⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7659 u64 64) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4740 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1490 93),Z5956,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3542⟩,⟨⟨(R Z771 u80 80),(R (R Z4957 u12 12) u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1723,(R Z6122 u88 88),Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4227,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z5262,Z1148,Z1148⟩,⟨Z1993,Z6386,Z1993,Z1993⟩,⟨Z2979,(R (R Z7457 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z270,Z4531,Z270,Z270⟩,⟨Z1363,(R Z5483 u103 103),Z1363,Z1363⟩,⟨Z2229,(R Z6566 u64 64),Z2229,Z2229⟩,⟨Z3327,(R Z7758 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4791 u20 20) u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6002,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2382,(R Z6873 u64 64),Z2382,Z2382⟩,Z3615⟩,⟨⟨(R Z905 u20 20),(R (R Z4979 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1787,Z6184,Z1787,Z1787⟩,⟨(R u49 Z2577 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4290 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,(R (R Z5319 u20 20) u103 103),Z1191,Z1191⟩,⟨(R u45 Z2084 45),Z6426,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3041,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z314,(R Z4592 u103 103),Z314,Z314⟩,⟨Z1396,Z5588,Z1396,Z1396⟩,⟨(R u60 Z2250 60),Z6638,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3384,(R Z7841 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z531,(R Z4868 u103 103),Z531,Z531⟩,⟨(R u29 Z1564 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2467,(R (R Z6944 u16 16) u80 80),Z2467,Z2467⟩,Z3691⟩,⟨⟨(R Z960 u20 20),(R (R Z5000 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u40 Z1824 40),Z6242,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2616 113),Z7310,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4085 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1029,Z1029⟩,⟨Z1858,(R (R Z6308 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u120 (R u118 Z2776 118) 120),(R (R Z7419 u16 16) u80 80),(R u120 (R u118 Z2776 118) 120),(R u120 (R u118 Z2776 118) 120)⟩⟩,⟨⟨Z179,Z4382,Z179,Z179⟩,⟨(R u93 Z1287 93),(R Z5373 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2180,(R Z6482 u88 88),Z2180,Z2180⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7538 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z353,Z4668,Z353,Z353⟩,⟨(R (R Z1465 u76 76) u124 124),Z5736,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),(R Z6710 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3495⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R Z4942 u12 12) u20 20) u76 76),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6092,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4114 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R Z5214 u103 103),Z1095,Z1095⟩,⟨Z1957,Z6350,Z1957,Z1957⟩,⟨(R u49 Z2907 49),(R (R Z7440 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4476,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,Z5426,Z1348,Z1348⟩,⟨Z2209,Z6534,Z2209,Z2209⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7684 u64 64) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z406,(R (R Z4744 u12 12) u76 76),Z406,Z406⟩,⟨(R u93 Z1494 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R Z6817 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3550⟩,⟨⟨Z776,(R (R Z4961 u12 12) u76 76),Z776,Z776⟩,⟨Z1749,Z6136,Z1749,Z1749⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7144 u64 64),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3873⟩⟩,⟨⟨⟨Z87,Z4248,Z87,Z87⟩,⟨Z1154,(R Z5277 u103 103),Z1154,Z1154⟩,⟨(R u40 Z2034 40),Z6394,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2991,(R (R Z7468 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z286,Z4547,Z286,Z286⟩,⟨Z1370,(R Z5524 u103 103),Z1370,Z1370⟩,⟨Z2234,Z6578,Z2234,Z2234⟩,⟨Z3337,Z7780,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z478 14),(R Z4805 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6014,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2386 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3632⟩,⟨⟨Z920,(R (R (R Z4983 u12 12) u76 76) u103 103),Z920,Z920⟩,⟨Z1799,Z6196,Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R Z7264 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4314,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),(R Z5330 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z6438,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7500 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z320,Z4614,Z320,Z320⟩,⟨Z1409,Z5606,Z1409,Z1409⟩,⟨(R Z2264 u12 12),(R Z6650 u64 64),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3417⟩,⟨⟨Z554,(R (R Z4923 u12 12) u76 76),Z554,Z554⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6052,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2484 u80 80),(R Z6959 u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3710⟩,⟨⟨Z969,(R (R Z5005 u12 12) u76 76),Z969,Z969⟩,⟨Z1828,Z6252,Z1828,Z1828⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7369 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,(R (R (R Z4060 u12 12) u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4089 u12 12) u76 76) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),(R (R Z5037 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1865 u104 104),(R (R Z6316 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z188 u76 76),(R Z4390 u103 103),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1309,(R Z5377 u20 20),Z1309,Z1309⟩,⟨Z2185,Z6494,Z2185,Z2185⟩,⟨Z3158,Z7586,Z3158,Z3158⟩⟩,⟨⟨Z359,Z4688,Z359,Z359⟩,⟨(R u29 Z1477 29),(R Z5766 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6741,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3501⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R (R Z4946 u12 12) u20 20) u76 76),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6100 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z7084,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4202,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1116,Z5224,Z1116,Z1116⟩,⟨(R u118 Z1969 118),Z6360,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2942,(R (R Z7446 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u14 Z255 14),Z4494,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1354,Z5459,Z1354,Z1354⟩,⟨Z2215,Z6546,Z2215,Z2215⟩,⟨(R u120 Z3310 120),(R Z7704 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4768 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1498 93),Z5980,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6841,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4968 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z6156,Z1756,Z1756⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7162 u64 64),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4262 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,Z5293,Z1161,Z1161⟩,⟨(R u40 Z2041 40),(R Z6404 u88 88),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2996 u124 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z296,(R Z4558 u103 103),Z296,Z296⟩,⟨Z1380,Z5537,Z1380,Z1380⟩,⟨Z2238,Z6590,Z2238,Z2238⟩,⟨Z3353,(R Z7795 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4818 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1531 93),Z6022,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6932 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3641⟩,⟨⟨Z926,(R (R Z4989 u12 12) u76 76),Z926,Z926⟩,⟨Z1815,Z6212,Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4332,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1203,(R Z5335 u20 20),Z1203,Z1203⟩,⟨Z2150,(R Z6446 u64 64),Z2150,Z2150⟩,⟨(R u60 Z3054 60),(R Z7510 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z329,(R Z4624 u103 103),Z329,Z329⟩,⟨Z1413,Z5653,Z1413,Z1413⟩,⟨Z2279,Z6664,Z2279,Z2279⟩,Z3452⟩,⟨⟨Z558,(R (R Z4927 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1582 93),Z6060,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z7039,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3722⟩,⟨⟨Z980,(R (R Z5012 u12 12) u76 76),Z980,Z980⟩,⟨Z1832,Z6260,Z1832,Z1832⟩,⟨(R Z2678 u124 124),(R (R Z7400 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(R (R Z4066 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4077 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,(R (R Z5019 u12 12) u76 76),Z988,Z988⟩,⟨(R u40 Z1837 40),(R (R Z6294 u16 16) u80 80),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u120 (R u118 Z2763 118) 120),(R (R Z7407 u16 16) u80 80),(R u120 (R u118 Z2763 118) 120),(R u120 (R u118 Z2763 118) 120)⟩⟩,⟨⟨(R Z164 u20 20),Z4343,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5353 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2159,(R Z6460 u88 88),Z2159,Z2159⟩,⟨(R u60 Z3062 60),Z7524,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z343,(R Z4642 u103 103),Z343,Z343⟩,⟨Z1440,(R Z5682 u103 103),Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6692,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3460⟩,⟨⟨(R Z563 u76 76),(R (R Z4932 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1627 u16 16),Z6074,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4095 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u88 88),(R Z5194 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1871,(R (R Z6334 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u120 Z2820 120),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z193 u76 76),Z4426,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1322,(R Z5388 u20 20),Z1322,Z1322⟩,⟨Z2191,Z6512,Z2191,Z2191⟩,⟨(R u118 Z3195 118),(R Z7622 u64 64),(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z4737 u12 12) u76 76),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u93 Z1487 93),Z5841,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3531⟩,⟨⟨(R Z750 u13 13),(R (R Z4954 u12 12) u76 76),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z7092,Z2522,Z2522⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4218,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u118 Z1140 118),Z5248,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u40 Z1984 40),Z6376,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u60 Z2962 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4522 u103 103),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1359,(R Z5473 u103 103),Z1359,Z1359⟩,⟨Z2223,Z6560,Z2223,Z2223⟩,⟨Z3320,(R Z7740 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z447 65),(R Z4787 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5992,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2360 109),(R Z6855 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4973 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z6178,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4284 u20 20) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,(R Z5316 u20 20),Z1172,Z1172⟩,⟨(R (R u40 Z2054 40) u56 56),Z6416,(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7484 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z308,Z4583,Z308,Z308⟩,⟨Z1393,(R Z5561 u103 103),Z1393,Z1393⟩,⟨Z2243,(R Z6600 u64 64),Z2243,Z2243⟩,⟨Z3373,Z7830,Z3373,Z3373⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4859,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1555 29),Z6036,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3651⟩,⟨⟨(R Z957 u20 20),(R (R Z4995 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1821,(R Z6230 u64 64),Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4081 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z5024 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1852,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1852,Z1852⟩,⟨(R u120 (R u118 Z2773 118) 120),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u120 (R u118 Z2773 118) 120),(R u120 (R u118 Z2773 118) 120)⟩⟩,⟨⟨Z173,Z4364,Z173,Z173⟩,⟨(R u29 Z1255 29),(R (R Z5365 u20 20) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2176,(R Z6472 u88 88),Z2176,Z2176⟩,⟨(R u60 Z3072 60),Z7532,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z350 u103 103),Z4656,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5700,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),Z6704,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3489⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4939 u12 12) u20 20) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1645,Z6086,Z1645,Z1645⟩,⟨(R u113 Z2509 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4103 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R Z5203 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R (R Z6344 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u120 Z2871 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4450,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,(R Z5410 u20 20),Z1336,Z1336⟩,⟨Z2199,Z6524,Z2199,Z2199⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7671 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4741 u12 12) u76 76),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1491 93),Z5958,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3545⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4958 u12 12) u76 76) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1734,Z6128,Z1734,Z1734⟩,⟨(R u49 Z2530 49),(R Z7136 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4231,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1149,Z5263,Z1149,Z1149⟩,⟨Z1996,Z6388,Z1996,Z1996⟩,⟨Z2982,(R (R Z7458 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z276,Z4534,Z276,Z276⟩,⟨Z1365,Z5497,Z1365,Z1365⟩,⟨Z2230,(R Z6568 u64 64),Z2230,Z2230⟩,⟨Z3328,(R Z7768 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z466 14),Z4799,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1507 29),Z6004,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),(R Z6880 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3618⟩,⟨⟨(R Z906 u20 20),(R (R Z4980 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1788,(R Z6188 u88 88),Z1788,Z1788⟩,⟨(R u49 Z2578 49),(R Z7203 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4294 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,(R Z5322 u20 20),Z1193,Z1193⟩,⟨Z2107,Z6428,Z2107,Z2107⟩,⟨Z3045,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z315,Z4595,Z315,Z315⟩,⟨Z1406,Z5598,Z1406,Z1406⟩,⟨(R u60 Z2254 60),Z6640,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3385,(R Z7842 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z536 u12 12),Z4887,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1565 29),Z6046,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2473,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2473,Z2473⟩,Z3694⟩,⟨⟨Z962,(R (R Z5002 u12 12) u76 76),Z962,Z962⟩,⟨(R u40 Z1825 40),Z6244,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2617 113),Z7344,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4086 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1030,Z1030⟩,⟨Z1859,(R (R Z6310 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u118 Z2778 118),(R (R Z7421 u16 16) u80 80),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z180,Z4384,Z180,Z180⟩,⟨(R u93 Z1292 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2182,(R Z6484 u88 88),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7556 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z354,Z4676,Z354,Z354⟩,⟨(R u29 Z1468 29),Z5745,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3496⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z4943 u12 12) u20 20) u76 76),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6094,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4115 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,Z5216,Z1098,Z1098⟩,⟨(R u118 Z1960 118),Z6352,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2921 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4482 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,Z5429,Z1349,Z1349⟩,⟨Z2210,Z6536,Z2210,Z2210⟩,⟨(R u120 Z3304 120),(R Z7696 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4745 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5974,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3572⟩,⟨⟨Z830,(R (R Z4964 u12 12) u76 76),Z830,Z830⟩,⟨Z1751,Z6142,Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z7154,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3874⟩⟩,⟨⟨⟨Z88,(R Z4254 u20 20),Z88,Z88⟩,⟨Z1155,(R Z5286 u103 103),Z1155,Z1155⟩,⟨(R u40 Z2035 40),Z6396,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2993 u124 124),(R (R Z7470 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z289,Z4553,Z289,Z289⟩,⟨Z1374,Z5526,Z1374,Z1374⟩,⟨Z2235,Z6580,Z2235,Z2235⟩,⟨Z3339,(R Z7781 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z483 u12 12),Z4811,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1527 93),Z6016,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),Z6887,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3633⟩,⟨⟨Z921,(R (R Z4984 u12 12) u76 76),Z921,Z921⟩,⟨(R Z1812 u103 103),Z6198,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R Z7282 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),(R Z5331 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z6440,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3049 u124 124),(R Z7502 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z321,Z4615,Z321,Z321⟩,⟨Z1410,Z5608,Z1410,Z1410⟩,⟨Z2269,Z6658,Z2269,Z2269⟩,Z3424⟩,⟨⟨Z555,(R (R Z4924 u12 12) u76 76),Z555,Z555⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6054 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6980 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3716⟩,⟨⟨Z971,(R (R Z5006 u12 12) u76 76),Z971,Z971⟩,⟨(R u40 Z1829 40),Z6254,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u120 Z2660 120),(R Z7397 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R (R Z4061 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u88 88),(R (R Z5040 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z6322 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2801 63),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4392 u103 103),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1310,(R Z5380 u20 20),Z1310,Z1310⟩,⟨Z2186,Z6496,Z2186,Z2186⟩,⟨(R (R (R Z3179 u54 54) u61 61) u64 64),(R Z7596 u64 64),(R (R (R Z3179 u54 54) u61 61) u64 64),(R (R (R Z3179 u54 54) u61 61) u64 64)⟩⟩,⟨⟨(R u40 Z360 40),Z4702,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5797,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2322 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3503⟩,⟨⟨Z724,(R (R (R Z4947 u12 12) u20 20) u76 76),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6106,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z7085,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4210,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1119 u54 54),(R Z5227 u103 103),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z1972 u104 104),Z6362,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2946,(R (R Z7447 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z256 14),Z4506,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1355,Z5462,Z1355,Z1355⟩,⟨Z2217,Z6548,Z2217,Z2217⟩,⟨(R (R Z3313 u124 124) u127 127),Z7716,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z429 u13 13),Z4769,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1499 93),(R Z5984 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6842,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4969 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1759,Z6158,Z1759,Z1759⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7172 u64 64),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4266 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1164,Z5296,Z1164,Z1164⟩,⟨(R u40 Z2043 40),Z6408,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2997,(R (R Z7475 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R Z297 u78 78),(R Z4560 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1382,Z5542,Z1382,Z1382⟩,⟨Z2239,Z6592,Z2239,Z2239⟩,⟨Z3355,(R Z7796 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4820,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1533 93),Z6024,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2397 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3642⟩,⟨⟨Z932,(R (R Z4991 u12 12) u76 76),Z932,Z932⟩,⟨(R Z1817 u103 103),Z6218,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4334,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1204,(R Z5338 u20 20),Z1204,Z1204⟩,⟨Z2151,(R Z6452 u88 88),Z2151,Z2151⟩,⟨(R u60 Z3055 60),Z7512,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z331,(R Z4626 u103 103),Z331,Z331⟩,⟨Z1414,Z5657,Z1414,Z1414⟩,⟨(R (R Z2291 u76 76) u124 124),Z6666,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3454⟩,⟨⟨(R Z559 u76 76),(R (R Z4928 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1590 93),Z6062,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z7054,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3729⟩,⟨⟨Z983,(R (R (R Z5013 u12 12) u76 76) u103 103),Z983,Z983⟩,⟨Z1833,Z6268,Z1833,Z1833⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7401 u16 16) u80 80),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,(R (R Z4070 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4078 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1017,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1017,Z1017⟩,⟨Z1846,(R (R Z6296 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u120 (R u118 Z2764 118) 120),(R (R Z7408 u16 16) u80 80),(R u120 (R u118 Z2764 118) 120),(R u120 (R u118 Z2764 118) 120)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4350,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5355 u20 20) u103 103),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2162,(R Z6466 u88 88),Z2162,Z2162⟩,⟨(R u60 Z3066 60),Z7525,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z347,(R Z4643 u103 103),Z347,Z347⟩,⟨Z1441,Z5688,Z1441,Z1441⟩,⟨(R u45 Z2298 45),Z6694,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3462⟩,⟨⟨Z564,(R (R Z4935 u12 12) u76 76),Z564,Z564⟩,⟨(R (R Z1629 u16 16) u64 64),Z6076,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4099 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R Z5197 u20 20),Z1042,Z1042⟩,⟨(R u45 Z1873 45),(R (R Z6336 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z194,Z4430,Z194,Z194⟩,⟨Z1323,(R (R Z5391 u20 20) u103 103),Z1323,Z1323⟩,⟨Z2194,Z6518,Z2194,Z2194⟩,⟨(R u118 Z3199 118),(R Z7632 u64 64),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z4738 u12 12) u76 76),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u93 Z1488 93),Z5845,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3536⟩,⟨⟨Z767,(R (R Z4955 u12 12) u76 76),Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z7093,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4219,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u118 Z1141 118),Z5253,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u40 Z1986 40),Z6378,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨Z2965,(R (R Z7454 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z266,(R Z4523 u103 103),Z266,Z266⟩,⟨Z1360,Z5475,Z1360,Z1360⟩,⟨Z2224,Z6562,Z2224,Z2224⟩,⟨Z3321,Z7748,Z3321,Z3321⟩⟩,⟨⟨Z455,(R Z4788 u20 20),Z455,Z455⟩,⟨(R u29 Z1504 29),Z5994,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6863,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3613⟩,⟨⟨Z883,(R (R Z4974 u12 12) u76 76),Z883,Z883⟩,⟨Z1765,Z6180,Z1765,Z1765⟩,⟨Z2575,(R (R Z7199 u16 16) u80 80),Z2575,Z2575⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4286 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1174,(R Z5317 u20 20),Z1174,Z1174⟩,⟨(R (R u40 Z2055 40) u56 56),Z6422,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u60 Z3009 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z309,Z4584,Z309,Z309⟩,⟨Z1394,Z5567,Z1394,Z1394⟩,⟨(R u60 Z2245 60),Z6630,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3375,(R Z7832 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z512,(R Z4860 u103 103),Z512,Z512⟩,⟨(R u29 Z1556 29),Z6038,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R Z6942 u16 16) u80 80),Z2435,Z2435⟩,Z3689⟩,⟨⟨(R Z958 u20 20),(R (R Z4996 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1822,(R (R Z6236 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4083 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1024,(R (R Z5027 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1853,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1853,Z1853⟩,⟨(R u120 (R u118 Z2774 118) 120),(R (R Z7414 u16 16) u80 80),(R u120 (R u118 Z2774 118) 120),(R u120 (R u118 Z2774 118) 120)⟩⟩,⟨⟨Z174,Z4370,Z174,Z174⟩,⟨(R u93 Z1281 93),(R Z5367 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,(R Z6478 u88 88),Z2177,Z2177⟩,⟨(R (R u60 Z3074 60) u64 64),Z7533,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z351 u103 103),Z4666,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5727 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2315 109),(R Z6706 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3491⟩,⟨⟨(R u14 Z688 14),(R (R (R Z4940 u12 12) u20 20) u76 76),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6088,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4104 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),(R Z5206 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1937 40),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u120 (R u118 Z2877 118) 120),(R (R Z7437 u16 16) u80 80),(R u120 (R u118 Z2877 118) 120),(R u120 (R u118 Z2877 118) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4462,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1337,Z5421,Z1337,Z1337⟩,⟨Z2203,Z6528,Z2203,Z2203⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7672 u64 64) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4742 u12 12) u76 76),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1492 93),Z5964,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3546⟩,⟨⟨(R Z773 u80 80),(R (R Z4959 u12 12) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,Z6130,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z7138,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1151,(R Z5269 u103 103),Z1151,Z1151⟩,⟨(R u40 Z2031 40),Z6390,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2989,(R (R Z7459 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z277,Z4536,Z277,Z277⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨Z2232,Z6574,Z2232,Z2232⟩,⟨Z3331,Z7776,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z476 14),Z4803,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6006,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2384 45),(R Z6882 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3619⟩,⟨⟨(R Z907 u20 20),(R (R Z4981 u12 12) u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,Z6192,Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z7206,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4306 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),(R Z5328 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z6434,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7492,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z317,Z4596,Z317,Z317⟩,⟨Z1407,Z5601,Z1407,Z1407⟩,⟨(R u60 Z2256 60),Z6644,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3408,(R Z7851 u64 64),Z3408,Z3408⟩⟩,⟨⟨Z550,(R (R (R Z4921 u12 12) u20 20) u76 76),Z550,Z550⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6048,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2482 u104 104),(R Z6947 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3706⟩,⟨⟨Z967,(R (R Z5003 u12 12) u76 76),Z967,Z967⟩,⟨Z1826,(R Z6246 u88 88),Z1826,Z1826⟩,⟨Z2626,Z7346,Z2626,Z2626⟩,(R (R (R Z4057 u12 12) u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4087 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1031,Z1031⟩,⟨Z1860,(R (R Z6312 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u118 Z2780 118),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z183,Z4386,Z183,Z183⟩,⟨(R u93 Z1293 93),(R Z5375 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2183,(R Z6486 u88 88),Z2183,Z2183⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7577 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z356,Z4686,Z356,Z356⟩,⟨(R u29 Z1473 29),(R Z5753 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6729,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3498⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6096,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4116 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,Z5217,Z1101,Z1101⟩,⟨(R u118 Z1967 118),(R Z6354 u88 88),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2933 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z244,Z4490,Z244,Z244⟩,⟨Z1352,Z5444,Z1352,Z1352⟩,⟨Z2212,Z6542,Z2212,Z2212⟩,⟨(R u120 Z3305 120),Z7698,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4746 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1496 93),Z5976,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6838 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3574⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4966 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,Z6146,Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z7156,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4256 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,(R Z5287 u103 103),Z1158,Z1158⟩,⟨(R u40 Z2037 40),(R Z6398 u64 64),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2994 u124 124),(R (R Z7471 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z294 u78 78),Z4555,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1376,Z5527,Z1376,Z1376⟩,⟨Z2236,Z6586,Z2236,Z2236⟩,⟨Z3351,(R Z7786 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z495,Z4816,Z495,Z495⟩,⟨(R u93 Z1528 93),Z6018,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6902 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3635⟩,⟨⟨Z923,(R (R Z4985 u12 12) u76 76),Z923,Z923⟩,⟨(R Z1813 u103 103),Z6200,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3986 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),(R (R Z5332 u20 20) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z6442,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7503 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z323,(R Z4622 u103 103),Z323,Z323⟩,⟨Z1411,Z5633,Z1411,Z1411⟩,⟨Z2270,Z6660,Z2270,Z2270⟩,Z3427⟩,⟨⟨Z556,(R (R Z4925 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1580 93),(R Z6056 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6981 u64 64) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3718⟩,⟨⟨Z972,(R (R Z5007 u12 12) u76 76),Z972,Z972⟩,⟨(R u40 Z1830 40),Z6256,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u120 Z2661 120),(R (R Z7398 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R (R Z4062 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),(R (R Z5042 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1867 u104 104),(R (R Z6324 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2807 63),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z190,Z4395,Z190,Z190⟩,⟨Z1315,(R (R Z5382 u20 20) u103 103),Z1315,Z1315⟩,⟨Z2187,Z6498,Z2187,Z2187⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7604 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4734 u12 12) u76 76),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R u93 Z1484 93),(R Z5817 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3505⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R (R Z4950 u12 12) u20 20) u76 76),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6108,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z7086,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4211,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1120 u54 54),Z5230,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R u40 Z1978 40),Z6366,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2956,(R (R Z7449 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u14 Z261 14),Z4515,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1356,Z5464,Z1356,Z1356⟩,⟨Z2219,Z6554,Z2219,Z2219⟩,⟨Z3317,(R Z7722 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z434 65),Z4774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z5986,Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R Z6847 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4970 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,Z6162,Z1760,Z1760⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7188 u16 16) u80 80),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4270 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1165,Z5301,Z1165,Z1165⟩,⟨(R u40 Z2045 40),Z6410,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2998 u124 124),(R (R Z7476 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4563,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1383,(R Z5543 u103 103),Z1383,Z1383⟩,⟨Z2240,Z6594,Z2240,Z2240⟩,⟨Z3357,Z7821,Z3357,Z3357⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4831,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1535 93),(R Z6026 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3644⟩,⟨⟨Z933,(R (R Z4992 u12 12) u76 76),Z933,Z933⟩,⟨Z1818,Z6220,Z1818,Z1818⟩,⟨(R u113 Z2604 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3998⟩⟩,⟨⟨⟨Z141,Z4336,Z141,Z141⟩,⟨Z1209,(R Z5342 u20 20),Z1209,Z1209⟩,⟨Z2152,(R Z6454 u88 88),Z2152,Z2152⟩,⟨(R u60 Z3056 60),Z7513,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z332,(R Z4627 u103 103),Z332,Z332⟩,⟨(R u60 Z1417 60),Z5658,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6668,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3455⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1591 93),Z6064,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2493 49),Z7059,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3733⟩,⟨⟨Z984,(R (R Z5014 u12 12) u76 76),Z984,Z984⟩,⟨Z1834,Z6270,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7402 u16 16) u80 80),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,(R (R Z4073 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29251 ok29251)
