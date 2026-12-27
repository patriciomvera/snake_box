import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s23333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085072) (lf 57349) (lf 57349)) (node (lf 1071953480082866318) (lf 136353669906516) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 761931) (lf 1153003977374351372) (lf 761931) (lf 761931)) (lf 3440927)) (node (node (lf 79791760605864921497911300) (lf 1135002771930857502) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1564827) (lf 738675560569667598) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 90167738417188) (lf 1990891) (lf 1990891)) (lf 3211625)) (node (node (lf 3556941829) (lf 117659019165736) (lf 3556941829) (lf 3556941829)) (node (lf 8412670172895966150788) (lf 16844783654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127639725) (lf 1153035866970128452) (lf 139104127639725) (lf 139104127639725)) (lf 116553870237726)) (node (node (lf 88858040197222780681601030) (lf 9150503890549486485550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 1071965573368102982) (lf 130305886822541) (lf 130305886822541)) (lf 17181909224) (lf 963877534855512118))) (node (node (node (lf 1335435) (lf 954863182198259728) (lf 1335435) (lf 1335435)) (node (lf 8929043885775664726162) (lf 1144050653250650208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056395) (lf 675618011981463566) (lf 2056395) (lf 2056395)) (lf 3359023)) (node (node (lf 7453250302387237781643) (lf 1117009263874179102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1548469) (lf 1130493676355878932) (lf 1548469) (lf 1548469)) (node (lf 6778560549) (lf 8781587017975575740452) (lf 6778560549) (lf 6778560549)) (lf 3391869)) (node (node (lf 12282159251) (lf 9371756731943835041836) (lf 12282159251) (lf 12282159251)) (node (lf 57729259986953) (lf 16845766712) (lf 57729259986953) (lf 57729259986953)) (lf 140203773452463) (lf 918841537642201128)) (node (node (lf 128104447385737) (lf 7822239241346715402292) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223437) (lf 1071986464089030764) (lf 6510223437) (lf 6510223437)) (lf 9445872513899808129212) (lf 1117004865827602499))) (node (node (node (lf 10000343173) (lf 1117010363385823248) (lf 10000343173) (lf 10000343173)) (node (lf 846776247694688404) (lf 1130511267736879112) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16980353229) (lf 1071934784022183950) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 1171471) (lf 1144052852273938462) (lf 1171471) (lf 1171471)) (node (lf 12819292335) (lf 96767426347030) (lf 12819292335) (lf 12819292335)) (node (lf 1958119) (lf 140750776483878) (lf 1958119) (lf 1958119)) (lf 95668450738192)) (node (node (lf 156136825651212) (lf 9150503889449974857772) (lf 156136825651212) (lf 156136825651212)) (node (lf 128106595147913) (lf 17181925552) (lf 128106595147913) (lf 128106595147913)) (lf 68727329169461) (lf 963864884028997667)) (node (node (lf 24741897609229) (lf 918834385984782390) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1153003977105915912) (lf 1744981) (lf 1744981)) (lf 3260675) (lf 786499))) (node (node (node (lf 4764917767) (lf 783720896249823262) (lf 4764917767) (lf 4764917767)) (node (lf 1405189058262908968) (lf 138000521592844) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 942181) (lf 882787994900414486) (lf 942181) (lf 942181)) (lf 3277145)) (node (node (lf 44531361898505) (lf 7379517376979811090472) (lf 44531361898505) (lf 44531361898505)) (node (lf 1728707) (lf 138000521789476) (lf 1728707) (lf 1728707)) (node (lf 136904835670185) (lf 140753461706862) (lf 136904835670185) (lf 136904835670185)) (lf 548880)) (node (node (lf 88255274414891845003001860) (lf 9372062976718496792620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 59928820162629) (lf 891820488761327684) (lf 59928820162629) (lf 59928820162629)) (lf 17114652887) (lf 11678277678)) (node (node (lf 6936768500368374268044) (lf 136352864600136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134471) (lf 882780298319167496) (lf 14430134471) (lf 14430134471)) (lf 3408145) (lf 112155286552592)))) (node (node (node (node (lf 548883) (lf 900815587817930768) (lf 548883) (lf 548883)) (node (lf 97318524526761) (lf 9372081013107238862932) (lf 97318524526761) (lf 97318524526761)) (node (lf 1827037) (lf 140746883907596) (lf 1827037) (lf 1827037)) (lf 3178789)) (node (node (lf 11342520455) (lf 1116991671687872542) (lf 11342520455) (lf 11342520455)) (node (lf 2056371) (lf 138000521609230) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 1044931881579905060) (lf 1990819) (lf 1990819)) (lf 3195245)) (node (node (lf 14295408787) (lf 138549740404776) (lf 14295408787) (lf 14295408787)) (node (lf 1035945575462789314) (lf 138001997414438) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307497500845) (lf 1153035867104346182) (lf 130307497500845) (lf 130307497500845)) (lf 1597470)) (node (node (lf 31338833174565) (lf 963865984212058158) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132620) (lf 1130531063778312272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1007731) (lf 1135007169977540662))) (node (node (node (lf 1089541) (lf 918844280247222288) (lf 1089541) (lf 1089541)) (node (lf 64324987412517) (lf 129752774959212) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321749) (lf 738668407972724750) (lf 6510321749) (lf 6510321749)) (lf 3359031)) (node (node (lf 5167521805) (lf 14362001438) (lf 5167521805) (lf 5167521805)) (node (lf 16980091061) (lf 137998641856532) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 140748495159332) (lf 15906676933) (lf 15906676933)) (lf 3506557)) (node (node (lf 14429905047) (lf 7896026213243641315372) (lf 14429905047) (lf 14429905047)) (node (lf 7047028805) (lf 138001998282822) (lf 7047028805) (lf 7047028805)) (lf 139654017663150) (lf 11274838056)) (node (node (lf 1044931881915941000) (lf 116560312827956) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 53331750395977) (lf 140754334613612) (lf 53331750395977) (lf 53331750395977)) (lf 1720444884831944766) (lf 963886881576763476))) (node (node (node (lf 11074117765) (lf 16912449552) (lf 11074117765) (lf 11074117765)) (node (lf 31339772698647) (lf 1062934733338279944) (lf 31339772698647) (lf 31339772698647)) (node (lf 794719) (lf 7674584206371291693076) (lf 794719) (lf 794719)) (lf 3260741)) (node (node (lf 2080514063) (lf 7527055300772736909352) (lf 2080514063) (lf 2080514063)) (node (lf 2105535) (lf 1130511268676403222) (lf 2105535) (lf 2105535)) (node (lf 13282196222757368004680) (lf 114361021104184) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 109962102112272)) (node (node (lf 1288081174635470870) (lf 9150539918246993887276) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 128107132035209) (lf 138001997414456) (lf 128107132035209) (lf 128107132035209)) (lf 17114800371) (lf 1135001675037114412)) (node (node (lf 11068532865973856059404) (lf 1116992771199860790) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7852433429) (lf 1153011673687425032) (lf 7852433429) (lf 7852433429)) (lf 3350935) (lf 139648916504672))) (node (node (node (lf 13355786375) (lf 954857684640038942) (lf 13355786375) (lf 13355786375)) (node (lf 1007677) (lf 1130511268005314572) (lf 1007677) (lf 1007677)) (node (lf 843843) (lf 1071939182068547606) (lf 843843) (lf 843843)) (lf 3440987)) (node (node (lf 1225023080250851336) (lf 7527172394363048755240) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 97926681115941660810297348) (lf 1130512369127571492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117020816129196200) (lf 1044949469739221048) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 138546787147792)) (node (node (lf 99517145063557) (lf 98967723868206) (lf 99517145063557) (lf 99517145063557)) (node (lf 100344827939109294114947084) (lf 1044942876092203076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1144050661036179670) (lf 819754099167117364)) (node (node (lf 8707709974640019669132) (lf 116561923440716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430036119) (lf 7305793433487435923464) (lf 14430036119) (lf 14430036119)) (lf 3195157) (lf 138546786844688)))) (node (node (node (node (lf 1204357) (lf 1116988373152940048) (lf 1204357) (lf 1204357)) (node (lf 97318457409704) (lf 136353804124246) (lf 97318457409704) (lf 97318457409704)) (node (lf 1810587) (lf 140746884055052) (lf 1810587) (lf 1810587)) (lf 3326245)) (node (node (lf 110512261111941) (lf 1116992771199516702) (lf 110512261111941) (lf 110512261111941)) (node (lf 9224227824150015983770) (lf 1130512367651176462) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 936838887815708708) (lf 7852597349) (lf 7852597349)) (lf 3424627)) (node (node (lf 117110136283269) (lf 95669054717996) (lf 117110136283269) (lf 117110136283269)) (node (lf 1646665) (lf 129752774836262) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 1153049061915164752) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 139648916504606)) (node (node (lf 57728185999399) (lf 11677728814) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436399631) (lf 138002668879952) (lf 5436399631) (lf 5436399631)) (lf 2056427) (lf 13423370312))) (node (node (node (lf 4630585349) (lf 1117002666804314128) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864341) (lf 738675560167014408) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820749) (lf 936826793187655694) (lf 6241820749) (lf 6241820749)) (lf 3277113)) (node (node (lf 112711552835723) (lf 136347495694366) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228309023) (lf 1062934734143586324) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 127555160834086) (lf 7449944167) (lf 7449944167)) (lf 3408255)) (node (node (lf 1237129) (lf 9297978762848117375020) (lf 1237129) (lf 1237129)) (node (lf 5436416009) (lf 138004279984232) (lf 5436416009) (lf 5436416009)) (lf 13651140117478999998514) (lf 810742501865848876)) (node (node (lf 1400875) (lf 1135006070466150452) (lf 1400875) (lf 1400875)) (node (lf 1712332) (lf 17181925492) (lf 1712332) (lf 1712332)) (lf 141304359002361) (lf 14228676692))) (node (node (node (lf 13221798021) (lf 783718697226534942) (lf 13221798021) (lf 13221798021)) (node (lf 11437260579116744491030) (lf 140747891343368) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8523604055) (lf 1153029266679037972) (lf 8523604055) (lf 8523604055)) (lf 3211591)) (node (node (lf 95667109314694) (lf 9297942731852075089960) (lf 95667109314694) (lf 95667109314694)) (node (lf 140750240579760) (lf 1062934734277804054) (lf 140750240579760) (lf 140750240579760)) (node (lf 13282196222757367775272) (lf 891820490170613828) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 112155286855696)) (node (node (lf 352291) (lf 9371909854331165917228) (lf 352291) (lf 352291)) (node (lf 1044945627757707400) (lf 138004279394360) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 17114800343) (lf 918829992434565166)) (node (node (lf 130303739125925) (lf 138550679928886) (lf 130303739125925) (lf 130303739125925)) (node (lf 120960574963908) (lf 891787497707978760) (lf 120960574963908) (lf 120960574963908)) (lf 3178761) (lf 17046986878))) (node (node (node (lf 891795199122014343) (lf 1144008871808172062) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 11585104751533025017898) (lf 1130531059214909452) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1925349) (lf 140749300744214) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 10134659219) (lf 9298059825442386935848) (lf 10134659219) (lf 10134659219)) (node (lf 112713432342661) (lf 1062939682415673380) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906726091) (lf 140753326932024) (lf 15906726091) (lf 15906726091)) (lf 95668450738206)) (node (node (lf 125906229436549) (lf 819750796135940142) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886871749) (lf 1130534361507938372) (lf 130305886871749) (lf 130305886871749)) (lf 1144050660230742198) (lf 107214464090164)) (node (node (lf 61026049777679) (lf 13690994764) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120885333) (lf 1153030365385375752) (lf 8120885333) (lf 8120885333)) (lf 3277079) (lf 810740295393411088)))) (node (node (node (node (lf 1204359) (lf 954862082686615568) (lf 1204359) (lf 1204359)) (node (lf 12148170899) (lf 16643981408) (lf 12148170899) (lf 12148170899)) (node (lf 1826971) (lf 1153035863212032012) (lf 1826971) (lf 1826971)) (lf 3326247)) (node (node (lf 1006739467) (lf 13690830878) (lf 1006739467) (lf 1006739467)) (node (lf 8389107765) (lf 1130533258372415502) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 1153029267752779812) (lf 7315693637) (lf 7315693637)) (lf 3449251)) (node (node (lf 30238650327047) (lf 7527082324569524437036) (lf 30238650327047) (lf 30238650327047)) (node (lf 5436416071) (lf 16845275174) (lf 5436416071) (lf 5436416071)) (lf 1957999) (lf 810740302842593320)) (node (node (lf 57727112224777) (lf 136351119769646) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449665551) (lf 1130533264412213352) (lf 7449665551) (lf 7449665551)) (lf 14020088513050138345532) (lf 954875284275494988))) (node (node (node (lf 2483200005) (lf 1117009263874179088) (lf 2483200005) (lf 2483200005)) (node (lf 846776247694688404) (lf 96767426232328) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 761933) (lf 96766553653262) (lf 761933) (lf 761933)) (lf 3473723)) (node (node (lf 918828891447050372) (lf 16912449566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523341855) (lf 140754333892628) (lf 8523341855) (lf 8523341855)) (node (lf 6912794663) (lf 108856349229094) (lf 6912794663) (lf 6912794663)) (lf 10938990608)) (node (node (lf 1269899) (lf 9298059827641410191404) (lf 1269899) (lf 1269899)) (node (lf 128106595147973) (lf 138004682637422) (lf 128106595147973) (lf 128106595147973)) (lf 68727329415253) (lf 918828892922937388)) (node (node (lf 15772000427) (lf 139650057355316) (lf 15772000427) (lf 15772000427)) (node (lf 7718232147) (lf 1152999579059339272) (lf 7718232147) (lf 7718232147)) (lf 141304291885304) (lf 14362001475))) (node (node (node (lf 2617319431) (lf 11274616862) (lf 2617319431) (lf 2617319431)) (node (lf 66524279136309) (lf 1130485979237498892) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523603999) (lf 140747421417492) (lf 8523603999) (lf 8523603999)) (lf 3457357)) (node (node (lf 11678113926) (lf 7822230227550390878248) (lf 11678113926) (lf 11678113926)) (node (lf 680003) (lf 140754333909014) (lf 680003) (lf 680003)) (node (lf 128108608430249) (lf 140750777352262) (lf 128108608430249) (lf 128108608430249)) (lf 117653516083216)) (node (node (lf 1466531) (lf 1144008871808598060) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 16845275192) (lf 15772262603) (lf 15772262603)) (lf 16711868599) (lf 95663954444323)) (node (node (lf 130304812916909) (lf 112163608428616) (lf 130304812916909) (lf 130304812916909)) (node (lf 990909030104334484) (lf 936845488643768328) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326217) (lf 94560953024528))) (node (node (node (lf 40133315338245) (lf 963865983540641822) (lf 40133315338245) (lf 40133315338245)) (node (lf 1548443) (lf 137998105477132) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 1153035863883120662) (lf 1925351) (lf 1925351)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 112161460944936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412670172896167502018) (lf 140754334023716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1941613) (lf 8560181070686570725444) (lf 1941613) (lf 1941613)) (lf 100060054863902)) (node (node (lf 8412526037914533249156) (lf 109962840309806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724033677) (lf 1044943975603830854) (lf 114912724033677) (lf 114912724033677)) (lf 66528306077753) (lf 1144013272338382900)) (node (node (lf 131404458762415) (lf 9372081008709192351820) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967253) (lf 792711609138135052) (lf 8120967253) (lf 8120967253)) (lf 3490077) (lf 11274616848))))) (node (node (node (node (node (lf 155653) (lf 1116987273641295888) (lf 155653) (lf 155653)) (node (lf 8781505959783715651726) (lf 138552693194836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1007709) (lf 738667308461096972) (lf 1007709) (lf 1007709)) (lf 3473695)) (node (node (lf 9740205152082650513412) (lf 963869282075574302) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2056383) (lf 85221680922638) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 140748494520356) (lf 1925315) (lf 1925315)) (lf 3260777)) (node (node (lf 5704687637) (lf 11275075624) (lf 5704687637) (lf 5704687637)) (node (lf 1630279) (lf 107762541953062) (lf 1630279) (lf 1630279)) (node (lf 130307900154029) (lf 1062957271984472132) (lf 130307900154029) (lf 130307900154029)) (lf 117653516083230)) (node (node (lf 88859811084653856798556166) (lf 116559910174766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 1130534361642156102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056315) (lf 100066497658934))) (node (node (node (lf 1597579) (lf 963870381587218448) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 792716007318929422) (lf 1663131) (lf 1663131)) (lf 3408175)) (node (node (lf 1155085) (lf 1135023662652096542) (lf 1155085) (lf 1155085)) (node (lf 1548461) (lf 85222083575828) (lf 1548461) (lf 1548461)) (node (lf 15906709733) (lf 936838890231824420) (lf 15906709733) (lf 15906709733)) (lf 3416479)) (node (node (lf 14429642899) (lf 7379517379178834346028) (lf 14429642899) (lf 14429642899)) (node (lf 5436416069) (lf 107763951951940) (lf 5436416069) (lf 5436416069)) (lf 139654017663206) (lf 954870334661230632)) (node (node (lf 128104984289417) (lf 819754094670823476) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436448785) (lf 1130534364192292972) (lf 5436448785) (lf 5436448785)) (lf 1139548160517701820) (lf 1135019264605519939))) (node (node (node (lf 11074084997) (lf 786448) (lf 11074084997) (lf 11074084997)) (node (lf 103366241058964) (lf 1130512367248523272) (lf 103366241058964) (lf 103366241058964)) (node (lf 138553297895628) (lf 140747018272782) (lf 138553297895628) (lf 138553297895628)) (lf 3178821)) (node (node (lf 17043571204107) (lf 7527046293573482151976) (lf 17043571204107) (lf 17043571204107)) (node (lf 17114325175) (lf 138000521674774) (lf 17114325175) (lf 17114325175)) (node (lf 16040911047) (lf 140751447654438) (lf 16040911047) (lf 16040911047)) (lf 98966985670672)) (node (node (lf 1279072875734794252) (lf 9371864818334892130348) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 128107132035269) (lf 107762541953080) (lf 128107132035269) (lf 128107132035269)) (lf 112434676557187077582258228) (lf 94568939520044)) (node (node (lf 59926403915789) (lf 112162400469046) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933397) (lf 7231862342004387381256) (lf 5704933397) (lf 5704933397)) (lf 3285391) (lf 1597536))) (node (node (node (lf 4765048839) (lf 810742494416699422) (lf 4765048839) (lf 4765048839)) (node (lf 1405189058262892584) (lf 85221546852364) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 827459) (lf 891795194289373206) (lf 827459) (lf 827459)) (lf 3342681)) (node (node (lf 44531361882121) (lf 7527091329569755938856) (lf 44531361882121) (lf 44531361882121)) (node (lf 1613893) (lf 90170355810340) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 17181311092) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1597456)) (node (node (lf 99517413531813) (lf 9372080991117006307372) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 1130512371275055172) (lf 44535388872717) (lf 44535388872717)) (lf 17114652855) (lf 13087653934)) (node (node (lf 8707709976289488486564) (lf 138551887888456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118211661586583) (lf 936823494652919816) (lf 118211661586583) (lf 118211661586583)) (lf 3457297) (lf 116553869934608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918829986595848208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 14362083414) (lf 11879702701) (lf 11879702701)) (node (lf 1810643) (lf 96766418944012) (lf 1810643) (lf 1810643)) (lf 3195173)) (node (node (lf 13490004103) (lf 1144013269854748702) (lf 13490004103) (lf 13490004103)) (node (lf 1400987) (lf 85221681070094) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 96768030048292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244397)) (node (node (lf 12147925125) (lf 139649252048936) (lf 12147925125) (lf 12147925125)) (node (lf 1035937878814244998) (lf 138002668584998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127393965) (lf 1153049061244076102) (lf 139104127393965) (lf 139104127393965)) (lf 136347495456798)) (node (node (lf 22542605918217) (lf 117659421818926) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1062963871671484496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2072827) (lf 1144014371850010678))) (node (node (node (lf 872488965) (lf 954873077803057168) (lf 872488965) (lf 872488965)) (node (lf 64324987412501) (lf 1130480481410842632) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321741) (lf 7674584203072756809742) (lf 6510321741) (lf 6510321741)) (lf 3424567)) (node (node (lf 42334217707533) (lf 1117010363385823262) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091053) (lf 1130511268542185492) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 11811618854) (lf 15906676901) (lf 15906676901)) (lf 3539325)) (node (node (lf 963870385950048390) (lf 819749696624312364) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4899512329) (lf 114361021718608) (lf 4899512329) (lf 4899512329)) (lf 139654017630382) (lf 13087604776)) (node (node (lf 127554691563656) (lf 963869282746941492) (lf 127554691563656) (lf 127554691563656)) (node (lf 53331750395921) (lf 138004682145902) (lf 53331750395921) (lf 53331750395921)) (lf 14093884496544365527102) (lf 116559172075604))) (node (node (node (lf 13221601413) (lf 17046683664) (lf 13221601413) (lf 13221601413)) (node (lf 30239992635415) (lf 1130533257969762312) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523620447) (lf 140747420778516) (lf 8523620447) (lf 8523620447)) (lf 3293509)) (node (node (lf 3154255887) (lf 783718700582027304) (lf 3154255887) (lf 3154255887)) (node (lf 1548465) (lf 1130512368188047382) (lf 1548465) (lf 1548465)) (node (lf 13282196222757368004648) (lf 127555160834104) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 109955995164688)) (node (node (lf 1288081174635470862) (lf 9298113870836938735660) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1044949476249747652) (lf 114359611818040) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16712098007) (lf 1144008874291871788)) (node (node (lf 11068532865973856010252) (lf 1135007169977778230) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327135043605) (lf 96766150361096) (lf 64327135043605) (lf 64327135043605)) (lf 3482023) (lf 16643981379))) (node (node (node (lf 10134610055) (lf 11543085086) (lf 10134610055) (lf 10134610055)) (node (lf 516139) (lf 1130512367516958732) (lf 516139) (lf 516139)) (node (lf 942147) (lf 82471157022742) (lf 942147) (lf 942147)) (lf 3473755)) (node (node (lf 1225023080250834952) (lf 7822320299542938452008) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 97926681115943859833552900) (lf 936838892849070116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117020815994978472) (lf 114356994572344) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 139648916504592)) (node (node (lf 125906229469349) (lf 9297969756748374245422) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724082885) (lf 1130531062973005892) (lf 114912724082885) (lf 114912724082885)) (lf 1144050661036179638) (lf 900818892459933748)) (node (node (lf 8707709976289488437388) (lf 963882476886474828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999917328870719638) (lf 7674728314962298044424) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277077) (lf 139646432690192)))) (node (node (node (node (lf 1335429) (lf 1135002771930857488) (lf 1335429) (lf 1335429)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 7674728317161321299980) (lf 1827027) (lf 1827027)) (lf 3162407)) (node (node (lf 13490266249) (lf 963880277192015902) (lf 13490266249) (lf 13490266249)) (node (lf 1548349) (lf 1044920335231418382) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 90167738564644) (lf 7047258181) (lf 7047258181)) (lf 3195253)) (node (node (lf 954862087049461892) (lf 9150368781461153497132) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4899528773) (lf 138004547862566) (lf 4899528773) (lf 4899528773)) (node (lf 1135037413930401964) (lf 1153051260938453072) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 774711505823563816)) (node (node (lf 57727112241161) (lf 1116988373153349678) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747471) (lf 140751448268880) (lf 7449747471) (lf 7449747471)) (lf 2072701) (lf 1117002666804314179))) (node (node (node (lf 1409392645) (lf 13690830864) (lf 1409392645) (lf 1409392645)) (node (lf 64324987297813) (lf 1130493675550572552) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369941) (lf 140747018125326) (lf 8389369941) (lf 8389369941)) (lf 3309881)) (node (node (lf 112711552835717) (lf 138546787385374) (lf 112711552835717) (lf 112711552835717)) (node (lf 8523341879) (lf 1130533258775068692) (lf 8523341879) (lf 8523341879)) (node (lf 7047274567) (lf 11812110374) (lf 7047274567) (lf 7047274567)) (lf 3473791)) (node (node (lf 1220745) (lf 9371765739143089799212) (lf 1220745) (lf 1220745)) (node (lf 57729796874249) (lf 129754184507500) (lf 57729796874249) (lf 57729796874249)) (lf 1990867) (lf 819749701120606252)) (node (node (lf 3154485291) (lf 1144013269855109172) (lf 3154485291) (lf 3154485291)) (node (lf 1712328) (lf 792710509358055432) (lf 1712328) (lf 1712328)) (lf 17249067261) (lf 1117009263874179139))) (node (node (node (lf 1105927) (lf 819747494782369822) (lf 1105927) (lf 1105927)) (node (lf 12282388631) (lf 140754333794312) (lf 12282388631) (lf 12282388631)) (node (lf 6376054815) (lf 1153030366190682132) (lf 6376054815) (lf 6376054815)) (lf 3260743)) (node (node (lf 9597698182) (lf 9371729708147047514152) (lf 9597698182) (lf 9597698182)) (node (lf 565315) (lf 1130534358420930582) (lf 565315) (lf 565315)) (node (lf 13282196222757233557544) (lf 936856486444400708) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 112163272884240)) (node (node (lf 417827) (lf 11543511084) (lf 417827) (lf 417827)) (node (lf 1044949476249747592) (lf 129752774836280) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17114800311) (lf 918829986596020270)) (node (node (lf 103915728511141) (lf 139650191573046) (lf 103915728511141) (lf 103915728511141)) (node (lf 990909030104334484) (lf 74774575628296) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211529) (lf 17046683715))) (node (node (node (lf 1122313) (lf 810743593928343582) (lf 1122313) (lf 1122313)) (node (lf 1564861) (lf 1062934733606715404) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 140747555143702) (lf 1990885) (lf 1990885)) (lf 3375457)) (node (node (lf 12013707411) (lf 9371846801737359360040) (lf 12013707411) (lf 12013707411)) (node (lf 125908377215173) (lf 1071946881670430756) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726059) (lf 140753461166136) (lf 15906726059) (lf 15906726059)) (lf 98966985670686)) (node (node (lf 6641602578041397330052) (lf 100067235512366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713566560397) (lf 138001863573572) (lf 112713566560397) (lf 112713566560397)) (lf 1144047361695858870) (lf 12080930868)) (node (node (lf 11142112669538808283150) (lf 136353133035596) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510272585) (lf 1153035862943596552) (lf 6510272585) (lf 6510272585)) (lf 3375389) (lf 819747494782369808)))) (node (node (node (node (lf 1335431) (lf 12080021520) (lf 1335431) (lf 1335431)) (node (lf 16308936883) (lf 16912449632) (lf 16308936883) (lf 16308936883)) (node (lf 1728715) (lf 140746884546572) (lf 1728715) (lf 1728715)) (lf 3375405)) (node (node (lf 9597722763) (lf 1117004865827602462) (lf 9597722763) (lf 9597722763)) (node (lf 499757) (lf 137998239694862) (lf 499757) (lf 499757)) (node (lf 7315693605) (lf 7674737337554715590692) (lf 7315693605) (lf 7315693605)) (lf 3187075)) (node (node (lf 47832447049751) (lf 7896017206044386557996) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535120453641) (lf 17181138982) (lf 44535120453641) (lf 44535120453641)) (lf 7449960495) (lf 900812295390167080)) (node (node (lf 57728185999369) (lf 138550143057966) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322848423588385046542) (lf 1130534363923857512) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1153060609606910172) (lf 112161125564492))) (node (node (node (lf 4630683653) (lf 1135023662652096528) (lf 4630683653) (lf 4630683653)) (node (lf 103366241173668) (lf 138000521560072) (lf 103366241173668) (lf 103366241173668)) (node (lf 1024093) (lf 140749300678670) (lf 1024093) (lf 1024093)) (lf 3506491)) (node (node (lf 112161729912970) (lf 17046683678) (lf 112161729912970) (lf 112161729912970)) (node (lf 1564855) (lf 738675561106538518) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 7785087014) (lf 16040927463) (lf 16040927463)) (lf 4496539664)) (node (node (lf 156134677839884) (lf 9371846803936382615596) (lf 156134677839884) (lf 156134677839884)) (node (lf 110514274869385) (lf 11812429940) (lf 110514274869385) (lf 110514274869385)) (lf 68727597867093) (lf 918828887084392492)) (node (node (lf 11745452171) (lf 9298276004821570879540) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 1153002877594271752) (lf 14430150867) (lf 14430150867)) (lf 3162371) (lf 14362894422))) (node (node (node (lf 4764803079) (lf 1116985074618007582) (lf 4764803079) (lf 4764803079)) (node (lf 66524279136297) (lf 738675560435449868) (lf 66524279136297) (lf 66524279136297)) (node (lf 17114587351) (lf 7674584207470803320854) (lf 17114587351) (lf 17114587351)) (lf 3457359)) (node (node (lf 95667109314694) (lf 810740298346299432) (lf 95667109314694) (lf 95667109314694)) (node (lf 1614019) (lf 90170355662884) (lf 1614019) (lf 1614019)) (node (lf 136904835899593) (lf 1044949474571255888) (lf 136904835899593) (lf 136904835899593)) (lf 10939531280)) (node (node (lf 1351717) (lf 136350985551916) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 17181139000) (lf 13758980235) (lf 13758980235)) (lf 17114751191) (lf 95668451147822)) (node (node (lf 130304007577741) (lf 7896161336625625464904) (lf 130304007577741) (lf 130304007577741)) (node (lf 120960574849172) (lf 1044931879700856840) (lf 120960574849172) (lf 120960574849172)) (lf 3195149) (lf 95660598870032))) (node (node (node (lf 40134926016521) (lf 95663954444318) (lf 40134926016521) (lf 40134926016521)) (node (lf 2056381) (lf 140747891376140) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 96768029409316) (lf 1990887) (lf 1990887)) (lf 3539297)) (node (node (lf 1220629) (lf 7896161319033439420456) (lf 1220629) (lf 1220629)) (node (lf 7822338331541218279556) (lf 11812429862) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68726792233005) (lf 1153030369411907652) (lf 68726792233005) (lf 68726792233005)) (lf 109955995164702)) (node (node (lf 8412526040113556504708) (lf 9150485876150976970798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301325) (lf 1130531063107223622) (lf 121510062301325) (lf 121510062301325)) (lf 8121131065) (lf 918834390481076278)) (node (node (lf 131403519221903) (lf 117661971955796) (lf 131403519221903) (lf 131403519221903)) (node (lf 8120967241) (lf 6051198665889813790732) (lf 8120967241) (lf 8120967241)) (lf 3522845) (lf 1116985074618007568))))) (node (node (node (node (node (lf 548869) (lf 1135001672419213328) (lf 548869) (lf 548869)) (node (lf 1071961176731410574) (lf 139652204838996) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1007711) (lf 7674584201973245181964) (lf 1007711) (lf 1007711)) (lf 3490079)) (node (node (lf 9740205152083120300038) (lf 98962489376798) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1466539) (lf 137998239055886) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 96768029556772) (lf 1925283) (lf 1925283)) (lf 3309929)) (node (node (lf 10182981059645083369476) (lf 1116985074618466344) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 98531217821732469624815622) (lf 138001863180326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127590605) (lf 140750642643012) (lf 139104127590605) (lf 139104127590605)) (lf 10939531294)) (node (node (lf 88859811120682653817520134) (lf 9150539919346505515054) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8117504253868195217548) (lf 138001997791302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1024123) (lf 12215148598))) (node (node (node (lf 1335443) (lf 12214255632) (lf 1335443) (lf 1335443)) (node (lf 31339638579237) (lf 139654620758136) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956932425629850) (lf 675618013189423118) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457327)) (node (node (lf 1140957195) (lf 1144030862041055262) (lf 1140957195) (lf 1140957195)) (node (lf 2072765) (lf 96767426330644) (lf 2072765) (lf 2072765)) (node (lf 15638241477) (lf 1153035864822644772) (lf 15638241477) (lf 15638241477)) (lf 3441021)) (node (node (lf 12282159239) (lf 7527091331768779194412) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874309) (lf 138001864065092) (lf 57729796874309) (lf 57729796874309)) (lf 1144045712696983726) (lf 11274616867)) (node (node (lf 96768365985928) (lf 109963242962996) (lf 96768365985928) (lf 96768365985928)) (node (lf 6510223433) (lf 129752774901868) (lf 6510223433) (lf 6510223433)) (lf 2089087) (lf 1144026466477916236))) (node (node (node (lf 13221568645) (lf 136347495694352) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 1044920334828765192) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1153035863346249742) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 17043571204103) (lf 7822194198753371848744) (lf 17043571204103) (lf 17043571204103)) (node (lf 17114325167) (lf 85222217941014) (lf 17114325167) (lf 17114325167)) (node (lf 1892551) (lf 140753058463782) (lf 1892551) (lf 1892551)) (lf 100066497314832)) (node (node (lf 1288063580368977934) (lf 954857685445673004) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 114912455598217) (lf 138001863180344) (lf 114912455598217) (lf 114912455598217)) (lf 112434528969722038816768052) (lf 11544059948)) (node (node (lf 11068316684945203691532) (lf 116560447045686) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7852433477) (lf 7674584199774221926408) (lf 7852433477) (lf 7852433477)) (lf 3293443) (lf 138549404860512))) (node (node (node (lf 9597689991) (lf 819749693805658142) (lf 9597689991) (lf 9597689991)) (node (lf 516157) (lf 137998104985612) (lf 516157) (lf 516157)) (node (lf 827427) (lf 936831191234166806) (lf 827427) (lf 827427)) (lf 3359067)) (node (node (lf 10035389073414974177288) (lf 819747497601056808) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 97926681115943860034904130) (lf 137999715598372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1117020816129425576) (lf 140750642249784) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 136347495456784)) (node (node (lf 95119098552453) (lf 7896017207143898185774) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928820162573) (lf 936856485035114564) (lf 59928820162573) (lf 59928820162573)) (lf 17114521783) (lf 1135002774548742190)) (node (node (lf 8707655931444491223180) (lf 139651399532616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967038151) (lf 74774575775752) (lf 14967038151) (lf 14967038151)) (lf 3522833) (lf 245776)))) (node (node (node (node (lf 1106053) (lf 954858784151683088) (lf 1106053) (lf 1106053)) (node (lf 11879702697) (lf 1117010363385905238) (lf 11879702697) (lf 11879702697)) (node (lf 1810635) (lf 936845488912203788) (lf 1810635) (lf 1810635)) (lf 3260709)) (node (node (lf 11342520453) (lf 963870381587218462) (lf 11342520453) (lf 11342520453)) (node (lf 2056363) (lf 137998239203342) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 140749300858916) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 14295408773) (lf 7822203208151649861676) (lf 14295408773) (lf 14295408773)) (node (lf 8486466154191170060422) (lf 127553751547942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930598604) (lf 140750776860742) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 138549404860446)) (node (node (lf 57727112241189) (lf 9298122879135705120814) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 1130533262801600592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2089211) (lf 918844288233209928))) (node (node (node (lf 1409359877) (lf 963880277192015888) (lf 1409359877) (lf 1409359877)) (node (lf 31339638464533) (lf 1130481580922486792) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402717) (lf 96766553014286) (lf 8389402717) (lf 8389402717)) (lf 3178809)) (node (node (lf 5167751181) (lf 1144031961552699422) (lf 5167751181) (lf 5167751181)) (node (lf 1564735) (lf 1130512368053829652) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 108863462883366) (lf 15369543845) (lf 15369543845)) (lf 3359103)) (node (node (lf 1237141) (lf 100067101294636) (lf 1237141) (lf 1237141)) (node (lf 57729259970569) (lf 138002669371472) (lf 57729259970569) (lf 57729259970569)) (lf 1144045712696983726) (lf 1144006675268616232)) (node (node (lf 127555161366664) (lf 9371909858729212428340) (lf 127555161366664) (lf 127555161366664)) (node (lf 53331750363153) (lf 140754334629998) (lf 53331750363153) (lf 53331750363153)) (lf 17249067247) (lf 116561319559252))) (node (node (node (lf 11074183301) (lf 1144050653250650128) (lf 11074183301) (lf 11074183301)) (node (lf 93694038668630720082395158) (lf 1130534357481406472) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338079) (lf 140747420925972) (lf 6510338079) (lf 6510338079)) (lf 3342661)) (node (node (lf 3154370575) (lf 95668786282536) (lf 3154370575) (lf 3154370575)) (node (lf 2105533) (lf 1130517865746268182) (lf 2105533) (lf 2105533)) (node (lf 13282128667113555558440) (lf 11812110392) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 109964249595920)) (node (node (lf 303139) (lf 9371900847131911159852) (lf 303139) (lf 303139)) (node (lf 936859236700815496) (lf 138002668585016) (lf 936859236700815496) (lf 936859236700815496)) (lf 16712097975) (lf 810743601377476654)) (node (node (lf 97318390292645) (lf 1144014369366736950) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 74770549096456) (lf 117112149942421) (lf 117112149942421)) (lf 3514795) (lf 16912449603))) (node (node (node (lf 13355835527) (lf 1116987273641295902) (lf 13355835527) (lf 13355835527)) (node (lf 1007679) (lf 936833944040112140) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 140747554996246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490139)) (node (node (lf 1543675923) (lf 7896107275837910876200) (lf 1543675923) (lf 1543675923)) (node (lf 117111747322053) (lf 1130517866685792292) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449976939) (lf 140751447654456) (lf 7449976939) (lf 7449976939)) (lf 92369915805726)) (node (node (lf 99517413499013) (lf 7822239238048180518958) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323595) (lf 1062957274601717828) (lf 130306155323595) (lf 130306155323595)) (lf 1144050661036048566) (lf 918833290969448500)) (node (node (lf 1433647) (lf 117661435084876) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 1153029265873731592) (lf 6510272597) (lf 6510272597)) (lf 3293461) (lf 774711497837576208)))) (node (node (node (node (lf 1597573) (lf 1144009971319816208) (lf 1597573) (lf 1597573)) (node (lf 3691421747) (lf 139652339056726) (lf 3691421747) (lf 3691421747)) (node (lf 1827019) (lf 1153030365653811212) (lf 1827019) (lf 1827019)) (lf 3260711)) (node (node (lf 900812293645844612) (lf 963882476215304222) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4094074925) (lf 1130531059349127182) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 140748494667812) (lf 7047258149) (lf 7047258149)) (lf 3309941)) (node (node (lf 1237015) (lf 9297942734051098345516) (lf 1237015) (lf 1237015)) (node (lf 57729259987013) (lf 130852286480422) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298226494919463764140) (lf 1153052360450097232) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 783718705078321192)) (node (node (lf 31338833158153) (lf 1135002771931267118) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449698375) (lf 140754334384208) (lf 7449698375) (lf 7449698375)) (lf 14020088513050675347516) (lf 1135017065582231619))) (node (node (node (lf 2483134469) (lf 1117004865827602448) (lf 2483134469) (lf 2483134469)) (node (lf 93091568025198314593337380) (lf 85221278269448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 761941) (lf 96766553161742) (lf 761941) (lf 761941)) (lf 3359035)) (node (node (lf 94567463469188) (lf 139646433230878) (lf 94567463469188) (lf 94567463469188)) (node (lf 4228243487) (lf 137998642348052) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 17181311014) (lf 7047274535) (lf 7047274535)) (lf 3506559)) (node (node (lf 10067542152) (lf 7822320301741961707564) (lf 10067542152) (lf 10067542152)) (node (lf 7047028745) (lf 138004548419692) (lf 7047028745) (lf 7047028745)) (lf 1990835) (lf 900814494413422636)) (node (node (lf 11745468587) (lf 136351522422836) (lf 11745468587) (lf 11745468587)) (node (lf 14027423944) (lf 1152998479547695112) (lf 14027423944) (lf 14027423944)) (lf 17249067257) (lf 1144030864524427348))) (node (node (node (lf 1006706695) (lf 954855485616750622) (lf 1006706695) (lf 1006706695)) (node (lf 104465887019158) (lf 666609718919331852) (lf 104465887019158) (lf 104465887019158)) (node (lf 1040479) (lf 936830094138802196) (lf 1040479) (lf 1040479)) (lf 3293511)) (node (node (lf 95667109314694) (lf 6715425583125804515368) (lf 95667109314694) (lf 95667109314694)) (node (lf 581699) (lf 137998776565782) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 140750643134532) (lf 136904835915977) (lf 136904835915977)) (lf 116559171977232)) (node (node (lf 1351843) (lf 1116987273641721900) (lf 1351843) (lf 1351843)) (node (lf 1044949476249731208) (lf 138004547862584) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16711999703) (lf 954858789453594670)) (node (node (lf 97318390243469) (lf 9372080996614564446262) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960574963860) (lf 140746615472136) (lf 120960574963860) (lf 120960574963860)) (lf 3260681) (lf 1144052854756982908))) (node (node (node (lf 22541129293831) (lf 819750793317302302) (lf 22541129293831) (lf 22541129293831)) (node (lf 1548467) (lf 1130533258238197772) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 1153029266813255702) (lf 1876163) (lf 1876163)) (lf 3408225)) (node (node (lf 14161191059) (lf 7822338313941447966760) (lf 14161191059) (lf 14161191059)) (node (lf 125908377247941) (lf 137999716089892) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943819) (lf 17180819512) (lf 16040943819) (lf 16040943819)) (lf 98960543219742)) (node (node (lf 8412526040113757855906) (lf 9150404811357684154414) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 121510062301381) (lf 140754334285892) (lf 121510062301381) (lf 121510062301381)) (lf 2039929) (lf 1135006073083625524)) (node (node (lf 11142328850567594852366) (lf 138552156323916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8120967255) (lf 1153049057083326472) (lf 8120967255) (lf 8120967255)) (lf 3391773) (lf 918826688060915728)))) (node (node (node (node (lf 1597575) (lf 1135006070465789968) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 17046683744) (lf 12282388627) (lf 12282388627)) (node (lf 2056403) (lf 792714907807285262) (lf 2056403) (lf 2056403)) (lf 3391789)) (node (node (lf 13624254603) (lf 963886874261880862) (lf 13624254603) (lf 13624254603)) (node (lf 8389107757) (lf 140747891392526) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 1153030367264423972) (lf 7852564549) (lf 7852564549)) (lf 3219847)) (node (node (lf 10256777031044682629126) (lf 810742497369554988) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7047028807) (lf 17181925414) (lf 7047028807) (lf 7047028807)) (lf 8523735087) (lf 900827139132686376)) (node (node (lf 97318121808009) (lf 139649654702126) (lf 97318121808009) (lf 97318121808009)) (node (lf 12322920488879407054862) (lf 138004279492712) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1153060609606910140) (lf 13691543628))) (node (node (node (lf 4630814725) (lf 1144030862041055248) (lf 4630814725) (lf 4630814725)) (node (lf 103366241173652) (lf 85221278416904) (lf 103366241173652) (lf 103366241173652)) (node (lf 14832804045) (lf 936826793187803150) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 918828891447050372) (lf 1135043453861691422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564847) (lf 85222217793558) (lf 1564847) (lf 1564847)) (node (lf 1908967) (lf 17180327974) (lf 1908967) (lf 1908967)) (lf 92369915805712)) (node (node (lf 156136825323532) (lf 7822338316140471222316) (lf 156136825323532) (lf 156136825323532)) (node (lf 128107132035271) (lf 16845766772) (lf 128107132035271) (lf 128107132035271)) (lf 68727597867061) (lf 918841537910636588)) (node (node (lf 15772016811) (lf 9372080995515052818484) (lf 15772016811) (lf 15772016811)) (node (lf 16309215443) (lf 675614713446580232) (lf 16309215443) (lf 16309215443)) (lf 3195139) (lf 1135024762163740739))) (node (node (node (lf 2617368583) (lf 1134999473395925022) (lf 2617368583) (lf 2617368583)) (node (lf 66524279119913) (lf 137998104838156) (lf 66524279119913) (lf 66524279119913)) (node (lf 1585320401457348688) (lf 96767089885206) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178841)) (node (node (lf 9346855575561) (lf 98967321215016) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630403) (lf 137999715450916) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 140751448440912) (lf 136904835899561) (lf 136904835899561)) (lf 13087014928)) (node (node (lf 29140078370853) (lf 138550008840236) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053954476615417994) (lf 17180876856) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17114751159) (lf 95663954616366)) (node (node (lf 130304812884133) (lf 116561655005256) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 96766151000072) (lf 1761367) (lf 1761367)) (lf 3244301) (lf 100059182252048))) (node (node (node (lf 9740061023700435124228) (lf 11677319198) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1564851) (lf 140754333827084) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 882795691481808932) (lf 1892547) (lf 1892547)) (lf 3195235)) (node (node (lf 3556941843) (lf 116559507521576) (lf 3556941843) (lf 3556941843)) (node (lf 8412634141899923931268) (lf 16845766694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429720636300764741676) (lf 8560226106682844512324) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 112155286855710)) (node (node (lf 30239724216359) (lf 918829987938271278) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323533) (lf 1062958374113345606) (lf 130306155323533) (lf 130306155323533)) (lf 8121032761) (lf 954863187500105782)) (node (node (lf 855780697969082510) (lf 9371909876321398472788) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1549304248956272724) (lf 792714907673067532) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3359007) (lf 1144006672784883728))))) (node (node (node (node (node (lf 548871) (lf 1144008871808172048) (lf 548871) (lf 548871)) (node (lf 1071961176664260750) (lf 9372062998708729348180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12765696389844770111562) (lf 1153011673955860492) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3522847)) (node (node (lf 9740205152083120300036) (lf 12080021534) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1466523) (lf 96767426281486) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 936845490522816548) (lf 1990851) (lf 1990851)) (lf 3342697)) (node (node (lf 12147925139) (lf 136350717116456) (lf 12147925139) (lf 12147925139)) (node (lf 118210990497927) (lf 108862053597222) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127590573) (lf 8560226107782356140102) (lf 139104127590573) (lf 139104127590573)) (lf 1335326)) (node (node (lf 1384489) (lf 9371900848231422787630) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 140754334302278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1040507) (lf 1135007172595253302))) (node (node (node (lf 7158066364012550996100) (lf 1116992771199516688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140480991253) (lf 139654889193596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 792723703900438542) (lf 1810525) (lf 1810525)) (lf 3424565)) (node (node (lf 3020038157) (lf 117654187327518) (lf 3020038157) (lf 3020038157)) (node (lf 12685058221) (lf 85222083723284) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 1153049058962374692) (lf 15638241445) (lf 15638241445)) (lf 3473789)) (node (node (lf 14429642887) (lf 7822239236948668891180) (lf 14429642887) (lf 14429642887)) (node (lf 44535120437257) (lf 108863463579718) (lf 44535120437257) (lf 44535120437257)) (lf 131407344877742) (lf 11275624488)) (node (node (lf 127555161366692) (lf 7822338320538517733428) (lf 127555161366692) (lf 127555161366692)) (node (lf 6510223377) (lf 138004547928172) (lf 6510223377) (lf 6510223377)) (lf 1720444884832075838) (lf 963886879429279828))) (node (node (node (lf 10000375941) (lf 16643981328) (lf 10000375941) (lf 10000375941)) (node (lf 31339772796967) (lf 1130531058946473992) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510338135) (lf 1153049057485979662) (lf 6510338135) (lf 6510338135)) (lf 3227973)) (node (node (lf 25840603766799) (lf 9150359772062875484200) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564849) (lf 137998776074262) (lf 1564849) (lf 1564849)) (node (lf 1908841) (lf 17180819494) (lf 1908841) (lf 1908841)) (lf 109955994902544)) (node (node (lf 1288081172555022350) (lf 116559775957036) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 128106595131529) (lf 108862053597240) (lf 128106595131529) (lf 128106595131529)) (lf 112434676557187076642734132) (lf 13087637548)) (node (node (lf 11068532857727317475340) (lf 12214599734) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704818709) (lf 738665113464373256) (lf 5704818709) (lf 5704818709)) (lf 3318163) (lf 138551552344160))) (node (node (node (lf 10134560903) (lf 918828887084204062) (lf 10134560903) (lf 10134560903)) (node (lf 499755) (lf 882790748511567884) (lf 499755) (lf 499755)) (node (lf 942183) (lf 1044917583901671446) (lf 942183) (lf 942183)) (lf 3391835)) (node (node (lf 1225023080250851340) (lf 9371765736944066543656) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 97926681079912863791333380) (lf 891802896575283236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 140750776483896) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 138549404860432)) (node (node (lf 125905692598437) (lf 810743596881182766) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551661581) (lf 1130517868833275972) (lf 59928551661581) (lf 59928551661581)) (lf 15503909047) (lf 1144009973803499566)) (node (node (lf 8707709976289488486540) (lf 954875277631717452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609976533143) (lf 140746615619592) (lf 122609976533143) (lf 122609976533143)) (lf 3522835) (lf 136347495153680)))) (node (node (node (node (lf 1138821) (lf 11677319184) (lf 1138821) (lf 1138821)) (node (lf 11879686313) (lf 1144031961552781398) (lf 11879686313) (lf 11879686313)) (node (lf 2056413) (lf 140749300662284) (lf 2056413) (lf 2056413)) (lf 3309861)) (node (node (lf 13490004101) (lf 100062001020958) (lf 13490004101) (lf 13490004101)) (node (lf 2056347) (lf 1130511268139532302) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 882795691481956388) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 14295670933) (lf 7895990184446622285868) (lf 14295670933) (lf 14295670933)) (node (lf 1035945575395639430) (lf 138004279394342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598572) (lf 1044949470544724048) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 138546787147806)) (node (node (lf 31338833174537) (lf 9371909855430677545006) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449747527) (lf 1130534362313244752) (lf 7449747527) (lf 7449747527)) (lf 2056435) (lf 954873085252239432))) (node (node (node (lf 2483101701) (lf 13422362640) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864357) (lf 1130485978969063432) (lf 64325255864357) (lf 64325255864357)) (node (lf 794717) (lf 78069083979790) (lf 794717) (lf 794717)) (lf 3211577)) (node (node (lf 81000834017446539126980612) (lf 786462) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309039) (lf 1130531059751780372) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 114361021104166) (lf 1892455) (lf 1892455)) (lf 3383707)) (node (node (lf 10134659209) (lf 9150404810258172526636) (lf 10134659209) (lf 10134659209)) (node (lf 7047094345) (lf 127555161251944) (lf 7047094345) (lf 7047094345)) (lf 1990771) (lf 783720904101576748)) (node (node (lf 1044931881915941000) (lf 12080382004) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027423944) (lf 17181139060) (lf 14027423944) (lf 14027423944)) (lf 9445881521099197104318) (lf 14227767363))) (node (node (node (lf 13221666949) (lf 1144052852273938448) (lf 13221666949) (lf 13221666949)) (node (lf 11437260579666835947558) (lf 137997837041672) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 778327) (lf 7674728321559367811092) (lf 778327) (lf 778327)) (lf 3162439)) (node (node (lf 81604190059559036492267526) (lf 9150368779262130241576) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 2105521) (lf 1130531059885998102) (lf 2105521) (lf 2105521)) (node (lf 108807751456828358694338600) (lf 17181311032) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 112161125400592)) (node (node (lf 319523) (lf 117659287601196) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 127553751547960) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17114800359) (lf 819750800632234030)) (node (node (lf 95119232770189) (lf 136351656640566) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 882780298319020040) (lf 121510330671253) (lf 121510330671253)) (lf 3383707) (lf 16913031292))) (node (node (node (lf 13355901063) (lf 1135001672419213342) (lf 13355901063) (lf 13355901063)) (node (lf 417835) (lf 1130517865075179532) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 936845489583292438) (lf 1892581) (lf 1892581)) (lf 3539291)) (node (node (lf 10109185075051545919507) (lf 109962437656616) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 125907840344261) (lf 1044925283906158628) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040960235) (lf 140753058463800) (lf 16040960235) (lf 16040960235)) (lf 94568939094046)) (node (node (lf 125906229502117) (lf 7896026214343152943150) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 1130533261996294212) (lf 114912724082829) (lf 114912724082829)) (lf 1117025763931635894) (lf 98966986031156)) (node (node (lf 25841409253391) (lf 9371909871923351961676) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167561) (lf 7674737322161552801800) (lf 5839167561) (lf 5839167561)) (lf 3162391) (lf 783718697226534928)))) (node (node (node (node (lf 1138823) (lf 900818886352863248) (lf 1138823) (lf 1138823)) (node (lf 12282405043) (lf 9372062999808240975958) (lf 12282405043) (lf 12282405043)) (node (lf 2056415) (lf 936825696092291084) (lf 2056415) (lf 2056415)) (lf 3309863)) (node (node (lf 1138699) (lf 112156629106718) (lf 1138699) (lf 1138699)) (node (lf 499765) (lf 1062934733740933134) (lf 499765) (lf 499765)) (node (lf 7852630117) (lf 7674728330355460833316) (lf 7852630117) (lf 7852630117)) (lf 3252619)) (node (node (lf 30238650327059) (lf 7379508371979579588652) (lf 30238650327059) (lf 30238650327059)) (node (lf 40136939708425) (lf 138004682096678) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413527748780) (lf 140751447949392) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 878297596123529256)) (node (node (lf 57728185999397) (lf 1144009971320225838) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449698319) (lf 1062977065811017832) (lf 7449698319) (lf 7449698319)) (lf 14020088513050675216444) (lf 954875282128011340))) (node (node (node (lf 4630618117) (lf 14227767312) (lf 4630618117) (lf 4630618117)) (node (lf 99517816152213) (lf 137997836402696) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369933) (lf 936845489046421518) (lf 8389369933) (lf 8389369933)) (lf 3391803)) (node (node (lf 112159649513604) (lf 16643981342) (lf 112159649513604) (lf 112159649513604)) (node (lf 8523341871) (lf 140747891441684) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 107756703383590) (lf 7449927719) (lf 7449927719)) (lf 3539327)) (node (node (lf 1269907) (lf 9150485875051465343020) (lf 1269907) (lf 1269907)) (node (lf 114912455614661) (lf 130853696135278) (lf 114912455614661) (lf 114912455614661)) (lf 16309182643) (lf 900827139401121836)) (node (node (lf 11611234443) (lf 138550545711156) (lf 11611234443) (lf 11611234443)) (node (lf 5839167571) (lf 792711608869699592) (lf 5839167571) (lf 5839167571)) (lf 17249050873) (lf 117660831187030))) (node (node (node (lf 1543577607) (lf 92365419511838) (lf 1543577607) (lf 1543577607)) (node (lf 31339772813353) (lf 1130484879725854732) (lf 31339772813353) (lf 31339772813353)) (node (lf 778271) (lf 1153035863748902932) (lf 778271) (lf 778271)) (lf 3342663)) (node (node (lf 11678113930) (lf 7379508369780556333096) (lf 11678113930) (lf 11678113930)) (node (lf 614467) (lf 140747891458070) (lf 614467) (lf 614467)) (node (lf 136904835915945) (lf 936857585956028486) (lf 136904835915945) (lf 136904835915945)) (lf 116553870237712)) (node (node (lf 1400995) (lf 1135001672419639340) (lf 1400995) (lf 1400995)) (node (lf 630859) (lf 138004682096696) (lf 630859) (lf 630859)) (lf 16711999671) (lf 963865983540641827)) (node (node (lf 130304007577765) (lf 7822338331533634011208) (lf 130304007577765) (lf 130304007577765)) (node (lf 117112082825364) (lf 96766150508552) (lf 117112082825364) (lf 117112082825364)) (lf 3293449) (lf 92361661333520))) (node (node (node (lf 40133315338247) (lf 900815587817930782) (lf 40133315338247) (lf 40133315338247)) (node (lf 1548459) (lf 1130534357749841932) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 1153030366324899862) (lf 1876131) (lf 1876131)) (lf 3473761)) (node (node (lf 12013723795) (lf 918826689403387944) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289221) (lf 140748495478820) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234301610) (lf 7674737355146901635140) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 100066497314846)) (node (node (lf 8412490009117514285188) (lf 7527172397661583638574) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323589) (lf 1130517868967493702) (lf 130306155323589) (lf 130306155323589)) (lf 8121131113) (lf 1135006070465912884)) (node (node (lf 131403519221931) (lf 139651667968076) (lf 131403519221931) (lf 131403519221931)) (node (lf 6510256201) (lf 140746616111112) (lf 6510256201) (lf 6510256201)) (lf 3473693) (lf 954855485616750608)))) (node (node (node (node (lf 1204363) (lf 918834384642424848) (lf 1204363) (lf 1204363)) (node (lf 16308953267) (lf 1135043453861691488) (lf 16308953267) (lf 16308953267)) (node (lf 1728667) (lf 7674512145478718750734) (lf 1728667) (lf 1728667)) (lf 3457325)) (node (node (lf 11476787339) (lf 14227767326) (lf 11476787339) (lf 11476787339)) (node (lf 1024061) (lf 140754333843470) (lf 1024061) (lf 1024061)) (node (lf 7852564517) (lf 8560226089090658467876) (lf 7852564517) (lf 7852564517)) (lf 3375485)) (node (node (lf 10256777044238822162438) (lf 9297969755648862617644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4899528713) (lf 11812429880) (lf 4899528713) (lf 4899528713)) (lf 140203773485231) (lf 918826693899681832)) (node (node (lf 128104984289445) (lf 9372080992216517935150) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 140754334580840) (lf 1712209) (lf 1712209)) (lf 1153060609606779068) (lf 13691805772))) (node (node (node (lf 9463472261) (lf 14362001424) (lf 9463472261) (lf 9463472261)) (node (lf 99517749035156) (lf 137997836550152) (lf 99517749035156) (lf 99517749035156)) (node (lf 16980353237) (lf 1044913185855307790) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 112161729912964) (lf 1144050653250650142) (lf 112161729912964) (lf 112161729912964)) (node (lf 2089151) (lf 137998775926806) (lf 2089151) (lf 2089151)) (node (lf 15638257863) (lf 140750642249766) (lf 15638257863) (lf 15638257863)) (lf 94568939094032)) (node (node (lf 156136825651220) (lf 112161729380396) (lf 156136825651220) (lf 156136825651220)) (node (lf 114912455614601) (lf 17181311131) (lf 114912455614601) (lf 114912455614601)) (lf 66528305913909) (lf 954857689941966892)) (node (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 7305586267904576503816) (lf 14430134419) (lf 14430134419)) (lf 3219847) (lf 1335392))) (node (node (node (lf 2617434119) (lf 1144006672784883742) (lf 2617434119) (lf 2617434119)) (node (lf 11511308765289750364200) (lf 96767426265100) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 843877) (lf 82467130490902) (lf 843877) (lf 843877)) (lf 3211609)) (node (node (lf 44531361898509) (lf 9297969753449839362088) (lf 44531361898509) (lf 44531361898509)) (node (lf 1663171) (lf 96768030367780) (lf 1663171) (lf 1663171)) (node (lf 128108474212521) (lf 140753327489132) (lf 128108474212521) (lf 128108474212521)) (lf 1335312)) (node (node (lf 88255274378863047984037892) (lf 139649520484396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 17181925432) (lf 1679437) (lf 1679437)) (lf 16309215415) (lf 107214061436974)) (node (node (lf 130303739076749) (lf 117661166649416) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839052823) (lf 140749300629512) (lf 5839052823) (lf 5839052823)) (lf 3162383) (lf 109955994861584))) (node (node (node (lf 9740205138888510980100) (lf 1116988373152940062) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1564843) (lf 1130485979371716622) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 936838887815561252) (lf 1892515) (lf 1892515)) (lf 3178857)) (node (node (lf 5704425491) (lf 9298113868637915480104) (lf 5704425491) (lf 5704425491)) (node (lf 8412670170696942895236) (lf 10402332710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127639757) (lf 936856482417868868) (lf 139104127639757) (lf 139104127639757)) (lf 116559171977246)) (node (node (lf 30239321546759) (lf 112161863598126) (lf 30239321546759) (lf 30239321546759)) (node (lf 130306960629957) (lf 1130533262130511942) (lf 130306960629957) (lf 130306960629957)) (lf 17249018089) (lf 963870386754863158)) (node (node (lf 1071961176731410602) (lf 14227865684) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1549304248285167688) (lf 7674512144379207122956) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 3408159) (lf 900814488306286608))))))
set_option maxRecDepth 524288 in
private def p23333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f46fa8c971bf312946fc4dd7806237ea602c0590106000e0018c051bae316a602c4b900b209241ef811f023a17c43468c0481ab07b406a4e0d808e02da705c5490915374e7028dd29c130ce4273446d8d3a19f42364e07897a1392702cc7f031e3242701c47309c93806001811e810f063c63f408589de1442000c0850002021a6fcc33909c537c62778526994312ec293452f8972053c0c181ed05aa12f46f884810a5e11b428d85271941374e64f8dd318fe324402c80850ba61a7432285d70ce2185c02c8ca51bfe09246fc83e918b537fe0a78185030212dc0f68ca10b5a14a26fec5f50bfd37e625f82dd1bf137ee64b8339061536566ca86449bf30c346518339192e37de0188dd49beb00c46ea8ca29be7053c25c81849bdf053c12481851bde184a6f8c2d5029e12e40c28305048a0f742b74def8d3617440424dd3993631fc02d82d5097202142ec863f0cae0c140a785d70ce2185c0c18185048a0f740f680d718560e646508dd31bb937b602781349bd715fc6524daf829e36ba6f4c19b1921379e25a82490afa370c6c98dde9bcb176431f86870999378e33886169bc3076c1c080b89bbf123c2674ddd898215cc240852c9bb7362433f4dd9873232826ebc02d025a31226eac2d3093a0f141744dd38b5a3292602c5d5010602140648c051b3e30aa6c6c2dd067636326e8c1331891373e1e382e89b9b015c08f80030105372e0238da2980b00bc0158c04823b0b54182811d04ea194a6e4cdb100b61a140418dc78ce2175a6e2c4c500d20c326c0c14d1b01370e0a78dbc9b83053c0c781831b7f20640414dbd896a017c0c24dbb85ba0c226dcc14f01da09240c2811f0c2a09d634685f0848701b4185423f848609d411f4db78b0e112c15c85a91b6b347c0a44db386861294271417382aa01240b945178192032c42845138a2e11c428946a78b0a10dc0558c6909f60724353861f8d1e187a6d8c4b3099d36be30980cb030536b6256817a9b570f342124da9813602d2687c2c104a933a66758d0f19d633a2687c57b1a1d34a60fa85871a51057e0a680350386057a675c57d0aee33aa2b8c09b01a115b604d80b888f715b423d857098cf0af463346b78d6e18f613886410c7918ae34c862a9b4f13042d6856a9b4b078c0f581b7016d368e04d80b69b4304e405b46938d3a1a4a6cfc09b01a536760ab81b7004d366e00d848a9b330b540318304903b085c14848198a56174229fc065013d14ee29f881d0a76206229fc53d0a7e20ea6cbc0810c17182c6cac69d0ba5364e295867e8c9f193c34d85d09aff00646bf4d91836a07f26c7cb59045a2ad26c6c04505fd14ce245858f0a6610926c5c4bb09c90b9e16982e69b131a6c3274d878822108c1c24d85829a057a2cac5850b29360e2c282990b290c961698493064a0b9a6c0c22d092a00e40b040bf89260ca4267409f836a027c06840bb8176003c05f40e78756039a6bcc43d05da0e12656c2b5019a052a634c29d09f61662633c1b50416080a632c58b087e168a630c2bf0b5d317e1e4813e8b4311042d0459f8b16167a2dfc5d30b7b002c2df85bc861f01bc1874c5d88ba16ac610c6ad0ce50be625282f88bdb12540af400780ae016402d8cad18c632b4071805700b2001c63245c78b8e17b2003ccad00ae016402a8c5d1842001c63481fb0a5216b4636400780a632b402b80591aea318402b805918be001c6334cad9af2016402d8cad059e33026bfc01f01a5087e10f82909afb10f41c441478b9e051a6bcc053061f0b741f484c5061d198603a862e8b87170c33083fe8c631a343184c6198c20cdc6bc4d7b85b6055402880269af313146b84d7780ea1a02635c4ad00a20bf2325c6710c9501de1f4812a80eb1a74305400780ea01dc02b8059000e0f146354d75867a35ce25f8d708c2303cc14845c98b921842050c1390141001e0038001092612c42be84cf1a9e0ba26adc68d0cc117f66ad85fc9ae30b741854d6b9ad617f26b7c519040535b61cd86b38b96180a2e7c5cf0bf9196e359865a9ad71abc3394d69821204340134d67887a0f4a34bc2dd061d1a2e15182d08bbb1a5c2ee45eb8d1a17aa32fc6970d1517a632f85e89acb1a743224d638d161a5c3234d618bea19d22e5c5cb0cb51876351861c8b9f173c6afc67308b9357635086749ab71abc34f4d59841a0b426abc64b0ce2183a6aac2a31a79354e1ff8d518c8a197e34e865e9a9f191434e86809a9b04e40694d4b8a7a0a642cb44eb836a07fa274c4e908de13aa6a4c47b0902148a6a3c46f08e2148a6a2c1e10522056c10982349a8717343544d41814613e469e4d39852e34e269fc15702b20a4269ec1b503cd34ee2c582ab0a16168a696c5851a5934e62c2843b0a7a165a69bc5cb0bc6039a2fac6a30be91b360b182a703c11b2636686c9004d34d607d83d49a67085c698c1b5054e0a42697c43b027d1f7e06687de9a5b10ec2cb4d2b8c1214ae34d86128a5314a423c852a81af035c00b80d89a5334a42d546b38d1e1aca694c6b30c4b1a3c31246218d5e1882693c3bb07a91a8635186a09a4b01940694d238d5e17f2690c14b1a3f1ad4302c6790c091ab635786ac9a3b0a9c0f145cd8b9a17e268dc0a70282178607385f50d46178241ac835128202a44014835814e02b441a4d19889211724f9c3a113e5) (q (ReplayFast.packedGroup 6 0x353c2644dc58afe32326e0cd471b1536f625d84a309c9047625c82d500ba053c076803b0b7a030c08e4daf86c20c926d6c4c50d2d36ae24784c89b27017c6c94d818c7617ca6a8cd5105c915e62488579099d317e01b8c5e9a97127417446a38afa1342269c6a319091346269845f09a10c36034830c9a7712ec2734d2d82660f521adc35b01412ba65738ae90849346e13a800a995b0d8c1734c978946139a648c5bb0c85322624984cc990f301463f4c698946138a62fc36306491abe12285728d4f36bc0c146a39912064463d469d8bd6002a186c4bf06191a6e2178c5e823b018408e469980b23702348c3211b911a3e0c78dee8d1b0a6c68d467980c61a32338c1911bcd19be14e86a68c270b6c309466d863a321a335c4bb1bd5119602f846487b7018c1ed45ed829a17b2334c58518d105860a6816085cb0b4c17242eb85a60baa0c0c14f03010c1616a83048307053c0c145a78b0e169a2d4c5870b5119062c28d4a8b2f16142cb45998b0a16622d5c5870b5518fe1948de881df190407746078c82181a2fdc6410bf5179632085e48c7319e431c45d98c7e17622e2c6710b89195633886548cb31a3c32c45e38d1e178a298c6990a61189e34c86268c6f1a8c31b45c18d46170231dc6af0c7518a635786288bb71a742ed45bb8d3616ea298c6910a61101e33784068ccf19a420346658cd6101a31dc665080d18e633684068c6f199c20342718c7609c22f3c63904e1170631b827081df179c077400b8b82002a2ddc5bb001517162e2800a98ff018c6f9424385ba090a24dc1551b59057e24d815e8b43162c2d04c6b88ae32b2630c1971b01316e2c68c6085f30b6c17c40f9826e03e22d7c58d0b5d0d7616f835c82f705540bd417982aa05e20bac15502e905de0aa817685f70b6c17d430185b60c0227bc59109ed16762c5859c8b37162c2cd430d85ba0c32110c1590441168e2c585a298930a7c69642fd85b60bf2185c4c506151a1e16d8c6a8cc7110469d461386f20bf2001c6130262000a0f5c3291bb1061625a814f1b9e06120f2c1e504ee07aa30cc33b1ae117c61948daa8007184c62d8c7f00be312400184b5192218640c883110be20b746e286128c33316c62482dd0c26000c648857d18fe053c25a8191049236f430c863f0cc61a1c05f84cf192e123419d8d8d07820ffc6e2c3dd1b8937fe0348d709bd300ec6d54db9898635c206cc4a901b134ce1608d328bf317e413886790c7536be31f86189b2706446d74c498c2604cc6244c9b9b261332624cc490006326c2598c9118fe06446dc81310c2536e662d83df1b71376601d80bf1a9e36aa6e7cd93099d2f162de86508c27000c5e28de9178a000c19a86129b570b4c2498dce994700c404145ef85aa17ba309c613025a2f1463f8059000612d4648857d1892328c6154613978a3244001857d18b6015c63f82491b5e184c34d862d04c1328e2ec863f0d0e328a1e7c3cf1b55328e00184cf0922328a174c2d305d137460a781849b5f053c25a8dae994b13046f84c9f81ba0202643c4910aee36c2615c02d01052bb604e842495d713bc2d6852286170b7403783e906190c2602f8db885ff10f41ea40039856327c25f800306220b7417f806906150bfe643801b001a32945e28c9f185612fc16e800306222bb4575832b192e129417f82fd087a0c241f083e50a9610941ac848a861330ac16e8c9f00060c441844ca5978a000c64f8ca5094a0cac64b4ca59856327c25f80030622138a643cc2b00060c446b98c9e98bb112c62e4c2b993632946e88bc500ca30ac64f8c8709763762643cdd1178a326c0018311193e0c4c64b8c87094a37ae0d184e69ba3326c18f80028d131a743444ca59936000c1888c9f063e0c4c5e28c97008a321c0d180948bbf1a6c2ef4635803e036a2f8cdb91ba1175e357863504e1000e64f80030be201a45e2806f00a637ac2eb4309897e0c222ebcc7f1922063c62d82491bf2325c01880830bae19c430b8dff194937e625f8df88be3000c2f88c9e9c2303b41e3803b020922260fb829084830a9c12045f19936222463f84b91922019c62d824905aa014c2f8468d87be1a326ebc4a30109222664d80531bae01ac63f8deb19222f146158ca30af604b465184b91922312411f802d046222240668dc08d1b0b543464dd798b62f146488c9b05aa014c1ef8c7f0d1b063c25c8dd707b709246f9400380062f1464f83db05ba12fc1a0830a87b7000c5e281310d190f5e1eb840b07b5381615181e08d1b316c64d8c7f1922092425c806105aa17c61ef83050ca61a342f8811f01da37426fdc2db05fd375e60283049ba70a140fe45ef87be0c12297c69b0bdd000e64f8dd300063242043c0470225000e043852f0006375c62d84bf05ba0fa41868339192e12746514dd78a5e000c6eb80570106175c338861718fe1196232845f1b5f09240c240d985b6012c6fd40039c0a326c297845f18fe3244001805b010637042e881ed0d3636bc06c8c2a8a5f37ac2974df589da13f2297ce050a5d378e23e847f004d30166f186548a5f31fc2978c9b1bae37d2297cc9118fe01642978c048cfb0164041452f8ba617642eb869d0c7e19c433e86570c2e14ba322c6450d3a174c0414e0f85ba128c02583391bf70e0417e4dd785ba12f46eb4df580b2020c2e9869d0c8a) (ReplayFast.packedGroup 6 0x4ac1228b1f031231fa304ca5f02aa2b7c57d8279051607840c58713014e1af2042c1370272378a000c1a9002a004c0008187010a128c30484e709ca0cf45938d4d121a13bc7058522921b2a1c1cc8b368c130a2c14084bb097e2cdc0ff8b270c120be2042c001030e06a404284a309ca036e2bf8b3e810b12fc06d8085164d036e1458281027212ec0ff80da918711e428a42f1897a139a000c001164600a40d484a3051609e417884ef118628e4021804103c22b7c552851109420f1c1af82eb0c9a17247188b1e918700044618b228e730cac39c42f180022c8c1788a3911870cac0148a5f1cca1ce62e98d651bee2cea17cc399150d0bc60008b2314be0a2c13c8411083e010c02081e1154a0f4c1e38b3705160a0457d81ff0c122a1c0f8890d014e2032000c1a914be0a2c13c8051008a078456f8a3914da0002042cb2b07222a1a000c00109460bc41a1833916562c9c1c78085166d00060228a39009e014456f8411083e00041bb83d505f100060148b2b01c60cc400085d300ea2cec7278b1e835306a45998a5f0e722c8c0228a391cd20c4418f8335118539a60228a3900a22b7c0148a6d1ce6057a536c195163d1ce652f8b33035200a424c873903862b7c021804d14722a941958e690c9a1764053807f00b22bea461ca6d165d1ce6208842305c60e2c52f8b3306ce06a413c828b03ce230c026873896cb016c48cc0e300fd1ce655282e30822107c39c48c38822108c171838b14be2ccc1b381a9005209e414581e7123228e456f836709322c7c0ca815f1186183c0d7864b05ce0c4418b8a6d9ae62c9a48ccadf00822a9448c822d163d246613c8287123124f602b807c923308e448c473987a60f1c49e46098272036a0d4c2790516079c2118137082204e45998a5f14da2b7c0e181a907120e2c16d802708fe1bbc57d8739030e3b0c0af8b270c1212e4031852b030607b406d80cd150d1ce657d847f08ee1c4c0c68e49165d06a656f81c3026e04e439c836506ce2cac59182db004e11dc57d82fd068a0d0c51c81a903161c4a536ca5f166609e414581e7084604dc208813902aa35ec013838b16460d9c39e80a70da51ce609b81390e721cf40134a6794da0d941b08a6694db29b41b38b649d8735c4760c33b067206a275fc43f1d7b0aa42cf4ebb815a0502418c3f707f220c275cc8371d6f0fe44234eb585c20b741f5411182220f5a759c44b0b0e10bc31b4eb187760f4a757c2db05be0e0a694c1b301960adc6944ead885e081274cc2b31d313aae1d384490cf710bc10285e59ac211720e5c5e50cf5071e0e58267038d081614d80a702810806102827f040134a628e8d288cdf06cc3374ea9877e03e2753c2b908b216aa752c45b18b53a8e25581769d4303ec11e46b78b0e085435b85a89d3f14d40794d6f818235ba74ec17d03e53a6e10a8259046905d60ba84ab0b453a6622585a88cd310dc334436986ae0da2228c4510b513a5e14c85410b2d3a5610b823c9d2712a46fd4e91821e0f52747c62b0c0130e606b8c389d1b12ac0bc46b387760faa1cec6b30739348615c8d210b513a2e2628dba9d13028c0ad81e09d0f14742d5465b8b56196c1ce4e85850a078a741c3bb07a13a0613f81e29cff08a42eb4143852a10c40568103028539f66a38d3a98c713146ff4bd1890214322e5c0ad10d50e6e2e5839a81cf129c0ba40ab8156031c0a580e7177f178c3014bbd98c62efc031806117792efe6318bd100be2efa631c05700b2016c631464f80b20c7c25c80830c9e0c126a9c3c70076354c1744e7b894e39e60218176861b0d041864e09894a382273bce4f045e1982681c4a51a0503d607a80269ceb12e40c14e6f83da09141ee863481e703cc110463580d618d40954845892a00bc2e985d100ea14ac2f68161108a0a540d98e6e9ce7183c6e38e659cca020a737c4b500b221146e88215055e39ba738c2af036639be2e086238c4607d2736c06d1b71365601886451ba930ae0168c2b1b2a17c26a5c3cb1a9539ae25a857d017d39a6016832b1c49398e2568e629ccf12b40288300993f00ac02a8c9e9ccb001c0004e6380a237ea730cd890bdd379601584b101c637940404e5f83e2211272ec1cf0521395e19b8e569cb701ac0694e59894a0d0c72bc04b0c2539562528e329ca7174403e4e4f845e393a728c4a105cd38de25f8e369c7712dc01580dd1c75393e24f81609c9b17640414e4b894232b2724c34309cd391e087823c9c8b0d6427b4e4383da0842720c3630fe91986330825e9c7f07b434c4e3d896e01640708e3b83e2020471cc819030538de19e82429c6b12fc2734e3386720bf2718c03b045a0582717c05f049237426bbc03d062a05846bb8db09a7b0a9c69e4e2d821e349a715c12301f138a625381769c4f00f42508e25045a19342e481609c4b0f1c1744e2387be0c641824e21894236146ab82e89c3f12b40bc4e1d8d6e169a70dc045068a025270cc4ad02ed346e0768d1b023d385e0ea81768b8717bc1ef85c30ca52f16076809900660b545e285ee9c2b01a46b94e1380d20d0404a4df3808a0d1c04a4def83aa02d26f4c1fb0ae1211625a819303050e3602c819318550e1e1c3840d0719035625c80630a5603540c14841908221141f688388bdf01842f74de7842e08e26ecc1bd0915373e6a784d09b93))) (q (ReplayFast.packedGroup 6 0x1dc5c585bb149235d45be805b14e62c4425c8d4d152e0c9c40cc0dd0fbe38e2234c077171635d45be8139103211a45b684a51c9212ec5d0839901a62a5a234c0771716108c20882e308d1206603b8b8b0b7629246ba8b7d0822107c72c8b6d062e353454b8399174212ec27384a7174a2bc41e883c516a60654475468f894204e46c28e31037e2ac402380b4864f0c7c52483271be60c4c5b645bb88461044193845f1be611a61c583ae88bf00fc04a4327851609e409c81a1034600040f1803f016901de3478a9708be0c9c03b8a73009611a419d8069010a35c2234c68f152e11a45788a49005e038402a85bb16a632b404085d300ea393c5d245bb88d228a45784327873e1044211838316da1a3c54b846915e201dc53985bb1b4206fc01f8a4901c20c9c02a8819145306545a94819894200f46cb8d848d1f11a4578807714e60e7c211841102722ccc2dd81bf103201b434780d116da0e0c0f681fb007a12846d08ba1162200fc25b8a4903160164471cd2b1b0920665998819108b07ec06b481996fa0e3c5d0468f80ee29cc02582db073e2ccc2dd846915e204dc09c806d01a2009c0428209162238245cb818d0e4d16ee2118411027202ec05a804b070511a603b8a73009204e46f78b3280ef340c5888469149216ec40c84691492038c03b8a97073e108c20880a3071204dc09c8845172e1a3c0d48d7b033e39045b6468f80b201b4035868e908b11a452480e30056016404085d31aca206403b8a97073e108c20880a3071204dc09c84c718be2db46bd868700da0d4a40cc469149200ac071807714522bc440c8b970666066424a8b1100b23794422808090332c44578881916da340c14580a304f207a42348a490316238a681c469195b0cc452448e388d2292402c802b01c601dc54b839f084610440518389010217442958d890fda0ce45be84b918fe388c1828183048a2b441ee882983da18d240cc469149200ac07183271c9619342ec8b1100b21b3e0c5808088d301dc54b81391a49024609b81391d8101de1cf84230822028c1c481370272026406f807714922c441c9839117422df416e84c300d211a46b88b6d068200dc1b18b9718be191c2ee80af037e024436780268123010c767809088d301a40228829067611dc17e445f87222df203bcb110b760cc464f8819013201545888393174201dc568814f00560e7c211841101460e241408287193e174c6b2807507222df459984c308be37446e18469172e16f40768ab116a609546568af1033e3824471836316d932b61cf84230822028c1c48e4b1c9e2db4681804f1c65117e1248b5280ef2c4401580550bbe0cc464f85d30ba235941c88b7d08be14ac6e8824500ed117e22f84b5172e0c2c19c8cad16d901de09b839116fa01bc03b4e399c72327a2efcb110b77063c5a940cf829e177c29581830302033c23481170b753b3e0c68af09d9b11640a54ecb9622064c5cb4ec9891e064c2664ec788760a7c2cc4ec5887616625c0c39307222e02347cb1115a22df45a98b8b09720c6c347469d8d3a04125bcc3df0c9d2da625c83088cf3000414584190502107c52f8679150e037451c806700d22b040fe8b2707d60f7c446496f819621e2446cafb15820a041438b1f04aa092444680c712dd19e6032806d00d628e45938afb15820c7c33c8b1e96c32d841948b7896c32d8418e8b6896f30c4c5bc4609895201141a286089d870f7c3d44ca189de3282414c13702720b6c02280268feb16c42cf47ed905202b43ff409181221fd405687ec9d83055402180269a5734ac0c14a5b805e00ac52d4e658976148a391c3c50e452cee2608aea8e2700ac73246bd80b60c12000ca5f00022cbc58f86bd147200ac0cd83351cca371c34287128e6f12cc05f47138afa1c4c5918e6b15f51c4e09b81391af62b7c24a84cf096a2bea35ec001165e2c7c2be8a5f03520a2c13c8737167605540f08adf15f6069c01a8495032e12d438d84cf0e261a0433f80ad1aca1af41738b2706762c8a59dc001165e2c7c0d48737167615f409b8139004e0b6c16e8b23164e124c0998131154a2b041ef8d5296770114021804116462b7c55281971c4d1cde194873706220ca41978a6d96462cac3ccc4a90c111cde0228b228c130ddc17e400194be108c09b841102720004304802705b62c8c39b8b2b070a0d8c16d8b230822107c59d83d1078a1e6239bca5f027204dc0008609004e0b6c591803705ba2c9c24180850352128c1458279062629b40f08adf0a2212841af82e70c9a176439b8a391ce62c7a39bc13702720d2439b80a70d9139ce02d8e69832a020a536c2dd164e0b6c591803714da0b7459383491472016c16d8b23062600dc09c873900fe03740698a869bc7063c0414a6d8626139c0c381a115f628e403187390105182652f815515be00d413c828b03c2121400080850352128c304818714da0c44288835f1bc62cac6c38ec1068e2c9c51c805b0d7a038c2e880809bc70c440aa8adf06860cf45918b2709421af432182e694db055413c828b03c2121425184110a1e138c2bf859e8c13000404281a909461824486c31109cd18263048a3914be055456f8afb04f20a2c0f0890d03122c7a486c42308221c4c38d80ad068e0d241c2871e8d7b2bec03184b902aa2b7c09b852b1b1217bc1828ac107ba) (q (ReplayFast.packedGroup 6 0x2e2c02e80ff15e2021c5248349172e01e40cb8b5280f3017403b8b8b010e292419f8b7d06922e5c0678b6d01fe2bc425083110352359434080791b6106a602e80771716021c524833f16fa0d245cb80cf16da03fc57884a1007a0c4409b82e91c4a0f0455880410226088c5a9857d1aed021e0438b7d019e2db407f8af1007a017418881a91ce62d4a0d4c05d019e2db418881a8810f033c5b680ff15e200f402e831100ee2e2c19e8b9703320bdc0418327156203fc57880771716017419e8b970332033c5b684a1007a0c4409b85d31aca01d417482e702c217b41e08223010e02b4539432781fe2bc403b8b8b00ba0cf45cb8199019e2db41888c2b05ef014c02a846881ff033c5b6805d062201dc5c580ff008601345248ab105ee2df419e8b970c7e19342ec838d16210bde07f80431492016c006804914e600a402e831105ee01fc06e846885ef03fc02e80cf16da013455880290622174c6b28d4b174904762538e0681ff03fc5cb805d00ee2e2c19e8b7d0692292418880cf16da2e946fb864d0bb2016c0188b531bc62c4207fc155019e2db402e8077171604dc20c8411083e04e407f8a49067e2df45d283d1078a0474045812f004e2b4475a8ec2823b01dc5c5805d01fe29245d28577019e2db419f8b7d0966124c0aa8311026e09e41438139156200ec71281eb0c86061c6c485ef15a2019c0138475047a05e207fc0cf16da131c0aa805d062204dc09c803101fe2df416e80271d96014c0d4808281ff033c03984c700ba0c0c1a840cf80ee2e2c2de8077171601741a28a4900560cdc5be805b06862e5c18880cf0106371c342866d1749033e03b8b8b00ba0d1452483431d9501e62be8b5280bb017408e8079152e01b403280ce80f3047402e807915a2019c03780cf94920c7c5be407981fe2db402e800d00ee2e2c0678079149200bc0158af114e612b43094079819e177c08e80ff16da01dc5c58079145229245398033064d033e08e80ff16da017403b8b8b05ee033c5148a730cf20374524806903462df418e8b96819f0bdc02e808900ee2e2c07f8b6d145229cc04c82f7030e04540608b11023a01740298a4900e217c42e880cf03da07c45d084c30a5236ec19a85511b662e5a2f8c05d00a601f22efc05d00d22df408a8b1108320a04143841f07d62d4c12a83df0492208a17bc05d05ee29240348b7d05aa2c440a780ff16da014c03b8b8b145229cc04c813316a62ac41ef82491a350bde07f8b6d00ee2e2c17b80dd0b7b28a453942f7822a0174060807300e203fc5b682f71d9612fc70442f780ba2c4407f8b6d00a601dc5c58a2914e6026417b80cf1ca50bde06687d6823b0bdc524811d01fe2db402e807717162c442de8a9700da01ac5148b7d15a229cc0158b788b7b2c4417b8a49023a03fc5b6805d00a601dc5c585bd15a201bc5be84b91452206453945bd96220bdc524811d01fe2db402e805300ee2e2c5148a730056037464f80990ba21f7c06742f7823a01740298419083e01940348067152e2c445be8ad107d612e41ef85ef112620b432b80c70d4d047607f8b6d00ba014c03b8b8b0bbe2924032806900ce2a5c5888b7d15a228a4099814f097229cc5e28ab081ff03fc02e8419083e0bdc524806500d2019c54b8b1116fa2b441f584b907be17bc4168651023a0c9e0998ab085ef2c4401880ff00ba014c5a98de30353174c6b28df7174903fe07f832b14910536253819f09cd03fe02e806906262df202ec327172e03fc5b6832900ba29cc1938b9701fe2db40a68d4d152e0264249803705a61044211838b051609e40d48a4901ba1fb436381e9009a05b45588817020603f41748055192106a60a680ff16da1044211805d071629cc1458279083e010402183d3156207a41e389d7015a24d20a6cd4d01fe2db402e8a73064e2e5c145813704f204e454b81a9062a0cb45be8a4905ba36e4013809103d205320d4c0ff16da01740d48a73026e04e436480dd149202540c3819d02662d4c5788e27156103fe02e8a73064e2e5c145813704f204e416d8d7b03d203fc0138d4d029a36e45be831d0d92029c39a414d952e2c4414582811742081c0f886c1014e1cba07fc05d14e604e409b8d7b15e20c9c5cb8045009e292455881990be20bdc6a68a97066a015406e8099006a053464f86cb1056174c07f85bc8be30114524828b00ba09e409c81371af607a45398327172e353454b80dd066a1fb202ec327172e01dc5c58a2916da0174014803f0092011c5248af1156206642f88077171628a45b6864d0b921a3c5a9405d864e2e5c03b8b8b16662df46dc8ba109620b745148b6d092604dc09c8085016a009c12181bf1622055454b8af100ba07c401e818d11c52cce1938b9700ee2e2c5148b6d092604e45998cad1a060d7c69280b5037e0754578803d1ca219342e48d85030e066422f8a489a4b32b403b8b8b14522db42498029007e01241738a4915e2193402d81991c99340e6568077171628a45b68139016e00fc024804714922bc4558805b033230aa514c04b145132b603b8b8b06420c545248b6d007e28a61bc8da08b770a2c13c8139016e02ec02481e288d3353454b432780ee2e2c6ba85bb16fa292423483271cb22db418b8031075e0d7c5998077171639645b68187033e2bc45a98e511aae1a3a193c469030e) (ReplayFast.packedGroup 6 0xda61d18368958306e47224abd81f60f5a55dc45302952ac60248e16954f046c2298148954b106c1c14aa385da2a5e08783d6951710ec1024a8785da0f5a29cc53908d9155e07d8d2e8a9b15342ab848a81570ad40554a8380a202d2540c58718b91c5e18a87168d970cd43654a73896a3b22536c0591bc5298e18f8e7294bf12c46d5431b893e0c6a52dc4551a5124f6016893c949311646904a45832239aa1c6c335071928f62528e4880c301847114a3980b2397a51ac03d1c4116260258de08a6316242984a31853620b2228c2b308a1276e154859c8e730a7c39c49d780c639d2219c4331d2d24d61958df6807700ec6a548e380a23862449c1a11cf5126e028849a911b1ab4411c459104520b621c8eba81b31a1c06c81e090470ae42d44819853e10ec2fa8ea1027d205e1548e468fdb10d410247df88b21ab42d4473588721cd2074c14b177e03a234ec09900661a723d3cc210b511e6616081fc8f030d5c2188406882710242098e908eff0a9c742823a8e7310ec0a045a18a16168239ac0a902810dfe2a78e0a86e30dc41bf84248e2f00c41f8c4930966020c34885d30ba235946c482e907e21af238ac02f092a1a42365c4931bee15dc6e446c7868e385231fc249185917b609b81390bd90cce2618522863708cc0b042f9801a35c217bcc9b0305036e29185511d15021e1248184810b01ac095405380a628e4363805d010a0c4404380011b4218fc1c0831a810f022c042c05d0832107c04280010cf201a403383eb010e2cbc5938ac101b60f7c41640db96c218241978b2a810f0214000805d066601a417c40858d8e017417b80d901b6021403480650d962d8425d80868d971b2c02e40db80ba1b1c06c863f01b61c540d380948e2b1b1c02e863f00d22d8418d40db80ba1b1c6d08139016a142406d84e28d9718fc18d46c98afe138a363c00d007e000231fc13903be02d218dcadf164600f418d42f9964e2cdc03282f88a4f04dc09c87150e2e009a234c01d1b350cce00d801d094613bc25d848b09c61524291431b80ee017409c80b7016a0d7c0df81df15be12841738d571b09014e18d8b2b00ba0ccc5938053071e2cdc25d8aeb167d0c6e02e863f06662c9c18d805300ee11a459182f700622c9c02d86790e720202234c3430f310c6e1888317063629b2199c63f00ba0ccc198832b16561a9c591433388d201b45438281051607f457d805900a612fc03b805d0666297c71d86c6866711a4140828b00da07f457d805900a612fc02e80770666020c2e8852b0a4e1b1e6f88b3688d30b7431f8afb00b2014c03b805d026e04e400080270666383c0aa8b2315be128419580830ba6359403a8e511b0a0d7c234463f801a00040258b23065600340008047154a012456f804b164601dc7138b1e864b1284718405380ba014c192831101b218fa192c325165d17b60aa8049004d0c960298325001a012c023807716462a946cf8a8700aa30aa192c0530d8e1b2402e8139016a17b46ab83248d93368402946c780a60ccc02e432586be0df41c08b2b064a2c8a2f6c07700ba06fc0ef85ed15bd0cce09c833288d306fc05e4333805200c40178b2315be0e040ef80bc80a72bec199805308d200040358077164e2de4560433380a60ccc59344698056297a199ca8705020a2c0fe805d0732329459b41a989260b9a029c333000206a4140806d051607f4006807700ba11a4353805315f51a9e19b879880a72cdc52d800100a619e429386171b8e020431fcb2f065a2c8a293c4b7030607c454341a985020004036828b03fa014c03b805d066611a40d48b3716462bec5438b2f14be0cb471d41a9866e06a2234c4ef0986149a199c281000201b414581fd00ee017457d8a87165e297c595802b066638f459b84ef098614942d68b3e83530ddc343407780ba01dc0d48a3915f6063c58f40e7809211a203bc05d0c7e06a40c380e70c26013403b468f80a201da073c1a9030e09e41438613047a075c073463f80ba06a42f8c5f1148a28d40c88a3c8c2718fc5188a35031228f22f8c5f10c2518fe31f8195031e2b6a31fcaff03162b8a309cb4f03262bfa2f8c19b031e2c32234c4ab03be05da0d4c131026611a42f881870c261a9c1a383410832107c1f5818705020a1c12a868f0c7e09240c481a907be022c36341a988461064208841f164e06a457446c7826e04e43bf8781004d18fe20f841107a604dc09c8aa3160e18fc58146a7830e17c430984a3012a019403486a715062c1c57d866b07322c52353c68f0832107c1f58287050209540c3828b0492062435381fd164e2a1c1ef888d10451a9e25181a90cd62b9c540839915e51a3e0c38abd03122b040d48aba8c271a3c3098afe8d1f2a9c56281370832104420f8139068e0d041e98b4307d62d1c31fc3c707be1ea43d3808b004d184e562805f029e2a9c20c841f012a01940348a8b07d62d1c1ef84b90c26182406c8b4b14c60c645e24613954e104420f83d316860f1c18989da8be3061c04784bd192d177e2ef8b4e88d3061c2348b4f165e06a42efcaef03122c32234c46915f6064458f45bd86960252234c18703520c9e1938197031a2bfa193cae303222b6a17bc37d1b4106a6021807681ff128c71a40cf826e04e42418485004d021e5958b81150d01e6260852680ef075c751405d80ee)))) (q (q (ReplayFast.packedGroup 6 0x287415a8af30bfe17d44e3821700660a9c2d08ebf13fe27c405484311d4204f20f9c8af04ce0b3c48181f31439180e15389db03ae08ea0f9c033054e16841588991018e2bcc0be85ff0c0617d431289f103e61cd2300c2a713b6141c28081d70476086c2c08427897a122a133c8af04ce0a9c21382c9138e287422c82b9120a045464b442785a20aec4e342679206099c2138aeb1491153e25e8e030ad5109e4cb854f1441099e01982a70b6e198c2cf82d1084e09f411e80fb026618040608a1d05623b342ff86030bea189409f8bc504ce3a744be4bc5815204f2300caeb0c012ede14f873491cb0a7c697403391ca00cc13e8bb7054e058c6bd81a4976f00cc15d8903138e23941648ccf196a063c1248bdf176704c463848e5858e00ca42bc12f047917c615c845902ff36d475340338066082c28b82a70066082c1688a1b02fe00cc27581b503fa2ecc50d85b90b1a147c29081b503fa01ac4828065003a13ac42b88e51b1617c459148e5801a005c153816f03c6078428480b690af215c47282b1053e2b6c5e285fe976716e40da82a70b1a034c6a68d9f004607840b78d288bd30ae468f417f854e082c168817f0b6a2ecc45a89cd0562326c2f44bb389d614642f486ad1d4e22ba482c21704a9232e14f843b18411f7e6b78bde8ebb1ab42284759976e2fe40718c368d2f28ec315cb2103362cc212dcbb71766037c5ec40338066096c28bc163034a058c5d0425b82fe096a1fecb2115fa063c51d425b8066286c1fe851712e221ec46582a705a218ac4c9825b0c7f2bac692462b8b6a265c44685e988760a7c15385f30d3e34bc39c859901f6028c11e84f9050a079a28bc2a705a2145c472888f018e035c3004557818e292228bc5570a2e17a40be8bcb1956066c0ca8cb118f605bc7034601985a2edc0c78c34813f027c2b881e68bd32414692843b053e215c15780d70c7e05142ff86a10af6165a2abc9031bc62f2c655819b0afe32c20f7c24703dd0ff6098803307fa25c406b8aeb186a18fc61143fd8066035c1fe45178a2e031c2b7888f0a9f05f412d8caa87fb240c6f18aeb185909465af8b9f032e2be2019c17f0065093e6988c1082ff085c12a82a7165d00ce6f28033059e05fc4e3424b84b630ba0bfc17f1321073625e856a82ff378c65e825b1431021615881450c061804312862b04a100ce1078a1b059e37940bf89910aa216346f1808518da2c6c2c682a700660ff409a40338a9e1544099803307be1a5c660408596360a9c0988bd5010a36ca0bfc1cd07ba088c6cb85e90eb21d744b8899710f60ae414f817f18da1f7c2f98557006505fe14f82b902fe3784124824b022e292412785f30d3e1ce46248d2f07921a722f4c2a71bc631b458e8b1b006604cc1fecdc31b6500ce2ba8223189608fc07681d5181200cc66383c9020a17a41fe4d97822a04c46cb8de3132e21ec6f0c2b908b2325a6e4c6050d6a208a6cbcbd51b66075460480dd1b2d07366f78de11bc632f458d81cd1b66372411b8134839b2c6c58e82a7026608fc0e68291043615cc25e85809bdf04c41538de11bc62f5458e8db3163602160ea81cd18120a4406e8219010a30ca6f2c20f1205378e0be89c69bc325c44c4899710f6376622982b908a2046c6da4dc9854e372414881cd04753726529818f1639370e0e68237052107be15781ef1c3936e607d81349b6732f45ea8195190536c628c85ae9b3700fc0f04c2f81ae30ba68fc1b503fa13ac06085191a3e3b326cbc0d7186535ee09982389aef17d409e4d1f9a3e3a9a694c2c51a51352e1e28ce48c5310dc1b28598849f18a435688231a96093a6b8cda303f935be60780dd1875358e6fe8af29aaf058c11f4d4b90f605f442b4d37821e08fa698c0dd17cd34ae6eb85809a53148428f8b229a4b035c61a41f384ce07ca690caeb1885346e69180c7162a10140a54d039322282c45789f1157637f439a494581f6043c4a24cad8552168a4a2c13f027610d40538944994b254c3f689fe993f11547434c9b9a462b6a64bcdb51045102e205841b071532460e28c5d82b608fa615cea71ade3b32610c5991a861ce25e2c6a10bea10ec39c8599014613e469e4bbf8b2206e41484b159a46188458a85d695e711645794ba580ca02525d0c133047d2e5e0b7823e971734dc3014b81951624aa5bec163034d2db615a814a84df10ec14f8b53027d09460f9826f04a12d866618c79049233b2588c0c908ae2c4255dc0c7056a2aea5a9cd4318912d3e30f85f693831cd44e04b4b85da3ac227ecd6309f92c1e4478457111e2c1c0a54b47847e238c1eb43b78c0e0edc3c04b43854e0a1411b81e0966f085c40c4b0d850a09dc1458b0c96670a1413b823a965f04b411e4b1f89c216023dfc7bf163d2c9e10c802696470a9c6988d3f0436122a58fc7c309152a9621e82ed154a0f4258ac1f304960512588ca8b056217cc691814a8ac70a7421b84fb0b321aa42e6882c8abb158c2ae4b0d9a7e37641484b078192223a581c0491c512bfe75a848a95f7086c1484af3818e052a578c11b0289279e39a89e68adf264c06388b088e711cc237856e95df232c635885695d7032c064887a95d3264c63588b095cf012c1804ae38762337234bc0690d2d2b7e545895295b7032422b814a95a31484245455d8aba122a562c0930359) (q (ReplayFast.packedGroup 6 0x28740d98603027617fc201caf3115d089e0d986230277029c2fa813b080608120e2c2150bf220b209dc29b0bea18742e0813b044e07122b7c56f1435247627081ac9167372410682b908b2340c0a480c1022a24743cc456f92a62c442b788b2923b0a14687456f951617ec35585530add22ce54585f3115e223450e461b853e370a300c21d1a1d15be2b78d7a8bcf067c2c045958c7a1aac2ca456f9a722862202c14512050a4e15c8ada84e3351c0bc4145828a286a101c4a702f1051610182cf028a22bc6bd8271143a16d450c825d0a7a3332138c88d0be62b7a0a2c203059e0b340a28293057606d4138858d0b6a00cc4d78a190532097469c853d0d4a1aa431385cd0e72028c33c8d4484e3051410182cf059a0a4c15d826b915e07d450e420394360514101820b12a635ec0ae8a8b0bee187c2f98d23014e0a7c1354203828a0a4c15d82d104ee0a8c66782930066080c2a98a21135d09ae0e2826b15b622ba101c8af040610144ac888d04e1101654585f31a46340c50e42038182080c28c8271178a2872138c29f006617cc34f8a8b1a5e3124118891c83eb06d462e86b10bfe30aa0a2ca1b052605146bd81f513220b3c13880d71a4109c62b28299115e378450541f583ea26445758a1d01ae14a428e8c4083eb0a4c6bd8991136615ba0a2c293057600cc13881f5136226544ab88b3052e18040d980c7056a186c30f81451a46084c0a584050bcd07d64c8897d03ea16d450c89671af507d64c8897d057615940fa8553115e2bbc4aa825d199d09c650d829305760a8c1688d7b132209c42da863f1443097450c42718b7226cc31f422b853e10ec2c285ff0c0a1a842cc8c4909f208ac0f381b104e126ce30188af053e2884697823118921a7c6918abb15e626ca510c5f31a4a348c55d89b38ab2283a4b3c25d0c7d24ae25381e48c4b30bc20d8d7883eb00cc4b3891d0c4a22140fa8a8a8c0305745a9456f806615bc4d8825d143d15be14f860104ba264c2b788b11442180c6e58ecc8c0300cc4b389b30aae2212149c903181600cc15182cb0c02302c15182931a8236c44958b8102ba029c2f985f71a46187c0e2826b160d36c660582a3059a0b2c6a08257199d3506019891d151617cc691803313462d3c44246019362272c12b860083eb06cc0fa85f298db31742ff8b4e9817302c4814435852e10d4081813e98bb0a7c21d85f50d423502605cc5d143518064d889570c02057460581731909317662e89c698570ae46154c5d98da0b3c6d88c5d1b6a348c5a788ae954f0ac45534db5853e10ec2f9869f1a831ce46a085989b6331b46d8875e98db240c50d8db5057a0b441058c6c9b6336c44e34de380a2387a6dacdb5138d378655d8dcb8bfe370e2fa86a11a5e08c46244db59b6226440be8cbc9b6300cc12b89ae8c4b00cc4d88967110a24744d986030c49365e15e820b05a135ee01989ae962b008400980b68a8f0b8416d83d08a870124023823888c3151c230854295a3147c56849e7814e303a444c3a313e1072600b800d017100ce0e482bd162a0aa42c58d6f0b660b4401982171112167a019cd6f115e2c542d989c700662c5475f89e7169d222615e84090822222462d4d6f943a22bc6b1c0c9149134c601180150169349644685f29a3f116415c814898cb0aa46324d1b826608f2681c2b91d99327e21e838b08360f6264dc19117a9325e7038c91894e08fa588c8af1622271a636c9c718bb22bc588895284031464060820098970eec617c2ed1acd0936747824c9843351c0bb4c0d8956143a58acb15042e0724150823d025a343a5fcc3bb087a0bb41e84b159436271c58a8b11115d2f163568ea6969f0ac456d4afb8b1e2bea3fac047009208fa3acc2a90fe9096e12d875901ba038460649978882167a4a2c3bf084905166918145022a09523f6c15502b208ea3afcaeb01ae0b3c61a46218d6a16aa0e4c945055226440e485b3162a0a6c05381b3132e1d7c10982170c42175c2c38a1c839300cc4c8894505523afc2ce859f09f211044a9829b014e06cc3f68b4f0391265e14d85f30c3604ec4cb81c48ebf0a6c11d823d02b603ec3af4b53814e06cc0e2475f8ebe04ea4cbc0fb18b925164c882a1115e0ad458a829b03662d4c4a282171a36265c4e541f5818e07d24cbc997115d2516053829b006617cc30d894519212d4e053829b006608ec11e815b0ebe25124e6c43d0705188615782b7139907d615a8d230c42052c0fa84451b61279e2ff85f519491fb614d87ed13cd2c56019895295df2a2c2f98d231576282a4cbc29d0b0a0ad406381b3151617cc58a89c68b7f16fc041497d92a6180c4578a8b0be6348c5798a1c916b2d4c545475f969e071232dc197196118966b18a8a8c070ad415b88b48c03029c4ab451788120f4a22ac0a717f1114e22a865a876f0ac407442a780ca07f2092c1251a1d09a657986050d6a327a133cdcb03f900ce019820f0a2d092e74082d0810b11f42418522806700cc042820b054e0af416885b3115e17a450e4085810a240a0f9cd2315dd021645781f3006616cc15385a1010a264475f89c70aca27fc4f88d03141609a455d8453076d021601981f30b660a9c15f82d1115e02144c880c702fa092c50c40858066154430181590c021d7c3db80c702fa046c04241f384ce0b3c45781f31322) (ReplayFast.packedGroup 6 0x2f5c5ec440d883610341e84bd7886e137425184a709b615fc5d08bdb17ae26a46058c2b8416092a605c837128e2bcc0ae80a7180d2f6e26d807317ae27744c18837113e0eb415a80c7089a03a21d4cbdb105e0ea44194bdb875a0eac4ec4bc593ba20dc1d6842d140a2f144e24bd98276210a5ebc4a502660f5a579caf308bd2f2e6a883fe978b0acc3d3c44b0f4d2bc621e83d095df32640ca8ce49217000c68b822f19d9092e151824a886f136c25284dd178a10dc477890307ee0fcc47e8af1120110de47c843711de240c1d483f3120215445a9885915de242a5e2c4dd094615fc2ce8908970335dc33a4af1887a3a0a531cc9d062632622cec2a50b39223e10b8e468ebf16dc3af471789fe391238ac297027d151e02d87168333066438a431b805e298a145c2ab111d09e61588af0807300e418d41118516014c27c827903cd03d62a3811107a203d41eb4597853a165a5b6c10f168d2d4e225844d10bd1ea61f983f70f5126c608389b0915b112c226844711592c9e225844d0fd52c460638b6c960f19d422e4af3802e003405a417f913a27f422682b902fd2bbe4468d5e92e325c422e44a9870212a2476caef11d60fb44764aef87ee0fcc47d43d5883610341ea4aeb853604fa3d3c7a708b928860aa8a2095d31a1c1eb4ae79bb2213a2a1c28503fd05b605b816d1d0a150a346c42f0d192b7e73181d5070d28860ab81e2943f12ac28a47f58fea15b250bc4f900a526c61df89b0920b04a44824a0797b2063c65748a1894e08ea44ec8a107ea0fe444e48a191420fb445549fd940e0fd41fc89fc940f285c1f68a06939705540d24147889a051a4e4c2fd0026122a4e0c4ab1cf126c610c8e2a918711bc46149a391c60f424c9c5f5028112a62548ae692fb01a4021809492e335ac0a448db82de1dfa45ec8bd195632c40cd8bca917b22f45ed819117ad22f60c9818f199520c669f8b27052120ae418883907f620aa451c06b00ca04d2444c8bd07f2228a416c16303491a2e22e8d6b029518fe00c800d022501de208882d00ed101614f85f50d421ce476280a31441094e10a861c849f311c2be8c42846b08ac444848a81ef094c07b4145849e310a09dc13b028a08d415f868a83a7003c00680d28277051431f81d303ae04ec0c3859d080918fe0a2813b030e10142b7820b11b62bac31f48f78312000a46dc1451163082c06b488988d2008c068488584420a4231fc3b1111218fc442488f8a0e1672442caeb0762222461e463f80060624618460186a20eca135c1a704d6069207bc0f70b2b14d41104403887e0f42090c1210c0108d650e8033135e051411a856f13e20a5c39a85f31a46100c0da82bd0416225c457440393220adc20142358c7e1012112c2b715e505160a28d7a83830a540e0822f044a16520a2c63f0276254c0ae814512a6029c152897d194a17dc30f8235038d21ee15282bb12cd1d7e152897c8cb307c465a463f830e04ea299c4c50a6518760d982950b81168625581a68adf0aac2d0443982ca27021b4c2ab052107ce17f841b087a0e2c0f9838884d312ac2864259816207a2115c021003603420f9c2ed076504ee134813b00660a8c0f985b30b4208ac46d88f7052e10e405487350bee19641b4823589f21672115c2bf055d07ce09d826903e6240c11582a3041600cc11a89b1110a31b44d1423584560afc151820b0c0608d42b78a1f04b2272a2b7cdb51a4615bc12c89c6846b286c0da858d0c3a14f469c86a90b9a1ce40518679046918766da8d230adf22c45a789c884570afc15785ad0add07ce13482bf02760a8c019822b0b66168415788db11ee0a5c21c80a9028207cc2f942af8546083c168422b920609a409d861d045508d614c8d4503ce189c27c86a51b0508ae151820f0c0600cc11589b1143e272c12c863e845700cc4d7829f0b0a0a8c10786030456264c43d89710a7a34e410a82b104b21a7c35286a90bae189c2e681b1046908ae14f8585057e0a8c2c6875f0e7234bc0518679045614f469c869f0d4a348c313888f055e085412c85d703623512447c88f056a2b6a115c8b104562ba23afc5f30bf6348c3af4a2189f2079230ec033135e09a409d861d14360a5c151820f0c06186c2ff8a211a5e08c45758c38944317ec3afc6ab1a722ba2115c2b50455187609d82a3041e1d7c30e49c181660782301c2bf0b4f16d4168426984d2287229bc537077e088211ac7391d1208d20fac20b057a0a8c0fa426984d2240a2b7c209058213aa135c09309c509a6134813b04d60a8c4aa82bd0066180c2dc89af041206d414b86630b4e225c2f9856f1381225e69186ad1855169e14b888f112e0acc39a85f30d5a169c28c84ea84d7082415e82a312ce09ac50d4603916622ba134ca1d1322180c13488ae936734bc07d8d26886710d46a18432835f059404681ae932b05540d3497d887e167a4b3c5b705a125660b280b303c9255e01f80b68d6f348c3568d031d4e030435b4699863e12e434c46238882188a35bc519040d15be159845914921adc06081b103f904ee2b7813b0b6635ba09dc13b0ade0a944818955857a3562416c4f90b3504ee09d89528c4714142cd461d85760b4209dc033135e04ec4c84227897e122a09dc56f0c3a16cc09d82b5115d04ee57581b30276089c2ff8519115e316c222814a8c3b))) (q (ReplayFast.packedGroup 6 0xbe217ece590afe302472c857f001e0c4401a830b180229ec60d8a7d03f6061c2ba824902c200a40288e77180d05860b0807b097a37ec17e837506d60f3c2e4416187ca3a2a01ace5903f615fc0b081a3181e05840fd81a30afe32d40b081fb0342068c2bf83cd006a32321e6c16103f6068c2bf800f030e0f3467185751cee09245d943cd83f606840d18dc482c305842bf8e590ca215d400781fb030e162425e802b062210dc0a683cd045e18347274651863e30520b0c57f0b1215d400781fb1cb2061c18884bd176a2f7c0a683cd045e127c01a81610c1b18342edc63104c516265fb831f1a1910de18f8cd887ff0ffc18f83311a110ffe5f9831917e10f365e4831f19390dce6d9818f03122f2203fc07f1a120c8c67d4339845a08bc62c424387922362041c08319b107ee03d84bd1219057e0af8bed06462fca0afc331065634020a2c313063e2fb2041c31319a901fe181831915dd01f63638cd8809f062465a4039988a0e6468a400f80f612f42bf800f00fe00e40278be70d8e339c18c8ced178a333a027c4bd06620ce201cc07f0622003c2bf8cf500f6061c03e804f00a2012c0228c4d192a2f9c01c831f0c1e339c6e3830b028a24f4639407d830e0c4425e808317ce0cc418f8ced19ce395c3538e37182205146788c430056015403e85d300ea057c1e640838346333a03fc57f00fe2f9c0418ba081ff09142958c7e810715fc007807f17ce1b1c673807b19ea0d1c0fd8575197a12e42e1407f801e15fc25e808318e6015c07f8c110056090c03f871301c6061c19cca3d19d9090e2bf808318e6090c67383df1796174207fc57f001e020c639824319ce0f7c67a807b0aea0ce40fd865d01fd0ce619c857f001e020c639824319ce0f7c02b84e1197a2f3432b85d9086e32541148cce867315fc0078e5919da012c0418c730486339c1ef8cf500f615d40708ccf1886026c65e8589179a33c43288653092e01d46ad83ff03f613841148da9192a06fc017818b1b09090e2bf800f097a0ce41b981451cb233b40708243188505160398c11028a038c71b8cec86e715fc0078073010631cc19c8ded1caa0d7c02b807b097a0dcc6768e570d4e38dc6088cf1188600ac04c807f0ba6176c05781c3079b32540a68cce86e715fc25e807b001e020c19c80731bda39541cf867d1bf62d6c5af83cd06e622c41e743cd801e01ec19c857f00e6020c6f68dfb097a395433e83cd087a2d6c5af86cf06e222c61f28dba8d9f01ec25e83891d1635cc1ac854b08d119f60398ded1bf610f42e4cd271b7507ee1e083c91bf6013c6264083801e15fc0418ce706720c2a041c57f197a003c2bf84bd0106174c2e880750a5636240fd8c111cb233b41c8838f188633cc0358de9199d07ee2bf8ccf179a0f74007857f097a17240c38a3d19da0e441c78c4319e607ec29485530c6917265e683dd18fe275c12281ed0c6a310c1c8839919da33cc1a18ca1029a33c40af8c948107016c2e48ced1cb230440158a3d030e020a2e4c05b0722310c0358d9f182200ac48c4437805e1b3a114c1d511c5003e2bf800f199d03fe1ef83fe801f15fc6728cf501fe2f9c49a864d0bb200c421b800f19da08a46398057010601fc0c380e3182232f40c58c950b3b075458142298afe003c6768ce519ea03fc5f389350c9a17242ec86430a5610dc2ce807b04520c3c1a64229897a0c2c67384e700b600c424e8b5d030e067c0408c95197a038451a816118fe275c14a8229071e39c2007c57f19ca33d407f8be7126a19342ec8031086e01ec25e800f09ce061c33e8cbc801f15fc6728cf501fe2f9c49a86491ab610dc2ce807b0aea0cf42708ce707fe2f9c02d89350c9a1764321852b07be31cc65e84b917ae32545f3803100fe22c45818177028a003c72d48b183aa22c40a24bd7831628d40c181bf1c8503fe21b857f0b3a339467a807b097a15d466780ff19da2f161a48dea81ff2f1424e80ff19ce0ffc32ec65d179736245e68cbc81ff068c1a080ff19e20d845e54bcd897236625e2c3dd061a339c1ef8ba1826231ca21bc57f19ca12f4188843695e7339c1898ce495df34041898d0893c733946828c9918ea32fc124822f04bd119e2a284671c5d277e0348d74939b324c1e28c8e8b3b352c67a443786260cac5f38dff19cd106e5f083c517c901ee20d84a30afe167426d89e3094e10dc03d8aef142615644e88257136e34dc4e68a0280f7106c251857f0b3a136c4f18437094e129426e884900f62bbc509855913be32ec5e68cb7078a0c4c5018cb907ae04347094aef87e6286a4efc59d13c6212403d89d102fa266c61589df17c20c8c1d98be293bf2e844db884915e625740ae80a7180527766608313197d26961d98cec883715fc20d89a5139b0fdc5ec49a58afe136c25384a5086e106c4e689dd174215044d249dd8afe136c25384a5086e106c4e68ba1134a2f641f689df19ea156412b89be939b27741e28bf71952065467a441b886e129425184a709b615fc20d89cc93bb2bbc5f649cd93ba0f5c20680fb1a6e2f642168bc5134a0a6409f85f50cea273422e844b088e27942a889de939b0e7c4e683a8978b2f642168d3707ae03ec1f98bc500f6206c41f87e5053204fc2a885f3111a212a5e2cdb3179206245f349dd93ba2f641f989fb0ab215445e2441b8afe) (q (ReplayFast.packedGroup 6 0xdae24f846716fd01be24f806e84c3103c2c88421051e14ca037c187033a131c0d6830d161213045c1806f0cfe1a142958dc714722a4419a871314d6075404d8a8280df0cd45394051807a06740c38a3f16020dac5a2830d04c22d2425f81ad061a130c5ab84bf16a201bc02882db02aa137433f86850a56371c51c8a8d066a0e3455480f1004e026c29744dd861a12fc5a883350b91098613084dd16a109861b58b45061a12bc0ce8a3f160200f40c384c704c206b22e4ca730995098619085910b161624539826116a9162619080590b1a19fc342852b1b8e060c0f6852916ae0e64546806b0ae214be3898a6486d70dac5a484dd16a2067451f81870a8d13760cf8b2086d72c040aa803d033a28fc02c836a8997119c5aa436b85ba061c2c884210b1e0a3c20b840f0b1a0c2c1f484c50a660c442b98569091a13741228575030a2d4201ec19d030e0dac0cf803d147e2c045a88ac700b212d4265852f168a32243428dc707b514be0ce8a3f033e2d4426584b50b2210841478417081e055416d84ad0a662d2405c841702aa0b6c207859108420a3c25685331692067c5a881870cda2d62265c32d06422d145a4849f898a0c3224bc36705cd119e2c8858b04c111962c883ff8b1a0cca130c1d7181900f61b5819f05120a0c12a819d030e163c2c6803d04c2291c51b8a2f096a364c262852b061a15ac33f8a410aea02fa130c261161e2afc02b84c5061a2c1458c83ff07b50986262826087b70cb4651426180b20b742c8858f02aa0c34245848d04c2119425a80590b1e16342b58575010e133c5648ad507b61a02232c26116d611666ca8b9c87ff174c1edcd651269098619a832b16d500f61b5819f05120a0c12a819d030e00f418683cf177a163c2c683ff04c2291c51b8a41049215ac2498575030909861ff83db04c10ffe2c7858d159e2b2c56482f90ae615ac1ee8575060a376c39b43db84920ffc1ed8d9316f50ffe2c7858d0c2a185c13a8dc71b9a0f742b942618b1e16345878b09160a15ac24980310aea1a4201ec19d06d6067c0c384af007a2c3c51b8abf16120c8458c85790173398433f403d898212bc0ce8bbd06d6067c144828304aa061c1308249145e2b3c5658ad306420e6453f83ff0d0a371c1c78acd007a2b24028871314b2026c0ea8379017100f6190803c84c3105c20e83eb04c110de24784ca84c3061c2578dd10c2a18c413043ff945e2b3c190857915a909862c6847b0aea09821b5c289050609540ce8155035a129c1b543cf879e290418f8b62879f0c4c1958a4286d716442c784170b1a12f457f8572833b06741b58311079e318c18e8b2887e30c741948b62879f06740d08b3086d706840ce836b16610dd60988ace86d70dac0ce8374879b04bc556437595fa14ac5908d9302622b0a1b5c19d0342061c33f8b310d462c821acc4c316710c362c8858f02aa0b6c256848a85fb125c1e2836105c90be625984b516110bde5bd8b6b062e291a178c49309222dca0fdc84909f620ca079c23701e5058625a84ce82bf12d417b414d88b20adc635851d0c0a18820a2c58d1a51036e226842d0d15020e1518c5c80fb13a403d82f080bf17d4350869b189100f6018819b07e100d6007857f0aea0c440fd8187006a017c03e80830342330c65f8cc7190612741e2803d1c9e183c32582eb06be0ed2041c57f006a01f465f832b17a901fe3058e4e80fb15d42bf800f03f600d40c38311097a01f46828cd5034605340a28bed193233ec017830b1cee092463a407d8afe07ec01a831106560c4c03e830b17e2068c041407d8afe07ec195807f00fa06840cf8bde80ff15d42bf800f03f600d402f83130656343468b89df17ed01f62ba857f001e07ec01a8313030e0f1403e8a6318ee08bc1ac407d8aea15fc00781fb078a0cac0c3807d045e0d645e081a318e101f62bf8311097a37fc5e4405f830e0c441cf815f00fe0684186830b07ba01f41918d051932278c63a862d0492017c2978e011ced01f61918cbe806b15fc01a807d19860c6466086c706622f5203ec03503f6061c188800f00f615fc06d83ff008a06846fd807d1216345c1e0857506b204c463c407d806a15fc06d83ff03f6068c18c807c81b700d40fd857f06d6058406d8b9315ee0cc40d08a5081b715fc01a80db06d60584188830b05fa07ec0c3800f00f612f42ba83750662000c0aa8e630d0e0f041ac823118ae36ec16d82f886eb036c363857f006a0dac0b0831106160bf416d81fb030e003c03d84bd0aea2f240aa8e630d0e0f041ac8231177636ec17cc54b07ca0be424543598492097c31683590a5611921b5cd1706621b1c5fb4161801e15fc01a831106160bf412481fb030e01ec2ba822f093e05846fd83c104be0d66317862d0d2614ac23342fd98f20cc43638bc085f30d641e74161805239da06dc03505b60c44007807b097a15fc13d858f0b222ec45ca848b06620c640aa87ed14a62e1c57c8b1d061a0c2c117855915b209243b4403585b60c4403d84bd0afe396401a8e3705fa0584141827b0b1e0a342c88a9f01b6122c4e48bad02aa0ddc0f48af9163a081c5d481c303e21cba0b0c2fd006a0c441858e5903f6061c00784bd0afe15d40b08baf15ae2c6c17c8a51034601a400042f9849200ac73b8b3f029a2bda0b0c311006a058401a8311097a) (ReplayFast.packedGroup 6 0x55425384bd0e56122a178cab116490ba61c78b7085a701445964269805a2e9c0738a7884bf00dc24b40d58b22162c13440bf80a20c0c1a540b9805a0d841b18ab301ce295a028c31709660ba406a8303013600b42c7840f0b16163420e815507a20bc405c805116e6133c33f86831b1218c42f78ac9017e0f24555812f06a2290413086bd04460f745a282d304be11bc35740bf96e6107420783d1013600b413d828911d60d440978aab061e2d1205cc31705d2151c259809b06420f141e38b59149e2ad42be812f017e02e456a4321883a103c1e882e9005a23f218bc2e901aa0c0c04d802d082e103c20e8b6b07a22e741e288eb06a20c5c09783eb159e0f7c47d431796a22e7413d8289155e0c3e11e823111b10ba606a82e9061e291c18acb51031e2c3a187c2e9061e29040c98b04861f0c3c25982e9147e1b2c5ac430f85d2066c182c191146d0bde5a2819116090ba606a809b05d22dac5ce837516a215ec24e83df1aa604cc55742e985d22d640c88b1885d30ba404d84b30bde1954342841d0606105c08a83eb0aee163c141858d051209542b984c105ee06445ab8b2114be132a17bcb05078a170a174c131157e064456342e38e4a14e447e42d38a5616442c7858d0e3a23cc24584c1160a2dc428e89d684c323c4475854111ad091e1238a4a82ef2d540cd8a4a81eb2e642338b3081ab05dc13080d5094e00b42c8858f081e055416984d5091611a40118015040603d45928073167a0ff439142d3894e00b47034177894e00b4703819d04c2129c01685910b1e055426a848b002a05dc0ea86e30f3e15fc0548a7c84c30354130819d075d0986016807301360ff4477424788ce28ea06ac0d5069200b403e40d5894e00b406a8e06845316442c5850c833b00b4210840f08ce16741c540ef805a1084207838501ce0e0a04dc09b062206040ce80ef044f053c343419d8302067418c8b2c833b026c5944183849209543f980c910a5060618883b282f70c4404a40ef81de0c8c1898b7681df2d8c18c8b6681370c44016809b12fa03ba0b0c06f1661053e0168421081e1a3c114838881370cd4037809b093e2daa078c467164903be0aa809b148212b420b82dd04c1026e194802d00de0cac523831112f901be0aa84a700dd01ae0188dae80c715dc05f40518aee2dca026cd4f02c100f62e88dc71b121a145e684d107ba15d423d402d833a00f4028806301de053c0d68b0f013601345b5830d09822e6c20b818102aa103c2c88421051e0b6c2998b7b0aaa15340168399152a01ac078812a805b0e6454a8aaf005a20a434c404d833a0b8c0bd804d08ce2e620bdc31106160bda026cb9d093a060413d828903062cbc27c8b9d05c61084207841d02f601340248aaf07b229c41c5823107960d9c4d34183806201640c381d514e20d9c32282e6830301640ce81870b1e163423784ad16d600c40c08b7b05ee12e40c18dd1048a15cc1ee864e83032dac02c81870b22163c2c6830b07d20c442b98245030637440c084b703da14945cd4183806236fa04dc03d0b1e163404d818307d215a20c1c14f00c6026c1868b0f033a061c5bd82f70b1e16342b4856b07ba09140c1409b81de018c0a78b0f00b206740d6803d030e1634257847d098a13045bd8b9b044e11ec1228dd10c2e371c04d8a71063e1c4a04dcb9b16f6026c1cc8a94813701240aa806b013635fc013422787ba193c1cc802900562a5453881d51b51053e25e814e830b16342dc414f82aa129c03780ef007a06742c8858f061a122c0a7858f0b1a06142bf8b86829f053c18b840f083a089c2bf84e107a21e3c1e28bb0844f163c2c681858ad204a42b54183990e2f320a7c1870b1e163458284b9029e15a42b583dd048a0f3c63f8c050d79053e2bf8b7481df018c0ce8a47033e28ea06ac57f14a501be2c8858f05ba089a031c051007a06740378185146e2904031830f1485025e02481d50ad9018e0ce8187148a124c18a806305a612d40a781150b061634340867f0d0a35942958d890306374418281ed048a091c1ee844f1bba29341cc83950a3628b4236806b0ae203541dc8a2b012e00dc2e282e905ce10c43c0866701de00ec298418580de067426381ad007a061c24d8185064200c4249869086430c842598b0507020c8402d84b30b1a19fc2958d890306374418281ed048a0f746ee8b71073218d45474185893601bc01e818702aa0cb4582805903090e066ef846716dd06165b1858f0b1a0e041f484c5061612342b98311048a0612196c49b007a061c249832d071a359434084cf061e0be21c6c18709360cb4249838d1b8e1a140b084c2871b061c1c684c3926a2c6224dc57d00a10e3602c83da87031644210828f082e103c5b182dd0a6501be028857d033a131c0d6806f071a061c1c0849b091e12442338ba6893700ac3484381833a131c0d6849b061a162c247849114f22e9c0ea83811185126e0c38051033a131c0d6806f071a130c190820f030e058434186310936088c13144c3861a130c0158a5d03aa126c2608b1707320e3c5428b0b06f21fd2261c69109222c621c6c06f033a014401e8a3700c6067418684af030e0c742be84c1149a0e642688a2d0cfe14ac6c48c7f030639bc182406f895a0b6c0ce859108420a3c20b840f02aa01bc2998a4280df067426381ad00de))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c077809b005a16442c6848f00aa2c140c98a7302be19fc0f6852b00c20d945348ab1012e11bc5478a390a5a2dc2030c03b00de00dc039804d073e03bc04d802d00c10156026805500a300ec0378037009a0e7c077809b00a2018c5b78b9900620d8c53a8ba7162612d40c98059166a025c54c80e10102371c342857916a9018e028804d073e03bc01680e7062e0bc40784051806e01cc01d806f009a0e7c1aa803b00de00dc026839f01de026c01688e900a20c5c5cc81931625014601d806f0c5600da01dc04d073e03bc028803b00c62dfa01dc05116c600ec5bd804d073e00dc039834f01de026c016836111d2066c5a4403b806e01445b1803100e601341cf80ef013616442c78155094e00ec5bf849906c20b9c323865f013206fc6fa8b830976122c1a6878c8133129c01685910b1e05547148015084d00ee026839f01de035201bc051006e01bc594803700a201bc5218893037e2d8c253804d073e03bc04d802d02aa0c5c5588b7f14d612641b0825f0c8e197c2c8858f1bea2e0c25d879f091500de026839f00a200b401d8a4316f6010c04c8a6b0b7a014405c8b7f0086019401b8a90813302fc021804d073e03bc01681d5039216f201bc04d00a22d8c1b0802d0b1a00dc62f80df0132191c2ee80af072606fc6108b82817f014459440b980a201341cf80ef00c70c5c594403b809a0e7c0778063017e00ec5258317147500ee01d80b90b220ffc5d140b985ba01341cf80ef0b22163c0aa84ab062e0d64245403b809a0e7c077803b16de0c5c592403b8962013404d849301ea13243408d6518be09a404d84b1009a124c07a84c90d02359401d83c505ca04cc05c40f5809a0e7c077857701aa2e9a05fc063009a0e7c0778b99062e2cc2031c04d0136018c05f8b6b173a0bf432485eb026204cc5678aaf16a208c470840bf817e2dcc04d802d081e10741e88b05168a06443388ac9025e2d1413d8289155608f41188242817f013402ac361091e0e7c07780bf00aa2c6205fc04d073e03bc01684b5017e064447c40bf813602fc6b2868101ea132205fc09b05ca0f145ac4063809a026c5238a41149e15dc0318dab0d02359417e4063948e12d451b406186aa23a202ac40f083a0f441e289e8809b0144026805500c202fc5bd8063148d02fe01684a700de290c1a48d3b017e2e0a030c055009a01440b98b7b097a01445a484a700c216442c78155091605dc59484a700a22d8c016819d15621c841b38a6a82ef01440c78b0882e70154037831500aa01bc5b5806f01362c3c02c845880ab014402a817316c611945b8417380aa01340b9817700c2014404d8a4316120be45a481a90afa19c40f583cd159506a60c88b0882ef16442c68063066629320b9c05500a205cc5c1803100a2026c2c8858d16120be45a484c11c7e14920afc19300b2057a0b9c05508ca2d5c0cd809b16ae2eac49a857d1b9d03d62bb857d16b1015602684b102ee01545928a3b0d962cf202ac04d02ee12c403080f502e635941698061091e026c5ac819b099a1a146e38b73091e026c12f809b006206a41af819b07b6015453c809715350b4e0268061096205dc07a81731aca13b401682d3126a2d12169c48f0b16066c484841d081e0f4439482e282e712c4247809b0d021334539819b160103d6030848f013628fc07a86810afa132207aca4100c2123c04d802d081e10746b2869304be28ac0ea81730446293c2be83c508c20f4407a422994e62bf20bbc061091e014404d802d081e10740318b6316522d242be8a5f0d023594349825f14d607540b989a3170a088c1e2846101eb0b9427d8946817f010c28c809b005a0a341418ba516122a4410381f11012032443b4063805a02fa030c05100c22dfc2338b2880c301bc07a85910b1a0ccc016806108ce2dbc5d184b1017e292c018817716de026c5d38dd51a9e018a0bbc467005a05dc05fc33f12f9018616e859108420a3c20b840f02aa2cd42558532809b03bc0268061171901365a6805116ee01bc5c48b910aee08a45b38493013602fc59681d514de2c2c026825e845301445bb806f171203bc01682d3171a2d3405f822885a716442c58a1e84532e445b3840f0b1610741e883c511ea231427d88fe817f06445854061862e2cb2028c06100a208a45c480bf161606445a6422980a203bc2538229094e16442c78155084e01840288b8d05ee2e3c27682e90932129c04d802d002a38a40df82d3156229bc1b384fd04bd0b4e03082d285ef164425d858d0a4501862c8858d00c2399403082e905ee0d841b1805101de00b42c680d5173229d41878d4715610c3e187832c85ef0144077830301360bda196c28d050616340fe852886430e44544430f94c22bf402480bf00a20c0c0168193147601942de4061871e014417480ef061e2e6c59c84a701aa2e8c24c809b005a2ac453b803704be190c3268d890bb201845b28a4c80c300b4021820304f60a2458b84b900c2215c569430f85d20e3c02880ef01aa2e8c1b083030136131c17bc34b13b10bc61b18a6085d3014407785910b160bdc5b584a7061e01445b382e905ee2dac253805116ce03bc2c8858f02aa12ec24582f114d20d943cf42f1805a0bdc5b584a705e10c5e2c8858b0956075c28a42f785ee02fa187c50d16dd02fe04d802d11de02fc01685910b1e) (q (ReplayFast.packedGroup 6 0x2be424a84b50afa133c03ac6810cfe01d42958c611b262ae40978ad883d700540e48b5f005a2be42c8858f04f6103c2c58289083a068c58e81890e3612f424588a1094a2ec41e8826083932e540e4832316e907265ca81c90346011418c8e13170d07261978b9e833b00b457c8b5f01eb062458e40e7874e3462037c0150bda000200ac06f002a05cc3b187c30e12039c217844d056a052c691867301e905de15f817681eb1f0c384844d01ea11720c0cc3b0cb233820b9c2bd041613aa0a7c44b01e103562d98c5a817316dc4ed40af885a165a04bc4d30302062432d4015802a0e7c05787c2804710bc22e401d912e357a00ac173003a0b6c16e834b0172025c00a857f01a9005605c809705b60b741a688930006120c23a85110b6e005416d80231a2602f40a7819d1831035624184750a2203546894039807234220d4c2b70a3a032c229419d83861cf20c0ccab031a332a06ac0d50f9d02be37187090e8e03243464085932619d2037c06f0f9e1f0c05780850b6615bc3a38eab0dc502be1d880ae82f700b4146827b0416078a057c7c3010a02bc04b801c82ef0a942d982d0812f0b7416d809680d7082c0354173890611d416f82db1a620e141c384410a1d025e04b834c81cf039c371409788fa11d416e82db012e0d2a071c2a105a102be2a8806f0f761f3c07180ae82c30e8422e415f81961a320a9c5ff0bea3ab20a8c2a11d29053e6808367183103fe15d825481d3031c15a80e881eb0e9c37140f187561172077c20b1aa9007600e879081cf1c24063876281ab1e7c27d874680d70af46c8401d86220ecc035801d062211f423a86c901e101ae188847d08ea0b7418983290646060407780e6803b01ac188801d002a025406a80ff030e01ac16e82db029e33ec19481310266342c63b8c5303420f1c53189dd01ea08b4192824907f619820a7c18705ba0b6c1898131026631d46288b6913b903fe16e82db15e503561f983dd01aa038c03787c681eb0b7416d87ad009a1eda078c2dd05b603c467c832f19ed03c618e831919f9038e16d82e1080503563d487b707de1eb2035c311076601aa04cc44d056225c2037c2db05ba026406a80e300de03bc191806b065e33e40d18cd081df01ac16e82db19ee0ca468381a319ad038e037806b05b60c64189831d19fa068c669406b80d60b7416d80e281ab01bc06a8015003a05ea073c4e71a0d035604c806f05ba0b6c06a80e381c62fa418c8bea81c70c8c1898bee81ab0264037806b865601aa05fc2a3041e180a04dc15102a6170204cc18100df01bc21d82db0136026433a8d19017d026e3d8806f087602fc224845d0cea17d435088e507923122037c06f0f21025e04984e480df025c05c809b086601bc3d640b981721e7a05fc48308fa11d424387be81730e8c371409b8dba00cc3b84097812e026c03787bb015f0fb43d84097873e0b6c16e834d0136025c20481311d69026e1d383a10da502662fa8abd11c9025e16f82db1d5e0e1427c80838146232a040c3c5078e09ba037c2db05c22bc2035c2dd05b60cc418f8cf680c70d24274406188de11e4288405b80ae00bc734404d8776145c359403d8416020a01bccdb032e3322018c347094a19aa016c031006e00f401683c1009900b601e803700620c3402d8037007a026c018830d005a378c030827b051208f426384af098a2ddc2e18acd165a04bc1a9822680c300dc01e8031061a2d342be805b897a2e2202ccb5f0afa2e7a02ac58b030900f6018802d1bc6088c04d803d1cc6399c1a2834306f201545ce8b51148e29c42bd802b161e063c53685db0ba90156016803111c600f47338e6306be0d140df830d0136015451f8247060a293c2488a3f095e15e434084c10d1237d45264055813600c4186803d1cc60cdc733837906ee00b402a819b0afa12bc6f1822304c618cc3188dc70d061c4c2bc8ddf04d101565ac8b4914ca2d542bb802b095e13045ab8b0114be064c2c48b79158d0136733814f165900de01b803d805a0154018403b95fa06445904037873e00c4733814f095a00dc6c68059007500de01b803d009a2ca201bc03d006e0dac018403d806e0e7c018830d005a0c0c01e82270d1e016c1c78ba280b712ec1a9403d80620c3401e8b3109760e3c59c403d80b228ec2638037005a026c2c6805b0c56018401e806b010200ac031406b806e00b40718063966a039c530403d8ba203fc01e4061871e2c5a02cc03109820c3201bc059006e28ec02c8063165200b401888e309f20a3413d805903ce01841904063805a00c419d897c80c301946cf405980620e7c0a78e67005a01566f1827b0512391a026c49f006100de039839f00620c34026803702c201641a9805480b312ec01dcb39071e2ca201bc031073e089c18684ad05b6055401d806f0976135401b403b80e61644210828f082e103c01d404d80e60e7c263804d00ab00c404d802d044e1a5c4774051874e1fe2026c41700620b6c0aa84ad081e1644210828f00e60e7c263803b8a660d4a01bc58d0b1616e45d6838f170d00c60188b25009a014404d8037007601bc0188b3100d6359434082288063014401d806f006e013404d805516d62c3c018849906c20164173864d0bb20184040818f16a1018601d806f006e01341cf80ef01c2038c54a809714e101560288037009a) (ReplayFast.packedGroup 6 0x29c114410385760afc23f84890ad502f63c3874904a61dd2056c001057a0aec15f82ad015a02f43a487d50eea1c343c387650366161c14a82150b8217fc11286e6817b02f400082bd05760afc15685850286040c3bc874b0f161d9c14c81b3042a17042ff81db0dd5040e0818001057a004c01081c50e5e1b0405a89e6838b050c0818001057a0714753822b0a3206020e2c1430d6a181411286c30d6a1814112858500020aec36286b50c0a08943588001055a085430e86be828702f42c28001057a0aec15f82ad0dde1bcc38886f70de2112c10a851d0b56187435841038592000205ec0ad00020af415d82bf055a1d0c3e487830eb61dbc3e281b3042a0a642c385d70be62a2c36d40ad8476000415e82bb057e0ab413985b70ebe167c22080ad0e861f243c1875b0ede1eac3cd8587042a06cc14a85f9028502b611d85b70026008400082730b3e110405e80250ebe044c15e82bb057e0ab412381c50ef21e2c3b387a50f6a0a5410a81b3028602b408185f314aa175a0e2c0250026044c22581c50de61d343b680ab0d85071614a858704aa1d543be87970366071212ac2950b0e055412a874f0ef606cc0a180ad020617cc73f8bfa84ab09443a88103015a2ff2128c215052a161c0d985d70be610d2123c001057a0afc3a587310dde1cbc39f84350be6348c11286be8477122400082bf057611fc2b54081822a03fa000c23b000202043b9423b800209ec3f6400182ae056411d82a5000108ee3a28247059a08ec1288c0f02aa070c64642518026008405a424782ae0564000c0010521090e6458cb303162f7211dc0531a7e121423b850f059a337a000c0130036008405a80008473055c0ac82a31442285c148423782061c62119c48508ee055c0aa8b150a1a07a207fc15901fd08be0098021016a15bc58a422982062ff20fecb5f1a7d07ee2bf84e482df02340b6c165034905161d2882e810f07ec4004085810a0a8414380870479021611482bd036a34cc0b680a303fa08bc68e816f03fe14640a282330cc608dc217823908962a0422e8265010908e6217823b0cea08e401e89d4847711740738b26847319cc33a8d23007a23045a7884e846f0e9c3f2884b03ea2122119c1b502da0af41178d1d009235c2117c08702da077c11f41fd8066210a0c2c50b0b7105b615e82a105a234f459d8172810f06d411482a1057a021c5a181110521021e15e81b505420b440ff81851a3a05bc0b180870afe362a043c2bd036a061468e82a1045208dc148808703fa0a9c0b68a290c0107f603681fc82db06d40c28d1d05420af411482370522021c208816d08460e0c153816f008e0d4c0878dfa82db0af40da81851a3a0a841148237052204e40b64185857a06d40c2850904cd061615e822909f2014c0da81ff09de13040c2422985420a24016823a802f005c00680b6844f2a5c3438d36837b06f438b41f9852607b66b580e683bb15842ad804483b7113458841d18bea26ca0e4c5f51a6a239202ec1d103ba0a42018c1c9006212ec23b8485178a076c17b82cb02ae056401082910822108c02e838312ae299c3ce41eb82761b6a0ecc7b51b6e1bfa0e4c0310976068c2518bc503b207220edc1f9057e14920ecc4bb09de148c0d185b51b790736047808b004d072627784bb0a46328416282f71b7a128c0e682a50b3e10440e441cd8a1a143c0ec81db1b0e072669f8090835708fc4718c9e833b239434e8738802b00544184199802a2b420a2c0150289061600a8b228307005458640f5802a1572048c01506fd021e00a85ec80fb00540484075802a35a202cc0151b39011600a848a804f005401340418b7204ea01dc0690c3100a6014803b008a016403a8041066a293a03ac335147d016619a8a36808300b4144827b0476131c0d5804105060cd4519822f063a290c1858255145e092446a40458052131c016803b035623bc020c02d0082021c5724041805a065c0c88adc807700a402c803b008a04c401684c7034e105c20e804107d601a404a40418512011414182550b1e103c2c6841d0ae611bc03a403b85060a2401480590262095401684c7034e00ec13d840f0b16107411d83d1008223841308b591632092456a4041805a00a42638059034e00ec1f8806900fa010404a407d805a0a2413d823b00fa2372043c197031a2c0203acd2d1bf500a603a80290afe162c0c28028810300b45908ae1045e2cf203ec02d00fa2b9457a8231154101f66c7822f04662aa203acb3100b30b3c01440579316147450a4029805a2be45af802914a6065403e805900ea2e7c24a8081170e0c2c56c833500ae021c58e4081805a066457c4075802a01f45af802d15f216442c7827b051212f403a807b006a122c5d8823b045e1daa02cc57500ea016203ec24516be00b457c802914a606541418289163a09541858b8718fe185c6e3831a805300a45a040758b1e16340e6402996be00b457c81c900fa067458e802903462e7c25a857d06522dd43048ba900ea10da014cb1d033a2d7c1418289005201940338a9f03062b62014c19d03922d7c0168af904f6162c144845f012a29f470d802900822dd455c823909420c94116860f11be1fc4054864b01020baa03ecb5f005a2be407a8b1d03d62e7c0d1807c83d707b45af41c996be00b40e481eb04a22e7c58e81ed805a))) (q (ReplayFast.packedGroup 6 0x10bc22686390d52066406f84f91d8e07743d182ed05fe1e541dd83f30f7907763e0842f089a053c33a816081bf1f04217844d05ae0b6420385fb0282028c1ea814f0cea11741cf86390d5206646be80df1d8e05843d140df8f8210bc22682d705b2101c2fd81410146053c33a845d03320d943d180df056a1d4c077873b15161b4206fc7c1085e11340a7867508ba037c3684199833210fc11581c183821f4a0ccc1dd038a15440cc823483bb1f040ee819903f907763af87cb0f720fd43e041998f8210bc1d3819883831f0421782d905ae112c75986b10bfe19d422e81ef046e070421f81dd0f8210bc16c82d7046617ec7598675048e38b438586f507f61c5437d80fb16961bf405a86ba848f077438587c107ea1c0a0e0c1c1046e07743e0844b085e0b6416b8eb30cea11742c386390d5208cc2fd870b0e1e0fec14f81eb0e7218a437d80fb150e1bf211bc1dd0f82112c21782d905ae3acc33a845d0bfe1ac40f7820083bb08dc16c82d70f823acc358844b104616a40fd82b303b908de3e0844b085e0b6416b8eb30cea11741cf85870c721aa411985fb0ebe08dc09f814101f6028c12385990c5213e41ea81c11afa1bf2123c70f05721f04217844b05b20b5c759867508ba161c06f86e8846f1f0416c82d708963acc35882650b5108d63e086d707f21b92119c7c1085e0b6416b85870896101a112c5550a96009a0f5c2d905ae07aa03ac50509fe01d2104c5ad0b3d080638083f90e1507f636c83ed0dad07ee38183ed0e0107c60b086fc839b10fc115419985b20b5416b81cd0192115c136819883df3a9c1c98d0283d7239421d8d80839b03240e641dd8ab21be2041c2ed154a103427c80831af107662cc84f91549073616a82d708ae35b40a541c58fa607066b186e083530b6416b84070c0e052206fc2d905ae101c30385fb0296037c0a04199873619920c6c2a11039032e06580c910f900ee262803a82b333bc5fa818f198902f605e84010351055e05a81559ac2050a0a7c2d705b218da07fc2090f3103d6225844d1149034e22e844b089a22fc1fc88a4817b0adc1d3851d150102d6215814e815f0a9422081c4812312f4364400180020732040c00103b901de000819880eb000407a404f80020242022c00100e9009e0008044804b009c000c04f000200940aa8097030e11fc23b81fa809f0094000804e804b0004012872680630a0420c85ae80430dcc65e8c9503162f9a00dc1891989004e6778cbd031a3252000c013003600040ab86df0fa21c1c163820b0d6e17cc112401b8002006c0aa80210dbe1c1c16782cb041a0564393841901a6184c1938c5b019200c45494013890a11fc23b84890f7d000616781eb0026083c03b8001017a020405787670e5a05f43c540af8f0a09246db870681030b3c5ad81fc80ef004c0aa82cf058e0b2c1078159083216bc3938613064e00c42ef400180260554165820f01fe000409880770c261c9a000c01300020b3c16382cb041e03fc1198115026207ac0aa812d015e020469f861304021c62040c155083a00a45af8ab9185e0dcc11b81d880ef16341618d3e80270004242847f08ee122411a82cf058e0b2c12380770dce1afc35c86c10b0a0a7415a801302b207f469f86eb163a07bc0f886c5010217c2009c5850d7e004c0aa802115ee2d6c05a8a7b0fda07043614077891211dc242847f046a0b3c16382cb00ee091e54e8a9f1a7d087621680e683fb0b3c16382cb03f9000600086de80ff1cd44fc405b843a3aa201bc05b032a01fa01ac0350b01000e01b800282bf0e9c0af405d805a0172120c43f1a4d08ee1518d9683470aa444740638346018a0c1c27f0305070e2818ac08383070c0e041ef83e207ba11cc27d0a85075e0eb8ade845f128c2d0422d8946236a0c1c28d030508ae15281c484530eb447741c58b66167a0acc15702b2163415f8290825f162c1b44103858a0a4203bc0cb01921bc2000c58b0026006c00082ab025e34fc11c82cf038a083c105856f00ee149c081871f0dda02a4068412f858e0b24117812e8003004c01080b5000108967568744800304bc16782a5132e0002100cab715ee08b45ad40018b16121423b8001059e0a941638d3f082214442cd41c5859e07aa055c44d0155050e14b8734825f055c0aa82a503c20002081c3ab0f3903460ed80c7171502f615182cf058e2c7458d8d3e815f05640aa8240815b348c3568d0304023a9a012c47f08ee055413589950afe265427089cb0266055411f8155001e00d43b5833919190006000802504e61fb2027c155191a013c667402580020aec3c28025015a000415e82ad0ec21d143b9821505321614242847f08ee12240d9863d0d5602bc3df40258002009415e86f10dde1bcc0d9829505761bdc1568215057e1c442c386b90e0a17e4756402580020af415d82bf0036055401080250ef21d2c3c58767017a1cb44e580d10dd6031c6138c2d186a0924611822d025e307205ec15502fa057463d402580020aec15f847f091215ac0128001057a006c01080d10576004c05a8143017a1ccc08186c48287004c01080b50e621b0c081c0c708a902f62c38001055a085405e85ff044a1b9c35f875f04a21b5205ec00105760ab405e861d0ebe091a012c001057a008400980250e5e1d943a686c102061d7c3aa8113016a) (q (ReplayFast.packedGroup 6 0x10bc5a9845d0cea35fc08f805f0b2a0a4202fc139083e106433c83eb085e045406281470092101442e4019836a0a9c04a80431b35000e06b8002802f017c2ff4003876615fc1d382c90aa216dc03282cf002e156401482a30a52070c05a8133048e000c5958043012a00642aa854b044a09842568b97070e165472e4247885e21640e688cc816b096c45e80a3016602c45a9842f018a36e417540178afe0ea404f88bd0006010c343897d012a005c093813305c20134123409f885e21640e688d111a602d446440658052083c032806b013e0b9c05980b11afe0094044857f03590b9e15182bd036a083c33c82911afe037c2a8855903f708846a48172813f083c2db809f02de368a04fc1b5041e0a8c07782e50a1a13bc0b94065841e0a8c0fd82e705ea019429f809f0ae20b94281822485eb083c1d983a704e50bc60658c3d183e0c2461842e78afe0b9a175cb8108b904de09b861085d3058c59986cc83f715fc06b820f05ce07ec0998ae9034d07ee164820f16fa0ed4173820f054604cc0d782fb075200a42a882e91b42255c00f81b703f60a42174c2e1048f260c1fb8247015225da173c20f03590b960f384ab03c10b8e0ce826085c30e9c16f80c7186d0b7e0a788ba85bb0ef429b8bbf004d0b6e1d5897e85b308942ca8bbe81eb03d422e86731a46076c44f42d7875623e2169c29f05a50b560668274858f155416342d380be1ac2166c43f1c5909ae0878c4a84d3098c1358268859706e401342c7846e276a161c52903850ace26284bd06a50aae2d682aa855b110465642ab8386020205ec88b017a21ca154c9bd086a282214cc4a709c5038666e8c3b01c22f7a14ac0491b450a3e1d581cc84b3048c09380c500b20962146c82f07ee20da145c81b106e10cc4244289826e2512143c2370b45091612280b1004907a67318e9303d10a0e1d08832850327cc22e41038b1a06d4081427b977e020213ac44d0d1509ce0658c3684df059c013426b84de0fe4135426f829a2032136c82707f22082135c14d102109a642683f91079099e27b802684c71f8c1fc87e684c314242818026848b091401241fd9d1a07f20cdc19b02b1097e4c183f91331095626a84db004d072e0e580ea81bb2fcc62280dd183109461dd822504930bd4578424580b20d6a0fdc5590b29047e73684ea818b049c062410184fa3aa2076c3bb087a3a42062c1230049030e41f800b046615bc0cc80c304162b8a061c00b107e08cc2b78199076207ea005ca0b001608cc41f85b3085e253c50a88a9010b3494102400b846616cc41f82c9059e002c0da8085018626ac4538a0f112e17cc0a1866313d5030e04285b30cc610bc456819908ba19cc33a85f50186223444181571129030e4f781431359002e11985b70b6620fc50588ad04aa10bc23d88a9048a092421786730cea348c2fa825103b603140618757131e259468f871501da047c080800a8493092422e425584aa142c5058c6514220fe44fd4255941622b40cc842f115211743398d2303b622344c741fb907e07ec06b8c4484a70db41d8425183b6340c4c741998332282a124c3a71415091e60b8c1307962ffa0e2c28b009d001e00381c4801709d400542378a0e14040134235852e0502078c1db1a4619cc226842b01e108ce0028a1283bb17d408cc67501cd045e00b8d9e81b713e420540579a922212002c0571416077441f8233074e20fc002844d1151001621688a908ba19d4508867b0bea1a841fc86410e82239448d80fb02a224a41588099022e046400280da846720fc151820b035331740d441dd941620fc0ee83a7085a08cc456845d0cea17d4545894e846710b4454844d08ba19cc7558d23169e154c49441dd847616d445481f5142905860ee8160843f039c6b58b4e843b10b422e8d5d0cd102d60ee80b48403076c6918673043907c61d6867a80af015c41f81f1006626244d588a7141a34e42fe8c6a83e320fc216898b115207b60f681da80af20fc0f88a1511520ae4505842d00ae0e9c54041fd9bc60e2a0f8c83f0b6a04ec0f880bf01ae0e9c0fd8901188a0ecc0f5cc33188607ac0c78349177107ee064896e83e322a4226898b129e054c588419b8336326a0f5cc431866064462341dd8cea17d45db41cd889a173c0ed419d8b1e087a002c0050339071600285be8017001400541c18bc21ce20d4c675043906661d589ec829f0e9c05e410588960e841ab8c6b019a14741ce40df8416021201dc6b1104500262f986730d3e1ce4314845c800b001401d870f03821f0400485510ebe07ea004c00500761c3c0e087c1039a0802002c585038200ec3e0842f000a1544100870b07760fec37d844903d6053c07d8675185e07c2002c00500761c0a002c29f0b0a07043e0842f08d6002400282d908c60b5c22383f507da0fcc0f584070c72053c07d85fb0d5219d439c8c490b321174051839f06ca037c2da8581001e08c408285450b8e1a5206fc7b30f4218943c9403b8f82113421782d905ae00ec06f8585053e101c31c85fb0d52312434d87ae807700ec2c280df83321f3201dc03b0f82113421782d705b2101c2fd819901f607ac38a810f0eed00ee3e0842f089a0b5c16c84070c0e07140cc83d701be099414b829f03521ddc08a81510f122a9c3de83bb08b604d401d83ea81bf0f5c16b82d90f82) (ReplayFast.packedGroup 6 0xc08182a3011e022c0988133048a0404168400381c2027400f80710006040c06b808f01160e9c12289b10246019409983bf00e6312c02d842f01ce19dc2f180eb0146043419f806307d6004c204841503f9043662b8ced16c2345c11883c91341040e04e801f0006019407cc01b023a0082070c3a70766007c06b8158813b007c038800301f2035c151820f05a20afc049856f0fbe0384051837d073e092c0b18bf9013903e6151820f003e01c406b82d104fa09fc21c80f501f10276217809c81f3035c1d980e081eb04c409980891d520912038c01f01ae0622033c2bb0339007e00f81730006019c2d680e480cf007c15e820b036a000c151806700e206742b380f500d208dc2b285b880e3007c07a80710416019c06f82bd036a000c2dc812f1afe07ea07ac06b003d01c600f820b00ce037c0da82a30b66040c0388069022e35fc17280b397a20882038c01f0b5a319a034c20b036a0a8c0c7406780a619e4023c4f90b75007e0338069003e000c02380d7076201c419f81310116023c12283bf01e901c61d880d7059e0a8c072845b0b1a0ec445e833d097a139428484a7016203e41bd80b30512091412c807081f30ec4129836f03c9011e06b8046809708dc0f34047803e10bc034806700060ec4025845b008e0cfc098808b011e0fac1df8244808f10bc0238c4b02120434096803f0489011e1cf804707f223f2033c0d700cd02c6251892a80b30a1407c805880970e9c025406981ae0ecc033404b8096073442c4067874e0b3c139404b91a607e44284047919e073442d401f81ae007c04982f4808b019c03486b2805b1594072401f803e00b4001820f008a096c5fc83b2808b083c05980b1018a04d40228071060e066a016c01f000600b4164820f009615942dc83b1087e083c151825b0252011c6d0803f026a042402c819d056602f621f82868097159c08940478776012c02383d2805b007c00180bd0592083c15183b104b63684016843f034a077c2d141379bf206b2016c5b90b1a116c0d681a502c6073c14880f70d6637e474f83d6805304a40468028803f00b4049801e813b034c33a85f50e7208d4154814f12d500b6016809d026a03ec3318003085e039c33986751a4617d4217813f11ca099456d8888817b083c0b6409d841e049c09181a502ca091200fc3b3003d00e60dc855f004d00b61d8801e805302240cb401f8592083c151801f005200b401c403f860e01c2016c093016202cc0628135005a0c1c31f834d02c612a43bf402d816609140d2802d039e04da01cc01f041e024c12d4029803e024c1d3801f041e096c0518029085e039c33986751a4617d40a0813d04ca0a5c07d8135022a0f8c1f381a5105a05bc01680390b6602f4226814880530d341a9804b09be0c0200fc20f0006007c014809d007e02240988245077e318c07ac3eb08b6039633185b8813b0a8c631808d011204c40998245077e3aa41f58285081210540f483848053096c05180b3016210bc06280e7026a19d407d8d76803f083c00182a303ae007c014803f1b420b2410782a312ae06dc04e819d0aca159c2dc8529046e369427b826e805315942af85670b7208dc0f281e702ce0b2a00fc1d70112075c01482c90546039401f89571b42007c0db81330522355c2ca40e583ae0e9c10783dd01ca04c40998c6f095e061c17840e5841e19e400181cb03ae0e9c16482a3044a0bec0988133085e08a411782e909c60b7467483eb01ca116c07a8984845307940f3816302ce0a1402c82dd01f108960b281af18d207920ebc003041e044c25e81ac8397083c0018c630337044c25f81ac832f04cc02d8244822706b414c81a4816f083c1518129026a011c7068da5003e058c0894039888602dc6d08aec80070a8c0018d970071063e077829503c500e60c7800301ae15442948197163e019401c81c3032a160201cc3a7076206442c083410071065e1d383b3031e000c66e4191940e33220c7c5510a52063c0e182510aa214a4107800300ca063c0e18581032206541d941918006154429481c30b0206440cac54b04a906461d381d7198623dc676418f81ae000c0c4c3b1074e05660658c4481cb03941e283c702663152072ccff02660f24627405f80be03940ac8189179e0f145e94159978e0f145e140e5832a063c64083c518f9017e4e6805f0316106a02fccbb078a32da00cc41f05b9004e00980190322065c641401b82b2066c5f381931979006600d8ca680071544151800300be06d406f820b057a01ac00c81d303fe351c0bc8b3b03c50066105801880bf035c02f40c19d8e22e204fc2d30b55017e02f8003059e08a404f808b011e09141df89b1024615fc0328073012e10bc1d38273067e0fac2048415088a07f422e80a30395027e11482cf00be000c2db8551085e0e9c04f80c108ba19dc2f1857f076201cc2db82a3012e2cac0998131048e089405180cb01c9091e1a58de31cce104c359422586760f9401683e107ae110c2128225037213c40f3422586ba08940db82e484530b3c02f8065028f15fc45e411f85be21f2060c44b089a22ea04fc2d7013d02d620a86b280cb0e9c123405f8006083c00cc4e11589000e2ac806500060a8c10582bd0032154402f820b02e639f445e405f8052019400182a304160af403580c101be06d42db85510452)))) (q (q (ReplayFast.packedGroup 6 0x21c204bc42b0005005e14f8016812b0534427408990da0fe4434407d8fc6053c4524079829a2812032c44b1175017e45b83f9113d01161d387e4807f10f40e4402d92d200160228005007e2674016805f05420064032803b966e00ea032cdd912e500fe4ce802d00be112c21682a10032025422e86730cea1ab42288b3710e900b602f842f00ca21f4059803f005a0ae43d3406580be267c2db875f00ca261c1f6898e80bf21f4488809d101d00b616d8091133500160228005005a21f44078553003225cc2168447154e348c33983a708b900b60228005005a266a002c005008900fe409875f101900162da82bf01c6154401f8005088e017c1088079085a046c04c8b1f006d017e43087db012a19ea01fc55100fa113404b8089007e266c3af855312d900fe2178aa7023617fc04c85f5007e017c0488813040a245204bc07d089a15441f68089931a20fc4878091033219ea03ec5511102218443c87db0122111c16d867a808b025c03e887f054220440448985008a244c00c844d085a02c41f9845d12f60e7c1d5808313010116408844d008a19ec4c0839f075a020c4bd4089811202ce1f68018816319cc33a8d2310322a9c10b897480fb01f404b80b11222164c2b183fb016602d61fa8232816725fc135897881630fe44c140a1874a117204ec0c9074e1a3204bc09713320fd44c5409793360b3412f4095874e1f6a048c441009102260448810811f1ce476380a301b5023635085f5053e1ce44728599014603ec27c81aa81170fd44cc40899d56244a03ec3f5003101e62a9897280e70fb441b4071885e039a037c18303fd01b608d824d04f1004610a817d154e046c126400d80220034095403188220824018406b842e01a64508e06809f0ab427f85050101009e2d88623009e152403b81bd004d013e23c804e80cf041c0858024805b16c44ed8501005901962a582c680c70d5425f834c80bf0b6c405405d903e029c492405b8196203a001c3a10005010e0dd804280b30a1413b823c80af26a43af89b4809b1d74339404b88a22242024c5b71d79011e4198205127d01161d5821c80870b0440e4009853e10ac004403f8756203a01cc5f9040900de1d38144805f0e9c141402d8b620712014c2bb0319007e0178036803300040614015853e0742001c2b505a90006151800104160af416880030052000400185670416037c15e81b50546006400a819d0ab216e411b80ef00d2078c0ff80ff009209c2001c0010006006400f802d057a082c0da81ff1a92369a016c0df0b6e01ac0e9828b077600b409c84191a9a031403683ea805b01ac6bf80df057a0a8c016850905b100b615e820b036a0a8c0bd805703fd007e00c800101be0af410581b5003e16e40358d7f022e04440fd812e803f037c15e820b036a0a8c2db806b00d235fc08b811105ca007c0f0401980020af410581b50b5a07fa00ac053008e0442009cc6b102100060098001000610bc0168bf9101e05143f280cd007d004e000801900060a8c2c6855108b60afc01c85af01ae01e423881b909ea381c168804b01f2004c022804303aa01f40bc80a10029012e06b87ef0ff61f5c066824e80731544001800108b6006415182cf00b21fe404b88bd008604c409980450d66025419d83d68003000c00082690096000c00080390b020654146400180960a8c15f801908b616bc03c847103720b442a88e0709ea035c00187f901f2004c0ea8043105602840bc89b10001012e001804b059e09a400180d7003216dc01687f9051a051c045808f00b9012e0018019059e15442d9805b1056012c045808f01ae013402ec24513620a2a026c003089210bc141845d0ce6348c026404b809622f402e84bd05de139202ec8bd097a139411684a70486017c29d883880b71fec1fc87f6807f1f9401f82b9056a205202cc4e9097a139425380b109460bcc0f183d717f206dc706404d901e31ac3f2404b87620a0c0c8401981ae006201fc2750fc90066107801900060abc15f85290302203a01cc2c3005b1f94407884b020a20ca00cc0d7003100a62ac802c803300a404980190052083c48e81a502ce0aac07240298032083c01c802900b500e600c820f0546018c01c804b009a068426b8185007d013600c80630006083c0d381af02c604cc07a8537105e0fdc17f8836809700e402586630afe16e2025c0390a52070c10781a7035e059c013853501e900e62b08551041e0a8c01c81a709c6142401fc95903c60a1407a403982ce0aaa00cc0390126000c41780190ab20fec4234039841e0a8c00c81a5035a059c048891d09b2159429485b9007e00e40e781df025216ec0338027016e02d427b403f841e06b426c81a502ce0a8c183806f0072073c0ef8067017a02da01cc55f0072012a00cc0d70032024c00c820f00060a8c4178c63026204cc046808907ee20dc1dd804d00b21a1c06c81e28033018c10781ad09b206940b1816502ce24741d882a305920064032834d1cce01c42dc8241087e04b4084803f0b461654037805c80e3116c1f58081024e033c07b827a80cb0a8c10781a502ce018c0d684d902c60b2400c891d000604dc03285b9080609a2032c20f034a0c1c03782c902ce0a8c1f481350ab602040798bbe80c7083c02dc1ad034a059c048401f81660172001c01f0476035c03880e1003e) (q (ReplayFast.packedGroup 6 0x8c0078ebf0346002c2238025003e011433986750cf61ab42fa87dd1d3200fc057402587ea21b200dc00f059a006c01880270b71008e007844d003e003c08781510046003c0128b6d00a208cc3398d23154e19d401b8095041a02b44994051821e03b411384e1012604d41f483b106a5010e0358802806b0fd44ad40258036008c007810f006a00c402a85b90542009c11980511bce010c10b8121024a0092028c3f5139e2a9c2ff85f51d5a211a01ac01b0046003c4ad83f504660144013c027006a144a028c0230b7200c201bc5f51d5a209201ac20d0b1a043c1dd845b004e359c27c805306e1009e08782a10ac2016469b823d07aa05ac10d807704cd008e007844d003e003c0878059102e09f41668ebf0016068c3398d23154e1adc01f89d2803f008c00f8aa3006d007e0178022801f003c4358051003e009c01a405f929a0fb44a84035885e014400f800f089a024401a802f08b900d6339888d12bd007e007895b07f2251a007c05f00a20244028805f00de10bc05c85b7017613e401a8581001e1f940538205183617dc30f81c702b608fc09681331802007c5da405f80be01be0378073085e2814042883680e701bc0288073013a212c03a8d25146101d6048883280e710bc03783f9144a0214423406f80a201bc013c2c50b621d64013809f081234ac2d7406f803616cc03a405180de0144400406f80a201bc3f2402582d20092037c051085e3ae40378849106e16141698017089a212c7538d03072e0e4c22e86730cea18ec2fa83c315d501be2a8806380e620fa018c07500610146028842f00de3aac0338233057a2414031406f80a210bc755844d00d2154411983ed12960a841d3845d004219d41588b37124d01a60fc895e80a33aac435401b803600c4028810f18ca270411f405180d2211c034805080bb3ab42f98d2314222a9c4e7403196da00c475c405187f220da027c04f046500c6755806900620144217805d043e24c202ec02101ce0ac402e867480d710bc10f892e806301a4217886f00620462034c05f00a23aac2178063843e018a033c3ed07ea2522031c92707f224ba028c2a100a2006a02ec5f50e72023402e40318bea1ce4046803080a3085c68d404f87ea2102018c0a9014e219a010c3a7019209d200dc0510036042c043801b00f2162c150804f00a200c4167854f1179006e09a811500a201e4150806700d63afc0438021003605c447184e909ca018c1cf801b09d201a40f5806f085e0264064826c80df1124044867b04c501ae1508051059e22f41678c911b160202033c06b018622f2028c0790b160a840188067021e013c055842f00a2034c3398d230d5a208c058406780f200c409a806700de0b3408a80ab085e014406980990ce6239c6918d1e815721541fc885a80df0454150806f059e08f415e8ebf043202f428c817e80cf04d41508217024a068c6f3812911c601ac6d6806680f300c42dc80790156042c04340ab80f20af401885b900d2006c6e08059040d01e6055810f00f102f6095823d050a033a055cb4700f1020611c823c80df08f413e8219017901a60e9808680cf0d44476404f842e0494021806680630a84062806902ee16cc037810b025a021c0288031009e3a9405d83b1108a03745b087f2806316cc018847301560354204822a80df01a406285b3054200c40bb81350102325c028806f009e0ec44838ceb1a2101be1628473047a02ac1428219019e04aa034c06f0216043c03c8069059e021a034c06f021e01e415082c505a201a445e40d987da0fd4500407980a223f41fc80d880df01bc0408078817b04ac11e88a31ba5020616780bc80f301bc15082c500f222f2037c2a100a203641fc88fd07ea08cc1dd80db00de0b3c752851f010101be162806f05a1036e6488249076233a206cc4490ff619ec46340cf9146081a062c2a10b1a085c092804300ce3a52061c2cf003502f664b801a80f3324403c823c808704e402140b190be239c5a787fc80bb02a402e40af8fd60814438403b854200ea03ec0fb00f901be2b0806e81570b1403b81f715f501be16285ad0ab601ba034c5ad047201a204fc5b113b502562da8074810f006c714802080fb0a6c217813e80f30a1410d807703fd01d61508954807f16cc75f4013888216cc03a859a8007006401680031152004c4a780ab107d004e0168003115227b41198091107e002c04f8ebf13f5000e01680130856000c01f406586be021c2fa86a114623b1c402403f802600b40008065007e1f94435866f117101963f2886b0756019433d403f800216cc1af80bb07420ec42e58c18802700fc0168013085e0004419844d162217fc2fa8046802700b401f801300fa03b40008079056a1134066814b0bfe005c2fa80951d5a257203ec03f005a004c0008091059a01f204fc44d162217fc1fc85f51d5a256a03ec07d07f201e203ec847144a296c4ad4013805a02bc2a8800101da01f400988371d56251a009c01707f2076c009407d94460fe4501403f805a00fc00080c301da02440008551117202f4224807d01623aac3f582b7013d02f628e88ba807f00fc2d28001017900fe000803f01871f840af8866807f22ec05780c3018a10bc01b844900be117433a83bb007d0316135805e818700043f48eab10dd02f605880b79d561f92058c7d9029e) (ReplayFast.packedGroup 6 0x3e407814d002d0026004800f003225fc0ab802c8033001c4ce400f818e2924078800713ed0026419800f089a005c4468008802f001c425400f802e2124423875f001e018a00bc00f007d004e0598014801f000400a400d857e006c2908172800f0054003820b01be05dc00a800704160a8c3018007001a005400980010466111c217845d0cea00f400a8001046600341fa89ba801b001c00785b3001a00bc1d8801504163372007c00f000e0054151820b0c0610bc00c80250cea008c00b4025888e0fd414040238bea31740a189f4801f001c00a82a30416180c007401b836a082c15180ef02220b8a007c0150032005c00780d9085e0774025401787ea211a008c0190029001e00880070b66035c01783b1188a032c02d8833012e1f92008c007001b16cc2b7803a800f0054006880f002202fc016800110fa154c00340118002022c119400d802a00340008233088e10b40088161053e08041d3889908ba19d42fa86a10e7204fc06080a301f613e40f9802680230a7c21687e518d6025c0668023056a17fc00b8833105e09d43508837073e0762006c99b11722124005c42f03d9001e00c80d701960e9c1f68007138a260c00888fc800f111c1118025000e23344b982570036046c1db818b032630946148c3f001a080a003c0a501520a5c217844701d2076c15a85ff07e617d438a80fb01fa002c2c2809b000e00444e18a87137d002e00580111211009606881c1133500861d588988023095c15a8010803b112c217801c8037085412b82b100d9001e0158006802b009400d800310d6113400a80290cea17d40328bb7004100560128015127d00860a1891e803700dc21f822b0086009400a844d00360ae421780211001005601d80450466011c0218015085e00dc01280350aca2fe410f8922808b011c01d842f006e10f4012800300920bb403886750bea1a840258045123d012e38a80fb150d012601a80470076005421780250006245c49c80e7074e0fd433a89370c3616d44d240478086113401d8015085e00dc21e8025100a1ffc01cc08305da0e7c22e86750bea1a840224035808600ec00a842f006e0094023803505da10bc073843d0ce619d469185f50d42011401c4047804a2002021c02510d500d60fc893a802b009400a8035007608cc02380490aca0fec0214049885e0fec40181f912c1011e1fd886c807710bc012803b10d601a4400403b809200da01ac015004a00d200ac0370ebe10bc21e802507e608cc2a88449014219cc33a8d23002a21bc01cc8050526258a012c025016e10bc226802f08ba19d42fa8a31008d00960128039006e00ec0258bf90169009605b8039006e00ec0258049009a0fd4755842f089a20fc012807d18950136755884a80973aac4234049887a08aa01fc3f5107d00e605b842f006e00ec22680390ac600fc33d845d0cea20cc2fa86a1087a0bb4022c08f039100e67558038807f0e7c041802e80773aac417803b016e00dc22685630b2607c4419803f07e608ca01fc43d085e005433a814508b900ee01d80b707f611340f88846807702dc22681f1007300dc3af8848806f00e40028946803f0eac2f2401b803e006a002c00500720fe44ad4005807200142a883ed129d001601c8005100200dc4af400580721f6400188630852001201cceab106e3aac75b8eab0852000c3f2844d10360fb441f85511096009421a4037885207e2018c8bf009622aa014c42b08ba0eac400402787da227a012c5f30bea2c1c69186ad03dd008e15a80cd074a09d2007c3f5001d007e40383ab1285006e2178003100e250c490815508b9004e1d3881a801f0fcc4f0400b8ebe2742002c1dd0869000e21782a1003e006c111800f0016000c00285b5057e169c1f680251d561f8a002c2a10016001400f81b30036004c0118e471172084c2c2829d11760adc01c87e48047088c005800307da006c44f401f90d6006e011801f0446003c0058003054216d415f82d107da006a012cd370bce2db200dc2230016001400780030036160441b8d37033e2db2011c01f0026088c0058003000a008c1f682a1042e391c00d883b007620f2011c2230016000c1f682a1003e004c00280231c8e084c0d982b5004a161414e85c10bfe2a9c55d8824804b006c57389d08047006c41b401f801e007c2a9801f042e004c111800b00060f741508e4707da017c01d894a803f007c111800f0016000c15085b5057e0b4410883ed128e179c69b401f8446002c001895f1bb224b2009c223001e002c00183dd0092104420480910b6e02e42c5858100f6375c06a80610a22120427980290ae5003e111800b001e0094001400f885e088c005800307ea001400f82230016000c1f983f5000a003c0878012803f006c4234013900624dc1478a871281003e00782230016004c001401b82a62aea009c3dd00ce3aac027400f8446002c00183dd113a088c0058005001e000c1ee801b003e004c41a89f301a2210200fc3dd13fa155c420401b8446002c1fa8002801f088c005800307ba227403383dd07ea0174420400b801e043c0a8801b001e002c3af8b6d00a208cc223842f0046025400f86730cea1ab42fa803708a202ba00dc00f00161d7c5b680510466111c011810f02a2025400f8865009a22ea005c01b0046002c119802587ea22da005c42f0036))) (q (ReplayFast.packedGroup 4 0x16dc0054027803e009616780208047000c00f400180020102010c0010275007e0008842803b000450d401b8002282a00cc001115d005e0008952802b00044c84013800227c2008c00113fd003e00089c68017000450c400980022872003c0011205001600089ae800700cc000c0010006037c0044001800e00040048015000a07d44434007800226dc0038011078200041fa8056800f000400989a8800b000400389b8800300040048015000a002c007820b054606a445c800904160af42f4400f80220fcc1f68849106e005c417400b800a10bc0088447002a0004004800b001e082c15181f518ba19d4010845c801f0004002800b002a00240fa87e4801721240ab89f4800b00441f980070016003c00289e5002f10f42178011088e00e2007c001000e289a005c297085e00442238001000e002c00b816113ed002e00389f9109e007c03f4001854a002415e80150416259c00c801107ea002400a8001000e002c217800f0a1603bc05182350be61ab44468030801f00441fa80150012082c00581b5057a003a00cc01107ea002400a820b036a0af443d800b0cc6003e4f9801d0fce055c44d400b800e2892004c0070012047c3f280098012003c00580190036266c21681f88037198c00a40198032002e005800e800b001c50280b30009) (q (ReplayFast.packedGroup 3 0x1614000800f004216d40058003000a085469c853d0d4a1aa435586270b9a3a6c0ad80190562081439c863d002e028c0d88e04800f00240038a490031001e00f80c90031000600f80190002001c0a68008800f007c00080290016008400c8023000a16cc00e8d390d3e348c2b28abb00350006014800b0042008c0028015000200242d9801d1a7214f435488b50b9a005c0a187390026028c0064001804e0054014800b0032008c00285a5111a22cc00085f3000e0a9421a814304ba0044009843f0056198c00b402b837e05740ba8c848053008400c85750b6a00a4004843b0aae005444681f50be6081400b4029803a) (ReplayFast.packedGroup 0 0x7c012801f000e05dc00e843b053e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23333 : (runProg 6 (evenMask 217) (s23333,get4 s23333 0) p23333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h64 h72 h76 h80 h83 h92 h96 h103 h108 h120 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1197 u83 83),(R (R Z5847 u56 56) u120 120),(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨(R u45 Z2299 45),(R Z6931 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3463⟩,⟨⟨Z164,(R Z5233 u79 79),Z164,Z164⟩,⟨(R u93 Z1491 93),Z6114,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),(R (R Z7498 u83 83) u122 122),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3794⟩,⟨⟨(R u14 Z476 14),(R (R Z5404 u56 56) u120 120),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1763,(R (R Z6408 u83 83) u92 92),Z1763,Z1763⟩,⟨Z2769,(R Z7747 u64 64),Z2769,Z2769⟩,(R Z4227 u79 79)⟩,⟨⟨Z957,Z5556,Z957,Z957⟩,⟨Z1969,Z6586,Z1969,Z1969⟩,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4492⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4842 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1304,(R Z5867 u112 112),Z1304,Z1304⟩,⟨(R u109 Z2325 109),(R Z7055 u83 83),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3536⟩,⟨⟨Z244,(R Z5295 u79 79),Z244,Z244⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6180,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u49 Z2532 49),Z7542,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3874⟩,⟨⟨(R u76 Z541 76),Z5442,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1828,(R (R Z6452 u24 24) u92 92),Z1828,Z1828⟩,Z2831,Z4280⟩,⟨⟨Z1031,Z5591,Z1031,Z1031⟩,⟨(R u39 Z2032 39),Z6674,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3208,Z4611⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4891 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1358 u122 122),Z5992,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2363 109),(R Z7124 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3620⟩,⟨⟨Z300,(R Z5312 u79 79),Z300,Z300⟩,⟨(R u93 Z1590 93),(R Z6246 u24 24),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R (R Z7604 u64 64) u83 83),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,(R Z3994 u72 72)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5478,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1854,(R (R Z6492 u24 24) u64 64),Z1854,Z1854⟩,Z2965,Z4345⟩,⟨⟨Z1101,(R Z5675 u112 112),Z1101,Z1101⟩,⟨Z2136,(R Z6778 u64 64),Z2136,Z2136⟩,Z3323,(R (R (R Z4695 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5208 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1438 u12 12) u32 32),(R Z6056 u24 24),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u49 Z2492 49),(R Z7322 u83 83),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3729⟩,⟨⟨Z360,Z5353,Z360,Z360⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6356 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2674,(R (R Z7684 u24 24) u64 64),Z2674,Z2674⟩,(R (R (R Z4035 u56 56) u72 72) u120 120)⟩,⟨⟨Z907,Z5507,Z907,Z907⟩,⟨Z1936,Z6534,Z1936,Z1936⟩,(R u123 Z3042 123),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨Z1142,(R (R Z5783 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u123 Z2229 123),(R Z6829 u92 92),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3393,(R (R Z4775 u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4816 u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1228,Z5852,Z1228,Z1228⟩,⟨(R u109 Z2313 109),(R (R Z6970 u64 64) u83 83),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3488⟩,⟨⟨(R u76 Z175 76),(R Z5244 u79 79),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1495 93),(R Z6124 u24 24),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),(R Z7506 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3811⟩,⟨⟨(R u76 Z489 76),(R (R Z5413 u56 56) u120 120),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1812 u103 103),(R Z6416 u83 83),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2779,(R Z7775 u64 64),Z2779,Z2779⟩,(R (R (R Z4240 u56 56) u79 79) u120 120)⟩,⟨⟨Z991,(R Z5572 u112 112),Z991,Z991⟩,⟨Z1974,Z6608,Z1974,Z1974⟩,(R u45 (R u29 Z3124 29) 45),Z4507⟩⟩,⟨⟨⟨Z35,(R Z4859 u72 72),Z35,Z35⟩,⟨Z1316,Z5935,Z1316,Z1316⟩,⟨(R u45 Z2330 45),(R Z7084 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3572⟩,⟨⟨(R u14 Z262 14),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1533 93),(R Z6192 u92 92),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),(R (R Z7565 u64 64) u122 122),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3878⟩,⟨⟨(R u76 Z548 76),Z5448,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u44 Z1832 44),(R Z6460 u24 24),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R Z2837 u103 103) u120 120),(R (R Z4299 u56 56) u120 120)⟩,⟨⟨(R Z1038 u83 83),(R (R Z5634 u56 56) u120 120),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z2041,(R Z6688 u64 64),Z2041,Z2041⟩,(R (R Z3234 u59 59) u64 64),Z4652⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1368,Z6010,Z1368,Z1368⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7207,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3637⟩,⟨⟨(R u39 Z309 39),Z5331,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z6256,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R Z2649 u56 56),(R (R Z7635 u24 24) u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩,(R Z4010 u72 72)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5491,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1863,(R Z6500 u92 92),Z1863,Z1863⟩,(R u123 Z3026 123),Z4362⟩,⟨⟨(R Z1119 u24 24),(R Z5699 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z2152 44),(R Z6805 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3328,(R Z4706 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5215 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1472 29),Z6064,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2497 49),(R Z7328 u83 83),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3737⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5373,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1736,Z6368,Z1736,Z1736⟩,⟨(R Z2679 u120 120),(R Z7706 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩,(R Z4043 u72 72)⟩,⟨⟨Z923,(R (R Z5517 u56 56) u120 120),Z923,Z923⟩,⟨Z1948,Z6546,Z1948,Z1948⟩,(R u123 Z3046 123),Z4422⟩,⟨⟨Z1146,(R (R Z5798 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u123 Z2235 123),Z6839,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3413,(R (R Z4782 u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4823 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5857 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2317 109),(R (R Z6991 u64 64) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3496⟩,⟨⟨Z183,(R Z5255 u79 79),Z183,Z183⟩,⟨(R u93 Z1499 93),Z6136,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),(R Z7514 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3837⟩,⟨⟨Z505,(R (R Z5427 u56 56) u120 120),Z505,Z505⟩,⟨Z1818,(R Z6430 u83 83),Z1818,Z1818⟩,⟨(R Z2783 u120 120),(R Z7807 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4250 u79 79)⟩,⟨⟨Z998,(R (R (R Z5577 u56 56) u112 112) u120 120),Z998,Z998⟩,⟨(R u39 Z1984 39),(R Z6620 u122 122),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4865 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1323,Z5974,Z1323,Z1323⟩,⟨(R u45 Z2334 45),(R Z7099 u83 83),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3585⟩,⟨⟨Z283,(R (R Z5304 u79 79) u112 112),Z283,Z283⟩,⟨(R u29 Z1565 29),Z6214,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),(R (R Z7572 u24 24) u83 83),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3882⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5452,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u44 Z1836 44),(R Z6472 u24 24),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2916 u59 59),Z4318⟩,⟨⟨Z1042,(R Z5645 u112 112),Z1042,Z1042⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R Z6708 u64 64) u122 122),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,Z3291,(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5194 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1386 u59 59),(R Z6026 u64 64),(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨(R u45 Z2394 45),(R Z7256 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3644⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5338,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u96 (R Z1654 u92 92) 96),Z6274,(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩,⟨(R Z2653 u56 56),(R Z7643 u24 24),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(R Z4015 u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5498,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1868 u108 108),(R Z6512 u92 92),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u123 Z3031 123),Z4386⟩,⟨⟨Z1128,(R (R Z5703 u56 56) u120 120),Z1128,Z1128⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6809 u83 83),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3351,(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z5221 u79 79),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6080,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2507 113),(R (R Z7342 u24 24) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩,⟨⟨(R u65 Z434 65),Z5380,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1751,Z6382,Z1751,Z1751⟩,⟨(R u113 Z2713 113),(R (R Z7726 u64 64) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4198 u79 79)⟩,⟨⟨Z929,(R Z5527 u112 112),Z929,Z929⟩,⟨Z1956,Z6556,Z1956,Z1956⟩,(R u123 Z3050 123),(R Z4452 u112 112)⟩,⟨⟨Z1167,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1167,Z1167⟩,⟨(R u44 Z2245 44),(R Z6855 u64 64),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3427,(R Z4786 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4831 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5863 u56 56) u112 112) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2321 109),(R Z7015 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3506⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5281 u56 56) u79 79) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1507 29),Z6152,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),(R Z7530 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3861⟩,⟨⟨Z529,Z5434,Z529,Z529⟩,⟨(R u44 Z1823 44),(R (R Z6440 u83 83) u122 122),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2787,Z4262⟩,⟨⟨Z1005,(R (R Z5581 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u39 Z1996 39),Z6656,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R Z3182 u64 64),Z4596⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4886 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1354 u92 92),(R Z5982 u24 24),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7115 u24 24) u122 122),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3594⟩,⟨⟨(R Z296 u72 72),(R (R (R Z5308 u56 56) u79 79) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1569 29),(R Z6232 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2591 49),(R (R Z7579 u83 83) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5471,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1847,(R Z6480 u24 24),Z1847,Z1847⟩,Z2952,Z4334⟩,⟨⟨(R u93 Z1077 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2095 45),(R Z6747 u64 64),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R (R Z3311 u112 112) u120 120),(R (R Z4679 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5204 u56 56) u79 79) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1417,Z6040,Z1417,Z1417⟩,⟨(R u45 Z2398 45),(R (R Z7291 u64 64) u122 122),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3675⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5345,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6292 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R (R Z7659 u24 24) u64 64),Z2664,Z2664⟩,(R Z4027 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5502 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1905 109),(R (R Z6524 u92 92) u122 122),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u123 Z3035 123),(R Z4401 u112 112)⟩,⟨⟨Z1136,(R (R Z5757 u56 56) u120 120),Z1136,Z1136⟩,⟨(R Z2187 u122 122),(R Z6821 u24 24),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3359,(R (R Z4769 u72 72) u79 79)⟩⟩,⟨⟨⟨Z154,(R Z5229 u79 79),Z154,Z154⟩,⟨(R u93 Z1487 93),(R Z6092 u122 122),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R Z7376 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩,⟨⟨Z455,(R (R Z5386 u56 56) u120 120),Z455,Z455⟩,⟨Z1759,(R Z6400 u64 64),Z1759,Z1759⟩,⟨Z2734,Z7735,Z2734,Z2734⟩,(R Z4207 u79 79)⟩,⟨⟨Z933,(R (R Z5547 u56 56) u120 120),Z933,Z933⟩,⟨Z1963,Z6578,Z1963,Z1963⟩,Z3067,Z4466⟩,⟨⟨Z1183,Z5816,Z1183,Z1183⟩,⟨(R u44 Z2254 44),(R Z6889 u24 24),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3456,(R (R (R Z4795 u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4810 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1198,(R (R Z5848 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u45 Z2300 45),(R Z6948 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3464⟩,⟨⟨(R Z165 u12 12),(R Z5241 u79 79),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1492 93),(R Z6118 u83 83),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),(R (R Z7500 u64 64) u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3797⟩,⟨⟨(R u14 Z478 14),(R (R (R Z5408 u56 56) u112 112) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1765,(R Z6410 u83 83),Z1765,Z1765⟩,⟨Z2770,(R Z7760 u122 122),Z2770,Z2770⟩,(R Z4231 u79 79)⟩,⟨⟨Z959,(R (R Z5568 u56 56) u120 120),Z959,Z959⟩,⟨Z1971,Z6588,Z1971,Z1971⟩,Z3105,(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4843 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1307,(R (R Z5869 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u109 Z2326 109),(R Z7056 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3538⟩,⟨⟨Z247,(R Z5296 u79 79),Z247,Z247⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z6182 u83 83),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u113 Z2549 113),(R Z7543 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3875⟩,⟨⟨(R u76 Z542 76),Z5444,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u44 Z1829 44),(R Z6454 u24 24),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2834 u103 103) u120 120),Z4288⟩,⟨⟨Z1034,(R Z5593 u112 112),Z1034,Z1034⟩,⟨(R u39 Z2034 39),Z6676,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R Z3209 u122 122),Z4615⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4894 u56 56) u72 72) u112 112) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1359 u92 92) u122 122),Z5996,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z7127 u64 64) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3632⟩,⟨⟨Z302,Z5318,Z302,Z302⟩,⟨(R u93 Z1592 93),(R Z6248 u24 24),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2613 113),(R (R Z7611 u64 64) u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5480,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1856,(R Z6494 u92 92),Z1856,Z1856⟩,Z2969,(R Z4350 u112 112)⟩,⟨⟨Z1114,(R (R Z5676 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u44 Z2140 44),Z6796,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3324,(R (R (R Z4696 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5209 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z6058 u92 92),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u49 Z2493 49),(R Z7323 u83 83),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3732⟩,⟨⟨Z366,Z5354,Z366,Z366⟩,⟨Z1712,(R Z6358 u92 92),Z1712,Z1712⟩,⟨(R Z2675 u120 120),(R (R (R Z7686 u24 24) u64 64) u122 122),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(R (R (R Z4036 u56 56) u72 72) u120 120)⟩,⟨⟨Z920,Z5508,Z920,Z920⟩,⟨Z1937,Z6536,Z1937,Z1937⟩,(R u123 Z3043 123),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨Z1143,(R (R Z5784 u56 56) u120 120),Z1143,Z1143⟩,⟨Z2230,(R Z6831 u92 92),Z2230,Z2230⟩,Z3395,(R (R Z4777 u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4817 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1229 96),(R (R (R Z5853 u56 56) u112 112) u120 120),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u109 Z2314 109),(R (R Z6971 u24 24) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3489⟩,⟨⟨(R u76 Z176 76),(R Z5246 u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1496 93),(R Z6126 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),(R (R Z7509 u24 24) u122 122),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3813⟩,⟨⟨(R u76 Z499 76),(R (R Z5414 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1814 u103 103),(R Z6420 u83 83),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2780,(R Z7786 u64 64),Z2780,Z2780⟩,(R Z4243 u79 79)⟩,⟨⟨Z992,(R (R Z5573 u56 56) u120 120),Z992,Z992⟩,⟨Z1975,Z6610,Z1975,Z1975⟩,(R u109 (R u93 Z3141 93) 109),Z4510⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4861 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1317,Z5956,Z1317,Z1317⟩,⟨(R u45 Z2331 45),Z7087,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3575⟩,⟨⟨Z263,(R Z5300 u79 79),Z263,Z263⟩,⟨(R u93 Z1535 93),Z6196,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z7567 u24 24) u83 83) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3879⟩,⟨⟨(R Z564 u79 79),(R Z5449 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u44 Z1833 44),(R Z6462 u24 24),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4300 u56 56) u120 120)⟩,⟨⟨(R (R Z1039 u83 83) u92 92),(R Z5638 u112 112),(R (R Z1039 u83 83) u92 92),(R (R Z1039 u83 83) u92 92)⟩,⟨Z2045,(R Z6692 u122 122),Z2045,Z2045⟩,(R Z3235 u64 64),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1374,Z6012,Z1374,Z1374⟩,⟨(R u45 Z2385 45),(R (R Z7226 u64 64) u83 83),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3639⟩,⟨⟨(R u39 Z310 39),(R Z5335 u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6260,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R Z2650 u56 56),(R (R Z7637 u24 24) u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(R Z4011 u72 72)⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5492,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1865 u108 108),(R Z6502 u92 92),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u123 Z3028 123),Z4366⟩,⟨⟨(R Z1121 u24 24),(R Z5700 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2156,(R (R Z6806 u24 24) u83 83),Z2156,Z2156⟩,Z3335,(R (R Z4711 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5218 u56 56) u79 79) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1474 29),Z6068,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2502 49),(R (R Z7329 u83 83) u122 122),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3738⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5375,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1737,Z6370,Z1737,Z1737⟩,⟨(R Z2680 u120 120),(R (R Z7709 u92 92) u122 122),(R Z2680 u120 120),(R Z2680 u120 120)⟩,(R Z4046 u72 72)⟩,⟨⟨Z924,Z5519,Z924,Z924⟩,⟨Z1951,Z6548,Z1951,Z1951⟩,(R u123 Z3047 123),Z4430⟩,⟨⟨Z1147,(R Z5802 u112 112),Z1147,Z1147⟩,⟨(R Z2237 u108 108),Z6840,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3417,(R (R Z4783 u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4824 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1254,(R (R Z5858 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2318 109),Z6993,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3498⟩,⟨⟨(R u76 Z187 76),(R Z5271 u79 79),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1500,Z6146,Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R (R Z7519 u92 92) u122 122),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3843⟩,⟨⟨(R Z510 u78 78),Z5428,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u44 Z1820 44),(R Z6432 u83 83),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2784 u120 120),(R Z7811 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4254⟩,⟨⟨Z999,(R Z5578 u112 112),Z999,Z999⟩,⟨(R u39 Z1987 39),(R Z6626 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3158,Z4579⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1327,Z5976,Z1327,Z1327⟩,⟨(R u45 Z2335 45),(R (R Z7106 u64 64) u83 83),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3586⟩,⟨⟨Z292,(R (R Z5305 u79 79) u112 112),Z292,Z292⟩,⟨(R u29 Z1566 29),Z6216,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z7575 u24 24) u83 83) u122 122),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3884⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5453,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1837,(R Z6474 u24 24),Z1837,Z1837⟩,(R u123 (R u113 Z2933 113) 123),Z4322⟩,⟨⟨(R u29 Z1044 29),(R Z5646 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R Z6719 u24 24),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,(R u96 Z3294 96),Z4663⟩⟩,⟨⟨⟨Z88,(R Z5196 u79 79),Z88,Z88⟩,⟨(R u123 Z1402 123),(R Z6028 u64 64),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨(R u45 Z2395 45),(R Z7264 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3647⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5339,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6280,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2654 u56 56),(R Z7644 u24 24),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(R Z4016 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1869 u108 108),(R Z6514 u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u123 Z3032 123),Z4387⟩,⟨⟨Z1132,(R (R Z5704 u56 56) u120 120),Z1132,Z1132⟩,⟨(R Z2184 u108 108),(R (R Z6815 u83 83) u122 122),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3352,(R (R Z4719 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5222 u79 79),Z141,Z141⟩,⟨(R u93 Z1484 93),Z6082,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R (R Z7352 u64 64) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3758⟩,⟨⟨(R u65 Z440 65),Z5381,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1752,Z6386,Z1752,Z1752⟩,⟨(R u113 Z2714 113),(R (R Z7729 u64 64) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4202 u79 79)⟩,⟨⟨Z930,(R (R Z5528 u56 56) u120 120),Z930,Z930⟩,⟨Z1957,(R Z6560 u122 122),Z1957,Z1957⟩,(R u123 Z3051 123),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨(R Z1169 u24 24),(R (R Z5811 u56 56) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z2247 44),(R Z6862 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3451,(R Z4787 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5864 u56 56) u112 112) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2322 109),(R (R Z7035 u64 64) u122 122),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3527⟩,⟨⟨(R u65 Z221 65),(R Z5282 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6160 u122 122),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2529 49),Z7531,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3866⟩,⟨⟨Z531,Z5437,Z531,Z531⟩,⟨Z1825,(R (R Z6446 u64 64) u83 83),Z1825,Z1825⟩,(R u39 Z2803 39),Z4274⟩,⟨⟨Z1009,(R (R Z5582 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u39 Z1999 39),Z6660,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R Z3205 u122 122),(R Z4602 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4887 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z5984 u24 24),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7117 u24 24) u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3595⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R (R Z5309 u56 56) u79 79) u120 120),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6238,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2602 113),(R (R (R Z7585 u83 83) u92 92) u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z3983 u72 72) u79 79)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5472,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1848,(R (R Z6482 u24 24) u122 122),Z1848,Z1848⟩,Z2958,Z4335⟩,⟨⟨(R u93 Z1082 93),Z5650,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2110 109),(R Z6763 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3317,(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5205 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1422,Z6046,Z1422,Z1422⟩,⟨(R u109 Z2420 109),Z7312,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3684⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5347 u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6350 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2668,(R Z7661 u24 24),Z2668,Z2668⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z883,(R (R Z5503 u56 56) u120 120),Z883,Z883⟩,⟨(R u109 Z1906 109),(R (R Z6530 u64 64) u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u123 Z3037 123),(R Z4402 u112 112)⟩,⟨⟨Z1137,Z5768,Z1137,Z1137⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6823 u24 24),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3373,(R (R Z4770 u72 72) u79 79)⟩⟩,⟨⟨⟨Z160,(R (R Z5230 u79 79) u112 112),Z160,Z160⟩,⟨(R u93 Z1488 93),(R Z6098 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),(R (R Z7489 u24 24) u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3764⟩,⟨⟨Z459,Z5397,Z459,Z459⟩,⟨Z1760,(R (R Z6402 u24 24) u83 83),Z1760,Z1760⟩,⟨Z2754,(R Z7740 u64 64),Z2754,Z2754⟩,(R Z4215 u79 79)⟩,⟨⟨Z934,Z5548,Z934,Z934⟩,⟨Z1965,Z6580,Z1965,Z1965⟩,(R u44 Z3068 44),Z4478⟩,⟨⟨Z1184,(R (R Z5839 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u44 Z2259 44),Z6903,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3458,(R Z4796 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4811 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1199 u83 83),(R (R Z5849 u56 56) u120 120),(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u45 Z2304 45),Z6951,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3465⟩,⟨⟨(R Z166 u12 12),(R (R Z5242 u79 79) u112 112),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1493 93),(R Z6120 u83 83),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R (R Z7501 u24 24) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3799⟩,⟨⟨(R Z483 u12 12),(R Z5409 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1789,(R Z6412 u83 83),Z1789,Z1789⟩,⟨Z2777,(R (R Z7767 u64 64) u122 122),Z2777,Z2777⟩,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z960,Z5569,Z960,Z960⟩,⟨Z1972,(R Z6592 u122 122),Z1972,Z1972⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1309,(R (R Z5870 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u109 Z2328 109),(R Z7057 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3540⟩,⟨⟨(R u14 Z249 14),(R Z5297 u79 79),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z6186 u24 24),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2551 113),(R Z7545 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3876⟩,⟨⟨(R u76 Z546 76),Z5445,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1830,(R Z6456 u24 24),Z1830,Z1830⟩,(R Z2835 u120 120),(R (R Z4297 u56 56) u120 120)⟩,⟨⟨(R (R Z1036 u83 83) u92 92),(R (R Z5613 u56 56) u120 120),(R (R Z1036 u83 83) u92 92),(R (R Z1036 u83 83) u92 92)⟩,⟨(R u39 Z2035 39),(R Z6678 u122 122),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3211,Z4618⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4895 u72 72) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1360,Z6006,Z1360,Z1360⟩,⟨Z2382,(R Z7151 u64 64),Z2382,Z2382⟩,Z3633⟩,⟨⟨Z305,Z5320,Z305,Z305⟩,⟨(R u93 Z1594 93),(R Z6250 u92 92),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u123 (R u113 Z2615 113) 123),(R (R Z7622 u64 64) u83 83),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,(R Z4002 u72 72)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5489 u112 112),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1857,(R Z6496 u92 92),Z1857,Z1857⟩,Z2970,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R Z1116 u24 24),(R (R Z5689 u56 56) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z2150 44),Z6798,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3325,(R Z4702 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5210 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1468 29),(R Z6060 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2494 49),(R Z7324 u83 83),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3733⟩,⟨⟨(R Z375 u16 16),(R Z5358 u112 112),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1733,(R Z6360 u92 92),Z1733,Z1733⟩,⟨(R Z2676 u120 120),(R (R Z7696 u64 64) u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,(R Z4039 u72 72)⟩,⟨⟨Z921,Z5515,Z921,Z921⟩,⟨Z1940,Z6538,Z1940,Z1940⟩,(R u123 Z3044 123),Z4414⟩,⟨⟨Z1144,(R (R Z5785 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u123 Z2232 123),(R (R Z6836 u92 92) u122 122),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3399,(R (R (R (R Z4780 u56 56) u72 72) u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4819 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1232 96),(R Z5854 u112 112),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u109 Z2315 109),(R Z6974 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3493⟩,⟨⟨(R u76 Z181 76),(R Z5252 u79 79),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1497 93),(R Z6128 u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,(R (R Z7511 u24 24) u64 64),Z2522,Z2522⟩,Z3823⟩,⟨⟨(R u76 Z500 76),Z5424,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1815,(R Z6426 u83 83),Z1815,Z1815⟩,⟨(R Z2781 u120 120),(R (R Z7795 u64 64) u122 122),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R Z4246 u79 79)⟩,⟨⟨Z993,Z5575,Z993,Z993⟩,⟨Z1976,Z6612,Z1976,Z1976⟩,(R u109 (R u93 Z3147 93) 109),Z4556⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4862 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1321,Z5960,Z1321,Z1321⟩,⟨(R u45 Z2332 45),(R (R Z7095 u24 24) u83 83),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3581⟩,⟨⟨(R u14 Z267 14),(R Z5302 u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1553,Z6200,Z1553,Z1553⟩,⟨(R u113 Z2558 113),(R (R Z7569 u24 24) u83 83),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3880⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5450 u56 56) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1834,(R Z6464 u24 24),Z1834,Z1834⟩,(R Z2839 u103 103),Z4310⟩,⟨⟨(R (R Z1040 u83 83) u92 92),Z5642,(R (R Z1040 u83 83) u92 92),(R (R Z1040 u83 83) u92 92)⟩,⟨Z2048,(R Z6700 u64 64),Z2048,Z2048⟩,(R u123 Z3242 123),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4902 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1381,Z6016,Z1381,Z1381⟩,⟨(R u45 Z2386 45),(R (R Z7247 u64 64) u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3641⟩,⟨⟨(R u39 Z320 39),(R (R Z5336 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u96 (R u80 Z1648 80) 96),Z6264,(R u96 (R u80 Z1648 80) 96),(R u96 (R u80 Z1648 80) 96)⟩,⟨(R Z2651 u56 56),(R (R (R Z7640 u24 24) u92 92) u122 122),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R Z4012 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5493,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1866 u108 108),(R Z6504 u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u123 Z3029 123),Z4370⟩,⟨⟨Z1122,(R Z5701 u112 112),Z1122,Z1122⟩,⟨Z2171,(R (R Z6807 u83 83) u92 92),Z2171,Z2171⟩,Z3337,(R (R Z4715 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5219 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1476 29),Z6070,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),(R (R Z7331 u64 64) u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3739⟩,⟨⟨(R u1 Z408 1),Z5376,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1749,Z6372,Z1749,Z1749⟩,⟨(R u49 Z2682 49),(R (R Z7711 u64 64) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4190 u79 79)⟩,⟨⟨Z926,Z5525,Z926,Z926⟩,⟨Z1953,Z6550,Z1953,Z1953⟩,(R u123 Z3048 123),Z4434⟩,⟨⟨Z1148,(R (R Z5803 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u44 Z2243 44),(R Z6847 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3418,(R Z4784 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4825 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1255 29),(R (R Z5859 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2319 109),(R Z7008 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3503⟩,⟨⟨(R Z190 u72 72),(R Z5279 u79 79),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1505 29),Z6148,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R (R Z7521 u64 64) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3848⟩,⟨⟨Z512,Z5429,Z512,Z512⟩,⟨Z1821,(R Z6434 u83 83),Z1821,Z1821⟩,⟨Z2785,(R Z7814 u64 64),Z2785,Z2785⟩,Z4258⟩,⟨⟨Z1003,(R Z5579 u112 112),Z1003,Z1003⟩,⟨(R u39 Z1989 39),(R Z6628 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z3180 u64 64),Z4583⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4873 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1329,(R Z5978 u83 83),Z1329,Z1329⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7107 u24 24) u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3589⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5306 u79 79) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1567 29),(R Z6224 u122 122),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),(R (R (R Z7577 u24 24) u64 64) u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3885⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5466,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u44 Z1838 44),(R Z6476 u24 24),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u123 (R u113 Z2934 113) 123),Z4330⟩,⟨⟨(R u93 Z1070 93),(R (R Z5647 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R Z6730 u64 64),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,(R u96 Z3297 96),Z4670⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5201 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1407 u83 83) u92 92),Z6035,(R (R Z1407 u83 83) u92 92),(R (R Z1407 u83 83) u92 92)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7269 u122 122),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3649⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5340,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6284 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2662,(R (R Z7651 u24 24) u64 64),Z2662,Z2662⟩,(R Z4022 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5500 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1870 u108 108),(R Z6516 u92 92),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u123 Z3033 123),Z4394⟩,⟨⟨Z1133,Z5707,Z1133,Z1133⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z6817 u64 64) u83 83),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3355,Z4730⟩⟩,⟨⟨⟨Z147,(R Z5223 u79 79),Z147,Z147⟩,⟨(R u93 Z1485 93),Z6084,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R Z7361 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3759⟩,⟨⟨(R u65 Z441 65),Z5383,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1755,(R Z6392 u122 122),Z1755,Z1755⟩,⟨(R u113 Z2719 113),(R (R (R Z7731 u64 64) u92 92) u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4203 u79 79)⟩,⟨⟨Z931,Z5529,Z931,Z931⟩,⟨Z1961,(R Z6568 u64 64),Z1961,Z1961⟩,Z3052,Z4462⟩,⟨⟨(R Z1172 u24 24),(R (R Z5812 u56 56) u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2248 44),(R Z6873 u64 64),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3452,(R Z4790 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4836 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5865 u56 56) u112 112) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2323 109),(R Z7041 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3528⟩,⟨⟨(R u65 Z227 65),(R Z5292 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1509 29),(R Z6166 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R Z7538 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩,⟨⟨(R Z534 u12 12),(R Z5438 u112 112),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u44 Z1826 44),(R (R Z6448 u64 64) u83 83),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u39 Z2807 39),Z4276⟩,⟨⟨Z1027,(R (R Z5583 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u39 Z2001 39),(R Z6664 u122 122),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R Z3206 u122 122),(R (R Z4606 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4888 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z5986 u92 92),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 Z2360 109),(R Z7120 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3596⟩,⟨⟨(R Z298 u78 78),(R Z5310 u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z6242 u83 83),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u123 (R u113 Z2603 113) 123),(R (R (R Z7587 u64 64) u83 83) u92 92),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,(R Z3986 u72 72)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5474,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1850,(R (R Z6484 u24 24) u122 122),Z1850,Z1850⟩,Z2959,Z4336⟩,⟨⟨(R u93 Z1083 93),Z5652,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2121 109),(R Z6766 u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3319,Z4687⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5206 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1428,(R Z6052 u83 83),Z1428,Z1428⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7320 u24 24) u83 83),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3725⟩,⟨⟨Z354,(R (R Z5348 u56 56) u120 120),Z354,Z354⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6352 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2669,(R (R Z7666 u24 24) u64 64),Z2669,Z2669⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z894,(R (R Z5504 u56 56) u120 120),Z894,Z894⟩,⟨(R Z1920 u103 103),(R (R Z6531 u64 64) u92 92),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u123 Z3038 123),(R Z4403 u112 112)⟩,⟨⟨Z1139,(R (R Z5770 u56 56) u120 120),Z1139,Z1139⟩,⟨Z2189,(R (R Z6826 u24 24) u122 122),Z2189,Z2189⟩,Z3375,(R (R Z4772 u72 72) u79 79)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5231 u56 56) u79 79) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1489 93),(R Z6100 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),(R Z7491 u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3767⟩,⟨⟨(R u14 Z465 14),(R (R Z5399 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1761,(R (R Z6404 u24 24) u83 83),Z1761,Z1761⟩,⟨(R Z2757 u56 56),Z7742,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R Z4219 u79 79)⟩,⟨⟨Z941,(R Z5554 u112 112),Z941,Z941⟩,⟨Z1966,Z6582,Z1966,Z1966⟩,(R u44 Z3072 44),Z4486⟩,⟨⟨(R Z1195 u83 83),Z5842,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u44 (R Z2265 u12 12) 44),(R Z6905 u24 24),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3460,(R Z4798 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4812 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1200 u83 83),Z5851,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6958 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3467⟩,⟨⟨(R Z167 u12 12),(R (R (R Z5243 u56 56) u79 79) u120 120),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1494 93),(R Z6122 u24 24),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R Z7504 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3800⟩,⟨⟨(R u76 Z488 76),(R (R Z5412 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1800,(R Z6414 u83 83),Z1800,Z1800⟩,⟨Z2778,Z7770,Z2778,Z2778⟩,(R (R (R Z4238 u56 56) u79 79) u120 120)⟩,⟨⟨Z989,Z5571,Z989,Z989⟩,⟨Z1973,(R Z6600 u64 64),Z1973,Z1973⟩,(R u45 (R u29 Z3121 29) 45),Z4506⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4846 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1315,(R (R Z5871 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2329,(R Z7083 u24 24),Z2329,Z2329⟩,Z3566⟩,⟨⟨(R u14 Z261 14),(R (R Z5298 u79 79) u112 112),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1531 93),(R Z6190 u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),(R Z7556 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3877⟩,⟨⟨(R u76 Z547 76),Z5447,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1831,(R Z6458 u24 24),Z1831,Z1831⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4298 u56 56) u120 120)⟩,⟨⟨(R (R Z1037 u83 83) u92 92),Z5618,(R (R Z1037 u83 83) u92 92),(R (R Z1037 u83 83) u92 92)⟩,⟨(R u39 Z2039 39),(R Z6680 u122 122),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R (R Z3233 u59 59) u64 64),Z4650⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4898 u56 56) u72 72) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1362,Z6008,Z1362,Z1362⟩,⟨(R u45 Z2383 45),(R Z7162 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3635⟩,⟨⟨Z308,Z5324,Z308,Z308⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z6252 u92 92),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2628,(R (R (R Z7631 u64 64) u83 83) u122 122),Z2628,Z2628⟩,(R Z4009 u72 72)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5490 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1860,(R Z6498 u92 92),Z1860,Z1860⟩,Z2972,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z5698 u56 56) u112 112) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z2151 44),(R Z6803 u122 122),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3326,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5213 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1470 29),Z6062,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2496 49),(R Z7326 u83 83),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3735⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5362,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1735,Z6366,Z1735,Z1735⟩,⟨(R Z2677 u120 120),(R (R Z7704 u64 64) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(R Z4042 u72 72)⟩,⟨⟨Z922,(R Z5516 u112 112),Z922,Z922⟩,⟨Z1943,Z6540,Z1943,Z1943⟩,(R u123 Z3045 123),Z4418⟩,⟨⟨Z1145,(R Z5797 u112 112),Z1145,Z1145⟩,⟨Z2233,(R (R Z6838 u64 64) u92 92),Z2233,Z2233⟩,Z3410,(R (R Z4781 u72 72) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1238 96),(R Z5856 u112 112),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u109 Z2316 109),(R (R Z6981 u24 24) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3495⟩,⟨⟨(R u76 Z182 76),(R (R Z5253 u79 79) u112 112),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1498 93),Z6132,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),(R Z7512 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3830⟩,⟨⟨(R u76 Z501 76),Z5425,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1817 u103 103),(R Z6428 u83 83),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2782 u120 120),(R Z7805 u122 122),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4247 u79 79)⟩,⟨⟨Z997,Z5576,Z997,Z997⟩,⟨(R u39 Z1983 39),Z6616,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u109 (R u93 Z3150 93) 109),Z4564⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1322,Z5968,Z1322,Z1322⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7096 u83 83) u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3582⟩,⟨⟨Z270,(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120),Z270,Z270⟩,⟨(R u29 Z1564 29),Z6212,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R (R Z7570 u24 24) u83 83),Z2575,Z2575⟩,Z3881⟩,⟨⟨(R u76 Z593 76),Z5451,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u44 Z1835 44),(R Z6470 u24 24),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2893,Z4314⟩,⟨⟨(R Z1041 u92 92),(R (R (R Z5643 u56 56) u112 112) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6706 u64 64) u122 122),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3261,(R (R Z4659 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4903 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1382 u59 59),(R Z6020 u122 122),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7249,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3642⟩,⟨⟨Z321,Z5337,Z321,Z321⟩,⟨(R u96 (R u80 Z1652 80) 96),Z6272,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨Z2652,(R (R (R Z7642 u24 24) u64 64) u92 92),Z2652,Z2652⟩,(R Z4014 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5495 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,(R Z6510 u92 92),Z1867,Z1867⟩,(R u123 Z3030 123),Z4374⟩,⟨⟨Z1127,(R (R Z5702 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2180,(R Z6808 u83 83),Z2180,Z2180⟩,Z3341,(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5220 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1477 29),Z6072,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),(R Z7335 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3741⟩,⟨⟨(R Z429 u13 13),(R (R Z5378 u56 56) u120 120),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1750,Z6378,Z1750,Z1750⟩,⟨(R u113 Z2708 113),(R (R Z7722 u64 64) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4194 u79 79)⟩,⟨⟨Z927,Z5526,Z927,Z927⟩,⟨Z1954,Z6552,Z1954,Z1954⟩,(R u123 Z3049 123),(R Z4450 u112 112)⟩,⟨⟨Z1160,Z5806,Z1160,Z1160⟩,⟨(R u44 Z2244 44),Z6848,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3422,(R Z4785 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4828 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1281 93),Z5861,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2320 109),(R Z7013 u122 122),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3505⟩,⟨⟨Z194,(R (R Z5280 u79 79) u112 112),Z194,Z194⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6150,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2527 49),Z7523,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3854⟩,⟨⟨Z524,Z5433,Z524,Z524⟩,⟨Z1822,(R Z6436 u83 83),Z1822,Z1822⟩,⟨(R Z2786 u120 120),(R (R Z7816 u64 64) u122 122),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4260⟩,⟨⟨Z1004,(R Z5580 u112 112),Z1004,Z1004⟩,⟨(R u39 Z1993 39),Z6654,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R Z3181 u64 64),Z4594⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,(R Z5980 u83 83),Z1341,Z1341⟩,⟨(R u45 Z2337 45),(R Z7110 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3591⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z5307 u56 56) u79 79) u120 120),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1568 29),(R Z6230 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),(R (R Z7578 u83 83) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3886⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5470,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1845,(R Z6478 u24 24),Z1845,Z1845⟩,(R u113 Z2939 113),Z4332⟩,⟨⟨(R u93 Z1076 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2084 45),(R Z6736 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u96 Z3303 96),(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5203 u79 79) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1415,Z6036,Z1415,Z1415⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7271 u64 64),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3651⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z5342,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6290 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2663,(R Z7652 u24 24),Z2663,Z2663⟩,(R Z4023 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5501 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6520 u92 92),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u123 Z3034 123),Z4397⟩,⟨⟨Z1134,Z5754,Z1134,Z1134⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6818 u24 24) u92 92),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3357,(R (R Z4768 u72 72) u79 79)⟩⟩,⟨⟨⟨Z148,(R Z5225 u79 79),Z148,Z148⟩,⟨(R u93 Z1486 93),Z6088,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),(R Z7369 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3761⟩,⟨⟨(R u65 Z446 65),(R Z5385 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1756,(R Z6398 u64 64),Z1756,Z1756⟩,⟨Z2731,Z7733,Z2731,Z2731⟩,(R Z4206 u79 79)⟩,⟨⟨Z932,Z5542,Z932,Z932⟩,⟨Z1962,Z6572,Z1962,Z1962⟩,(R u44 Z3066 44),Z4463⟩,⟨⟨Z1178,(R (R Z5813 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u44 Z2253 44),(R (R Z6882 u64 64) u122 122),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3455,(R Z4792 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4840 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1293 93),(R Z5866 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2324 109),Z7045,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3531⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5294 u56 56) u79 79) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6168 u64 64),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2531 49),Z7540,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3873⟩,⟨⟨(R Z536 u12 12),Z5441,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u44 Z1827 44),(R (R Z6450 u24 24) u92 92),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2828,Z4278⟩,⟨⟨Z1028,Z5586,Z1028,Z1028⟩,⟨Z2030,(R Z6672 u64 64),Z2030,Z2030⟩,(R Z3207 u122 122),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1357 u92 92) u122 122),(R Z5988 u92 92),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u109 Z2361 109),(R Z7122 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3613⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z5311 u79 79),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z6244 u83 83),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2604 113),(R (R Z7596 u64 64) u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3990 u72 72)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5477 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1851,(R (R Z6490 u24 24) u64 64),Z1851,Z1851⟩,Z2962,Z4342⟩,⟨⟨Z1095,(R (R Z5668 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z6770,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3320,(R (R (R Z4694 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5207 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1437 u12 12),(R Z6054 u24 24),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2490 49),(R (R Z7321 u83 83) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3726⟩,⟨⟨Z357,Z5350,Z357,Z357⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6354 u24 24),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2670,(R (R Z7681 u24 24) u64 64),Z2670,Z2670⟩,(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨Z906,(R (R Z5505 u56 56) u120 120),Z906,Z906⟩,⟨Z1924,(R (R Z6532 u64 64) u92 92),Z1924,Z1924⟩,(R u123 Z3041 123),(R Z4404 u112 112)⟩,⟨⟨Z1140,(R (R Z5775 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u44 Z2198 44),(R (R Z6828 u24 24) u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3382,(R (R Z4774 u72 72) u79 79)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5232 u79 79),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1490 93),Z6108,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R Z7493 u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3793⟩,⟨⟨(R u14 Z466 14),Z5401,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1762,(R (R Z6406 u83 83) u92 92),Z1762,Z1762⟩,⟨Z2768,(R Z7745 u122 122),Z2768,Z2768⟩,(R Z4226 u79 79)⟩,⟨⟨Z944,(R (R Z5555 u56 56) u120 120),Z944,Z944⟩,⟨Z1967,Z6584,Z1967,Z1967⟩,(R u123 Z3083 123),Z4490⟩,⟨⟨(R Z1196 u83 83),(R (R (R Z5843 u56 56) u112 112) u120 120),(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6909,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3462,(R Z4803 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23333 ok23333)
