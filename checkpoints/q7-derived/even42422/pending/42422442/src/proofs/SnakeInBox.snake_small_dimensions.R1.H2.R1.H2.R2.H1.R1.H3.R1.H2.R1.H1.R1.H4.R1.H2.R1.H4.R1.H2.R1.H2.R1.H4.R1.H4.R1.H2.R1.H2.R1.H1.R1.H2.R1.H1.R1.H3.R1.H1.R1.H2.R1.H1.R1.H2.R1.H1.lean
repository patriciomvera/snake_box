import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 17181638744) (lf 57349)) (node (lf 1351717) (lf 7527091320773662916632) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1130537656284774412) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 101164465455116) (lf 1908841) (lf 1908841))) (node (node (lf 9740205143287027277830) (lf 3219847) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 116560447045686) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 891802896575283236) (lf 5839167571) (lf 5839167571)) (node (lf 61030076637231) (lf 134150351650836) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10035244966473436872716) (lf 86866653634590) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 93091568025198314593337380) (lf 819749695953223724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311240331416) (lf 16845946950) (lf 119311240331416) (lf 119311240331416)) (node (lf 7986798679) (lf 140749836845088) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346069) (lf 8264916043329066860560) (lf 48929945346069) (lf 48929945346069)) (node (lf 417835) (lf 100061330128950) (lf 417835) (lf 417835)) (node (lf 140752589668568) (lf 10066509832) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178761) (lf 972878680487821360) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3457357) (lf 1153056759033544792) (lf 1597575)) (node (lf 1368103) (lf 1008889885857857560) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 972862741193359374) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742795) (lf 90169483231246) (lf 7315742795) (lf 7315742795))) (node (node (lf 112709673787531) (lf 10939924496) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189316623) (lf 131955086458956) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307530437) (lf 11141341222) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913457) (lf 10066722838) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 1080971124630487086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1135001672419557420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810587) (lf 15838961772) (lf 1810587) (lf 1810587)) (node (lf 7852466233) (lf 15838576672) (lf 7852466233) (lf 7852466233))) (node (node (lf 48932092846089) (lf 954842291477528592) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056347) (lf 1080987063388209230) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 140748494503944) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 140753326932016) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 15637880999) (lf 98967589650476) (lf 15637880999) (lf 15637880999)) (node (lf 1663051) (lf 1071941933398343700) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1153052356020912142) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863553039) (lf 13087653934) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071961176664260774) (lf 138554572243056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 138005219033136) (lf 65426915254295) (lf 65426915254295)) (node (lf 13651122103080490516530) (lf 9076770944255903072278) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 7822230218758660702340) (lf 6420151563962208682000) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505339063) (lf 95663283617838) (lf 135802505339063) (lf 135802505339063)) (node (lf 8389369933) (lf 1099005862830047336) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719037) (lf 11006246948) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302683) (lf 123155503644696) (lf 1302683) (lf 1302683)) (node (lf 4094042145) (lf 138001057775624) (lf 4094042145) (lf 4094042145)) (node (lf 6778560549) (lf 972886377069330440) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 9076897063737167347768) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 11677646894) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 16844718112) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 1107966880112705556) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 711647915559436422) (lf 14227767363) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691421747) (lf 1080950779504345118) (lf 3691421747) (lf 3691421747)) (node (lf 5973401673) (lf 891820488761327684) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 1071947978161569824) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834835) (lf 9664315408) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 7822320306140008218676) (lf 31339772813337) (lf 31339772813337)) (node (lf 6375989279) (lf 9529573384) (lf 6375989279) (lf 6375989279)) (node (lf 17249042672) (lf 135250937036836) (lf 17249042672) (lf 17249042672))) (node (node (lf 2214846481) (lf 8855211858086892765208) (lf 2214846481) (lf 2214846481)) (node (lf 46734412161093) (lf 738675560435449868) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 140753998102536) (lf 7986864231) (lf 7986864231)) (node (lf 3178801) (lf 127556637229126) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 135255500439656) (lf 90119)) (node (lf 10773348923200854310916) (lf 9298059816646293913624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 698139315632504846) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161865) (lf 8707754992490189996044) (lf 7584161865) (lf 7584161865))) (node (node (lf 80396297311661228071944203) (lf 3441021) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130304812884133) (lf 138550679928886) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916691) (lf 16845668388) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 1153051256911921172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731948684) (lf 783720904101576748) (lf 9731948684) (lf 9731948684)) (node (lf 134702591025331) (lf 900814488709169196) (lf 134702591025331) (lf 134702591025331)) (node (lf 761939) (lf 1130534361642156102) (lf 761939) (lf 761939)) (node (lf 16577872054) (lf 1044942872669356064) (lf 16577872054) (lf 16577872054))) (node (node (lf 31337759301641) (lf 783705505234534416) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 8855446061760190873654) (lf 1548459) (lf 1548459)) (node (lf 827427) (lf 1107967979624251400) (lf 827427) (lf 827427)) (node (lf 3326217) (lf 140749836845104) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 95668115193886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 1107970730014720014) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 1071934784022118414) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552868493) (lf 10200834072) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 15033172046) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007239381) (lf 1107976778201088038) (lf 134705007239381) (lf 134705007239381)) (node (lf 1657386792662171696) (lf 7969822184643240591382) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 83418980840614172431630340) (lf 900827140072210486) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796951) (lf 7822230230848925761582) (lf 31339772796951) (lf 31339772796951)) (node (lf 1826971) (lf 16375832692) (lf 1826971) (lf 1826971)) (node (lf 1693418338862694456) (lf 2097184) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119307280507029) (lf 9298113855443775946768) (lf 119307280507029) (lf 119307280507029)) (node (lf 499757) (lf 9298239993616737894484) (lf 499757) (lf 499757)) (node (lf 1990819) (lf 393224) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 140753998102576) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 15570616484) (lf 11543363628) (lf 15570616484) (lf 15570616484)) (node (lf 99740291179273090748661770) (lf 738675561106538518) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057873101) (lf 6789077440436839301140) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43433863536647) (lf 13422362659) (lf 43433863536647) (lf 43433863536647)) (node (lf 8781505959233624260750) (lf 8855211861385427648542) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 1130512370469748792) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 9076897045045469675542) (lf 16577880275) (lf 16577880275))) (node (node (lf 17044108140563) (lf 7526956208386795044880) (lf 17044108140563) (lf 17044108140563)) (node (lf 100617327796375) (lf 1080959575597432878) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 1130537662727225452) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345131228) (lf 8560118002699601379364) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18144022421519) (lf 6420178589958019465240) (lf 18144022421519) (lf 18144022421519)) (node (lf 175925887434784) (lf 1269768) (lf 175925887434784) (lf 175925887434784)) (node (lf 15638241445) (lf 15838576648) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131685) (lf 100067638165556) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1269792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007368016167084) (lf 8707610881700160389140) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 783713206178758790) (lf 1597526) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 92487031301390908245950482) (lf 9298167906335885885470) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972287513) (lf 1130522266879852612) (lf 48933972287513) (lf 48933972287513)) (node (lf 139104664330421) (lf 393248) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488019) (lf 131951059927056) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 8265060178308352278580) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 81367081844744) (lf 1843297) (lf 1843297)) (node (lf 141304157569248) (lf 11140464678) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 53328528744465) (lf 7527055291976643887128) (lf 53328528744465) (lf 53328528744465)) (node (lf 97926681115941660810297348) (lf 1130504670935449612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 76969035431948) (lf 7986798631) (lf 7986798631)) (node (lf 3195187) (lf 135253218738246) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 135255768875116) (lf 1106053)) (node (lf 11611185285) (lf 8855355973274968883224) (lf 11611185285) (lf 11611185285)) (node (lf 1035937878814244998) (lf 85221681004558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257865) (lf 81373390077966) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674276) (lf 13422477384) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610181) (lf 1130534359360454692) (lf 64327403610181) (lf 64327403610181)) (node (lf 1080995317913796782) (lf 891795194289324054) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 1080958479508570156) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 8855355984270085161004) (lf 134702859493557) (lf 134702859493557)) (node (lf 778315) (lf 1130538759688732742) (lf 778315) (lf 778315)) (node (lf 7986913385) (lf 13288128544) (lf 7986913385) (lf 7986913385))) (node (node (lf 31338296188949) (lf 810727102998806544) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564843) (lf 1008918473160179788) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 108856349032456) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 140750776483888) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 12282290311) (lf 112160789856286) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906183) (lf 85222083526676) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 118756785979406) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046280383705464964) (lf 83568655622168) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328842871013425166) (lf 123159530176596) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134704738771093) (lf 138001057775664) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363561) (lf 1153030366324899862) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136283283) (lf 13086933070) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258023) (lf 9297969756748374245422) (lf 65424633258023) (lf 65424633258023)) (node (lf 1663131) (lf 2097307) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 1099005860212703264) (lf 2056435) (lf 2056435))) (node (node (lf 118757524684948) (lf 95667712540696) (lf 118757524684948) (lf 118757524684948)) (node (lf 8389107757) (lf 85221680726024) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 972878680487821320) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 118759604551736) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 131952938975276) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 891797948437413910) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 9002686729286012026900) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87420906365067) (lf 13691543628) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 8264952079822667284510) (lf 3288719377) (lf 3288719377)) (node (lf 103367511432038389123694614) (lf 1130531062167699512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 1062939679260966944) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 9297843639466133225488) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 7379517383576880857140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338135) (lf 1130538762373087342) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 107763145932836) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 105014031999119) (lf 7822131139562495524888) (lf 105014031999119) (lf 105014031999119)) (node (lf 581699) (lf 134150821412872) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 2097160) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 130855037943876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (node (lf 26941055082509) (lf 116560312827956) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 130852286480416) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007367613317292) (lf 7969822183543728963604) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 26939175854093) (lf 16107462768) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282388627) (lf 783720898934194220) (lf 12282388627) (lf 12282388627)) (node (lf 6510288921) (lf 1130534361507938372) (lf 6510288921) (lf 6510288921)) (node (lf 1103514964915290292) (lf 135247849455648) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 819742003801809042) (lf 7379409277394614468624) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 466969) (lf 1008905279020646452) (lf 466969) (lf 466969)) (node (lf 1585320401457348640) (lf 972858889278226440) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3219847) (lf 8781541983078813581350) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 9297942723055982067736) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 10403020812) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 6789140486433576091660) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 1153051260267364422) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 17181868148) (lf 1597573)) (node (lf 99517413499013) (lf 1134990677303214104) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 1130511268139532302) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175145161) (lf 78068547059726) (lf 16175145161) (lf 16175145161))) (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 13690847308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 91269867372582) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407344877742) (lf 1107967979624333334) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 900827139535339566) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1080958476085739564) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 14496784472) (lf 1827037) (lf 1827037)) (node (lf 7986815033) (lf 1107994367903711264) (lf 7986815033) (lf 7986815033))) (node (node (lf 48932092846101) (lf 8264961079325340647440) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466523) (lf 1135023662652096590) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 129749620097032) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 15972810800) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 123155906297886) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325892) (lf 1130511268542185492) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129722712141) (lf 135249460641806) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 16107044950) (lf 131404458746023) (lf 131404458746023)) (node (lf 9003002018649834406036) (lf 2056240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753663541480) (lf 130851950936086) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 117110136283269) (lf 138551552344150) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512781245968597014) (lf 900815588220796974) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6510321741) (lf 1130538760896692312) (lf 6510321741) (lf 6510321741)) (node (lf 1711436585662906428) (lf 140753863868448) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1269787) (lf 112160387203096) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 90170355646472) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 972885277557686280) (lf 7315693637) (lf 7315693637)) (node (lf 3244321) (lf 135252279214136) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 3154468875) (lf 109962840309806) (lf 3154468875) (lf 3154468875)) (node (lf 12249124504285601103884) (lf 1130537656955863062) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104396091597) (lf 828743699054985236) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96217938927759) (lf 1335374) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703085) (lf 9297978755151535980574) (lf 7583703085) (lf 7583703085)) (node (lf 5973401685) (lf 1107986673805738040) (lf 5973401685) (lf 5973401685)) (node (lf 7852564565) (lf 91262686642208) (lf 7852564565) (lf 7852564565))) (node (node (lf 47832447049751) (lf 98965710602256) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 8264961099116549947444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054863) (lf 140754334679156) (lf 6376054863) (lf 6376054863)) (node (lf 25636487262) (lf 127554355527716) (lf 25636487262) (lf 25636487262))) (node (node (lf 999903581552459918) (lf 6420241640352802766872) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630403) (lf 698136016963354636) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1071986461069115400) (lf 7449944167) (lf 7449944167)) (node (lf 3457325) (lf 8560262135479863541828) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90671650296583557193433100) (lf 138550545711156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920488879339946054) (lf 17181925408) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584210991) (lf 108861583835156) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143082815497) (lf 16912449603) (lf 18143082815497) (lf 18143082815497)) (node (lf 64324987412517) (lf 810742496698466348) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307448473) (lf 1130538759554515012) (lf 119311307448473) (lf 119311307448473)) (node (lf 974935) (lf 972878680487821344) (lf 974935) (lf 974935))) (node (node (lf 1253401) (lf 9297870661063897497616) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 7822320307239519846454) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474265) (lf 747680004065902600) (lf 141302345474265) (lf 141302345474265)) (node (lf 3449251) (lf 130853024677926) (lf 3449251) (lf 3449251))) (node (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 1062934733606715404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 828739301008605196) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 129756868477016) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 129757942218856) (lf 90117)) (node (lf 29140078338053) (lf 819738700300075032) (lf 29140078338053) (lf 29140078338053)) (node (lf 47834058006599) (lf 1107970729880502284) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161895) (lf 8707691942095406694412) (lf 7584161895) (lf 7584161895))) (node (node (lf 9740205143287027277828) (lf 3375485) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130303739125925) (lf 12214517814) (lf 130303739125925) (lf 130303739125925)) (node (lf 7718232147) (lf 1130512369127571492) (lf 7718232147) (lf 7718232147)) (node (lf 7449927759) (lf 17181081620) (lf 7449927759) (lf 7449927759))) (node (node (lf 10035244966473436872712) (lf 107212987613214) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 93091568025198314593337364) (lf 8264961094718503436332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159866572952) (lf 972886381565771846) (lf 123159866572952) (lf 123159866572952)) (node (lf 7986667575) (lf 891820483057057824) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768329) (lf 8855211853688846254096) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414163271698956314) (lf 1008906378532208694) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 140752589652184) (lf 972859988789870600) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211529) (lf 1062950674377408560) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3490125) (lf 1153052362060709992) (lf 1204363)) (node (lf 10846928735012479320070) (lf 1080947480969527320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 1044920335231418382) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 91268994875406) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835723) (lf 13087408144) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060967) (lf 138552156323916) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771155) (lf 16845684774) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695729) (lf 1062931982679670806) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 954870335466537012) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 8855446056262632734764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 16846258284) (lf 1827027) (lf 1827027)) (node (lf 7047159865) (lf 15972810784) (lf 7047159865) (lf 7047159865))) (node (node (lf 84628054252200188107210772) (lf 1008885487811280912) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150015983770) (lf 1135030259721961550) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 891803990382395400) (lf 1925315) (lf 1925315)) (node (lf 3162391) (lf 1108016358136594480) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 15637880997) (lf 100067101294636) (lf 15637880997) (lf 15637880997)) (node (lf 5302231115) (lf 1130538756333289492) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 1153056754067488782) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750411) (lf 12080930868) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071952929991475342) (lf 7822194193255813709854) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 47834326425623) (lf 882806692436803640) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896691) (lf 9076843001849941131286) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 6641512492847125954576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 1008901980485697582) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 1108013062084804712) (lf 15101305045) (lf 15101305045)) (node (lf 141304224653533) (lf 1098968476816900132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269907) (lf 131951596797976) (lf 1269907) (lf 1269907)) (node (lf 3825606689) (lf 107762541953032) (lf 3825606689) (lf 3825606689)) (node (lf 15906709733) (lf 1044943972181000200) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 1153056756886061112) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 4764917767) (lf 4764917767)) (node (lf 15772016811) (lf 123156980039726) (lf 15772016811) (lf 15772016811)) (node (lf 121509793800333) (lf 101165472088096) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307497500845) (lf 140747420729364) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783705509597364358) (lf 14228676692) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3557187603) (lf 954849988193189918) (lf 3557187603) (lf 3557187603)) (node (lf 5973401625) (lf 1130512371275055172) (lf 5973401625) (lf 5973401625)) (node (lf 134706483601589) (lf 140748628738080) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 87421443301511) (lf 116557896908816) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825655861) (lf 8855337974269622157364) (lf 3825655861) (lf 3825655861)) (node (lf 778271) (lf 675621309442588680) (lf 778271) (lf 778271)) (node (lf 17249042656) (lf 17181212708) (lf 17249042656) (lf 17249042656))) (node (node (lf 53328528793617) (lf 9297933715856727310360) (lf 53328528793617) (lf 53328528793617)) (node (lf 46734143692805) (lf 747682759690207244) (lf 46734143692805) (lf 46734143692805)) (node (lf 7449927751) (lf 639588115048153100) (lf 7449927751) (lf 7449927751)) (node (lf 3211569) (lf 129755660517446) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 17181769832) (lf 155655)) (node (lf 10773348927598900822020) (lf 918817892102406168) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 698140415144149006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 129751768203276) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 112163608428616) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 1044925283906158628) (lf 16309182611) (lf 16309182611)) (node (lf 132507192090799) (lf 1153056754470141972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731948684) (lf 810742495423397932) (lf 9731948684) (lf 9731948684)) (node (lf 134702322573477) (lf 8855337969871575646252) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 1098987171132375110) (lf 761931) (lf 761931)) (node (lf 135805928259766) (lf 1098986069003108384) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48929945346057) (lf 8264925050528321617936) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548443) (lf 1080973869248528456) (lf 1548443) (lf 1548443)) (node (lf 843843) (lf 3221487624) (lf 843843) (lf 843843)) (node (lf 3391755) (lf 13153894448) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 98966650126366) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745161) (lf 140747891392526) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 140747018207246) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 10939990040) (lf 112711552835717) (lf 112711552835717)) (node (lf 11142049619144025096206) (lf 16107044942) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 121510599237781) (lf 1130538757541249062) (lf 121510599237781) (lf 121510599237781)) (node (lf 1657386792662138928) (lf 9076626829067826954262) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10182981059645083369476) (lf 107214598225974) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772698647) (lf 810743596210094126) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 16846323828) (lf 1728715) (lf 1728715)) (node (lf 1693418338057388088) (lf 1044953867785797664) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 119309428007063) (lf 9298239956233342550032) (lf 119309428007063) (lf 119309428007063)) (node (lf 1024061) (lf 1080987063388209238) (lf 1024061) (lf 1024061)) (node (lf 8929278100447367282850) (lf 129749620228104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490073) (lf 107764488110136) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 127555698213028) (lf 116559775957036) (lf 127555698213028) (lf 127555698213028)) (node (lf 15772262603) (lf 747682760361295894) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 82473304375316) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863667727) (lf 13423108168) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719405) (lf 783713201815928862) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215151126) (lf 12349300792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 90163174998048) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238247673875) (lf 684626313432203280) (lf 30238247673875) (lf 30238247673875)) (node (lf 135801968418983) (lf 1135002771931185198) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353237) (lf 1099009161364930670) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131196) (lf 8707691955289546227748) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10551960966121102983190) (lf 7379409281792660979736) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 175925887369248) (lf 2056200) (lf 175925887369248) (lf 175925887369248)) (node (lf 16443613413) (lf 15972810760) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 118760409858116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (node (lf 26941055131661) (lf 109963242962996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 2056224) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855504637150434525356) (lf 9932505108) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 6641611587432091074604) (lf 12282405043) (lf 12282405043)) (node (lf 5973385241) (lf 1044942876092203076) (lf 5973385241) (lf 5973385241)) (node (lf 1135041812513980628) (lf 129749620228128) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488007) (lf 138548129792016) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639449) (lf 1080962874132250676) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800609) (lf 828743699054886920) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162371) (lf 140748628820006) (lf 3162371) (lf 3162371))) (node (node (lf 6509830169) (lf 783709903281045528) (lf 6509830169) (lf 6509830169)) (node (lf 97926681115943859833552900) (lf 882790748511567884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 828739301008474124) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 17181491270) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 17181802604) (lf 1138821)) (node (lf 15369347237) (lf 9298077831044803428376) (lf 15369347237) (lf 15369347237)) (node (lf 1035937878814244998) (lf 828747553117241358) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388489) (lf 82472901722126) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 123158724870216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1107975678689460260) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 10066591766) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 819750800632234030) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 9298077842039919706156) (lf 101716973625493) (lf 101716973625493)) (node (lf 778267) (lf 140750776483867) (lf 778267) (lf 778267)) (node (lf 7986913369) (lf 972886377069330464) (lf 7986913369) (lf 7986913369))) (node (node (lf 48930482233365) (lf 7822230214356251344912) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564827) (lf 8855446073854818779212) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 262152) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 14496235568) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 10603839518) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906181) (lf 738675560972320788) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 127552879132686) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891648401546) (lf 107212584960024) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 96218744414351) (lf 131955623329876) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 138001863180336) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 118757322850326) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516071190661) (lf 131952334995534) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 819750795464851502) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 2097403) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 1071986461069115424) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667668) (lf 98966247473176) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058221) (lf 85222083428360) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 1062950674377408520) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 127555697705016) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 138550008840236) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 10403102742) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 738671705165398036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96216999387275) (lf 13690830915) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583703087) (lf 7822239229252087496734) (lf 7583703087) (lf 7583703087)) (node (lf 1777753) (lf 1071957876786708536) (lf 1777753) (lf 1777753)) (node (lf 7852679253) (lf 1098968476816801824) (lf 7852679253) (lf 7852679253))) (node (node (lf 30238650327059) (lf 86871082516496) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 819754093462863924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338127) (lf 140753461534830) (lf 6510338127) (lf 6510338127)) (node (lf 210014640652382) (lf 108862657576996) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 855771350710796430) (lf 711652309779857432) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 614467) (lf 138005084798984) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1044953867785797640) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 134153572876356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 891803995751956615) (lf 3252619) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59926672416805) (lf 12080300084) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197556295) (lf 134150821412896) (lf 61028197556295) (lf 61028197556295)) (node (lf 1957999) (lf 8707691946493453205524) (lf 1957999) (lf 1957999))) (node (node (lf 18143082831881) (lf 16107044931) (lf 18143082831881) (lf 18143082831881)) (node (lf 16308953267) (lf 8855220876281263800364) (lf 16308953267) (lf 16308953267)) (node (lf 5973286937) (lf 1098986071620747332) (lf 5973286937) (lf 5973286937)) (node (lf 1135041811574325428) (lf 17180262432) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 819738705199775878) (lf 7526983229984559317008) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 1080962874132316212) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457315872) (lf 1062930883167813640) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227907) (lf 1153030367398641702) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 6715425574329711493144) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 16845471756) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 7305649320498383061004) (lf 15638257831) (lf 15638257831)) (node (lf 3506487) (lf 9076870049835984470086) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 17181884534) (lf 1138823)) (node (lf 125906229502117) (lf 954846689658306584) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 891797947900542990) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 9529720846) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217674757) (lf 3506559) (lf 42334217674757) (lf 42334217674757)) (node (lf 1433647) (lf 116561923440716) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1130504672680280102) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 90170020102166) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 95668451000366) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 8265096202707324796972) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 16846094424) (lf 1810643) (lf 1810643)) (node (lf 7986683961) (lf 140750776483872) (lf 7986683961) (lf 7986683961))) (node (node (lf 31338296188937) (lf 900799095546380304) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056371) (lf 123151745466446) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 135247849324552) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 16375513136) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 131951999451166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296258756) (lf 891797948303196180) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722712109) (lf 17181032462) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 17043571204107) (lf 11544059948) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403384938639) (lf 16912449622) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 127553751547952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753663525096) (lf 134150485868566) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 810731505810817156) (lf 83572547584016) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957927) (lf 7822320302841473335342) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 140751985139800) (lf 8389402717) (lf 8389402717)) (node (lf 1711436585126035516) (lf 91270471270436) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 253979) (lf 10201186328) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 137999715434504) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 1044942872669356040) (lf 7315693605) (lf 7315693605)) (node (lf 3293473) (lf 17181376568) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 90170355646496) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 9932374036) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911371) (lf 639043) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703057) (lf 918821191174160414) (lf 7583703057) (lf 7583703057)) (node (lf 48934106603545) (lf 1130538758749208632) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852433461) (lf 828753594659684384) (lf 7852433461) (lf 7852433461))) (node (node (lf 84022336846697872777953286) (lf 100065222246416) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 8855256909476329340980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 140753998405750) (lf 778327) (lf 778327)) (node (lf 210014640652382) (lf 129753378816036) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 8191210140077751713934) (lf 7527046284777389129752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 698139315498287116) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 140753326931976) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 9076770969544670511172) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651620) (lf 109963377180726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322848423038629232654) (lf 747687708499165220) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856700463) (lf 127553281785876) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175837705) (lf 16913031292) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622395033) (lf 140750642962500) (lf 123709622395033) (lf 123709622395033)) (node (lf 974903) (lf 1044936275599491104) (lf 974903) (lf 974903))) (node (node (lf 18143619768341) (lf 6420241635954756255760) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717040857240) (lf 900819986804178998) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709958095064) (lf 82466593488904) (lf 123709958095064) (lf 123709958095064)) (node (lf 3482023) (lf 135251071254566) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 810731501582188568) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1071941932861472780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 891789696731316236) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 130856380121176) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 130857453863016) (lf 286725)) (node (lf 55528894341157) (lf 8264961083723387158552) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 1130538755796418572) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161893) (lf 9076626823570268815372) (lf 7584161893) (lf 7584161893))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 123157516910646) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151123) (lf 11006148635) (lf 5839151123) (lf 5839151123)) (node (lf 7449927727) (lf 9076843000750429503508) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731948684) (lf 1080953531370700830) (lf 9731948684) (lf 9731948684)) (node (lf 101716973740197) (lf 8855256905078282829868) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627771322520) (lf 1044943975603830854) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 16577872102) (lf 13153894432) (lf 16577872102) (lf 16577872102))) (node (node (lf 31338296188951) (lf 9297933711458680799248) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564861) (lf 1008906378532274230) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 1062931982679457800) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 1098979471933243440) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3408207) (lf 9076897090125446414440) (lf 1335435)) (node (lf 10847144912193109418018) (lf 1134990677303279640) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745221) (lf 1071941932995690510) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960523) (lf 1153012773601722382) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743109) (lf 774708755769425936) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060943) (lf 14227767374) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307530389) (lf 1044926383417786406) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792662171752) (lf 140747555078166) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46732801155093) (lf 98966985949236) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 9298167914032467279916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827019) (lf 15973179502) (lf 1827019) (lf 1827019)) (node (lf 1693418338862825560) (lf 16375513120) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 84628054252200188107210760) (lf 1080943082922950672) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 1008922871206690900) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 11140382728) (lf 1925283) (lf 1925283)) (node (lf 3211543) (lf 140753461166128) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 12349391012) (lf 109962706092076) (lf 12349391012) (lf 12349391012)) (node (lf 7181279307) (lf 140754333892628) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 675621310113693716) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43432789794827) (lf 12215148598) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071961176664260750) (lf 774706003098042398) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 1130511270958104632) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 8781713111068560949270) (lf 16443662547) (lf 16443662547))) (node (node (lf 954862087250813060) (lf 6715299469142098378768) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802102669479) (lf 1080959575597367342) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 140754334580840) (lf 15101305037) (lf 15101305037)) (node (lf 141304224653501) (lf 140748494602276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269899) (lf 138548666662936) (lf 1269899) (lf 1269899)) (node (lf 1441184869865881632) (lf 108862053597192) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16443580645) (lf 14496235528) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 108864805060676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 131953073193006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 107762541953056) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 90169885884436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206245908618) (lf 1335382) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7717953587) (lf 1134993975838162974) (lf 7717953587) (lf 7717953587)) (node (lf 6510288981) (lf 13154607172) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 101158828245024) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615985504407) (lf 9664380944) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 9298059832039456702516) (lf 3825655833) (lf 3825655833)) (node (lf 15101321375) (lf 81366008102920) (lf 15101321375) (lf 15101321375)) (node (lf 141304157569248) (lf 9076843009546522525732) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 6509830175) (lf 6715398552731947221016) (lf 6509830175) (lf 6509830175)) (node (lf 97926090784102505085681668) (lf 85221546786828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927719) (lf 78074720927756) (lf 7449927719) (lf 7449927719)) (node (lf 3244337) (lf 130855172161606) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 130857722298476) (lf 548871)) (node (lf 88255274414894044026257412) (lf 918817892639277080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 126457260597442) (lf 738675560569667598) (lf 126457260597442) (lf 126457260597442)) (node (lf 132506789404873) (lf 135249326424076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 13422411848) (lf 130304812884109) (lf 130304812884109)) (node (lf 1089987672217763986) (lf 1062939682415673380) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 132507192058031) (lf 82466593570838) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187982) (lf 900814494413422636) (lf 1187982) (lf 1187982)) (node (lf 103916265447589) (lf 918828887755554860) (lf 103916265447589) (lf 103916265447589)) (node (lf 761883) (lf 1130537660177088582) (lf 761883) (lf 761883)) (node (lf 16577773750) (lf 1107993268392067104) (lf 16577773750) (lf 16577773750))) (node (node (lf 48932092846103) (lf 8855220860888101011472) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056381) (lf 9298113886230101524552) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 101158828113928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490059) (lf 13288128560) (lf 3490059) (lf 3490059)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 100066161770526) (lf 11745419399) (lf 11745419399)) (node (lf 119310502125765) (lf 698140415546802196) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 107761669537806) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 13087473688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11142328842871013457958) (lf 16912449614) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 134704738771141) (lf 140748629696550) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 107762206408726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190675) (lf 109962102161480) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 8264952088618760306734) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 16510050422) (lf 1728667) (lf 1728667)) (node (lf 1693417238545760312) (lf 1098997064119549984) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 119309428007061) (lf 86871619387416) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 9298240000213807661152) (lf 4094074925) (lf 4094074925)) (node (lf 1876069) (lf 17180262408) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 108863999754296) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 15570763942) (lf 11543429164) (lf 15570763942) (lf 15570763942)) (node (lf 13758980235) (lf 882790749182656534) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 7969669061156398088212) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81604190059559036492267526) (lf 13422362691) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189365777) (lf 8264925058224903012382) (lf 26941189365777) (lf 26941189365777)) (node (lf 103367511405016791359471638) (lf 16845832248) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16309182643) (lf 882795691481792544) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650343447) (lf 8264825971336519286800) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 8855446057362144362542) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353229) (lf 1130537662861443182) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 9002839860469435924516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10551960966121102983182) (lf 7526983234382605828120) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 175925618933792) (lf 118757658394632) (lf 175925618933792) (lf 175925618933792)) (node (lf 15906676933) (lf 16375513096) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 127556503011396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416811) (lf 112162266251316) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097464460) (lf 118757658394656) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368015970476) (lf 1062930883168043028) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9346855575561) (lf 15033172035) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 7379481350381815316524) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 1130533261996294212) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513980596) (lf 130849266073632) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6715326495144419672198) (lf 6420178585559972954128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 466997) (lf 8265096207105371308084) (lf 466997) (lf 466997)) (node (lf 1585320401457348696) (lf 891794094777597960) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 783709903817916440) (lf 6509830161) (lf 6509830161)) (node (lf 117111747322053) (lf 1130511268005314572) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 9395503116) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 8560262136579375169606) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 135255903092846) (lf 1204357)) (node (lf 12148056197) (lf 83568655712280) (lf 12148056197) (lf 12148056197)) (node (lf 126457193447558) (lf 1130504671069667342) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175145189) (lf 738668406630514702) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674252) (lf 131954818023496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610133) (lf 140748495478820) (lf 64327403610133) (lf 64327403610133)) (node (lf 131957436268718) (lf 972859988789952534) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 3422740499) (lf 819750794189783086) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 94563771990060) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 140750777180230) (lf 680011) (lf 680011)) (node (lf 7986913337) (lf 1044943972181000224) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759285257) (lf 9297969740255699828752) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 9298167931624653324364) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 118753161641992) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 15570108464) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 15503515783) (lf 116558836432926) (lf 15503515783) (lf 15503515783)) (node (lf 1044953874296258756) (lf 85222083657748) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224444023324234301610) (lf 130851414065166) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 10940039198) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384971407) (lf 138552693194836) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406084) (lf 108862053597232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990184) (lf 127553416003606) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117108257235077) (lf 116554004594755) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512781245968695334) (lf 8264961095818015064110) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1810525) (lf 1130534362850115672) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 140753326932000) (lf 2072701) (lf 2072701))) (node (node (lf 118759605084310) (lf 100065759117336) (lf 118759605084310) (lf 118759605084310)) (node (lf 16980091061) (lf 85222217662472) (lf 16980091061) (lf 16980091061)) (node (lf 7047258149) (lf 891820483057057800) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 130854232637496) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 1543577607) (lf 1543577607)) (node (lf 3020251147) (lf 98967723868206) (lf 3020251147) (lf 3020251147)) (node (lf 12249124496039062568972) (lf 16845553686) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057823949) (lf 747678904554356756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 87420906365063) (lf 13691805772) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695688721) (lf 819741999371829278) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332287348821) (lf 1130534360702631992) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566549) (lf 1107975676205760544) (lf 8389566549) (lf 8389566549))) (node (node (lf 47830836371475) (lf 94567664025616) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 7822239241346715402292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 1108019659154571380) (lf 794719) (lf 794719)) (node (lf 25636552814) (lf 8707755005684329529380) (lf 25636552814) (lf 25636552814))) (node (node (lf 999886538786652302) (lf 8264852997332330070040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 680003) (lf 17181138952) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1108004263508508680) (lf 15369543845) (lf 15369543845)) (node (lf 3375405) (lf 135253084520516) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852209159) (lf 3375481) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926672416781) (lf 123157382692916) (lf 59926672416781) (lf 59926672416781)) (node (lf 61029271330887) (lf 138005084799008) (lf 61029271330887) (lf 61029271330887)) (node (lf 7584211051) (lf 9076626827968315326484) (lf 7584211051) (lf 7584211051))) (node (node (lf 26939175854089) (lf 16107724912) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308920467) (lf 7527082324569524437036) (lf 16308920467) (lf 16308920467)) (node (lf 123709622493385) (lf 1130537660042870852) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023543) (lf 891813885987192864) (lf 2023543) (lf 2023543))) (node (node (lf 819742003801809030) (lf 7822131135164449013776) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 101717107974297) (lf 1135006070466068532) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401323098144) (lf 1107966880112607240) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293443) (lf 118758396592166) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 7379508360984463310872) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 972862741059141644) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 90169349013516) (lf 16577847527) (lf 16577847527)) (node (lf 3359035) (lf 1153056757825585222) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1153052360986968152) (lf 1204359)) (node (lf 125905692565637) (lf 8265096191712208519192) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 10403037198) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1062927584633028622) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 13690912844) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632852) (lf 882796796832153638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 7305658333195195957270) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 8855392013067104190508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 15570526312) (lf 1810635) (lf 1810635)) (node (lf 7852597337) (lf 14496235552) (lf 7852597337) (lf 7852597337))) (node (node (lf 48930482233353) (lf 8855355968876922372112) (lf 48930482233353) (lf 48930482233353)) (node (lf 1400987) (lf 131948912230478) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 17180131336) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 16509747248) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 12416508069) (lf 138549069316126) (lf 12416508069) (lf 12416508069)) (node (lf 127557845983430) (lf 10403086356) (lf 127557845983430) (lf 127557845983430)) (node (lf 68727060930637) (lf 8781623034677966864398) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603766799) (lf 13087637548) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458745999) (lf 131956428636256) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426915254343) (lf 130852286480432) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 135249997512726) (lf 1990771) (lf 1990771))) (node (node (lf 954846693886673028) (lf 5829855753602429288464) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 900815588757667886) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 140754334449752) (lf 6241820749) (lf 6241820749)) (node (lf 14020088509751603462204) (lf 828752495148138532) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 221203) (lf 116558433779736) (lf 221203) (lf 221203)) (node (lf 12819226783) (lf 10402267144) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 140750642249736) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 9076770962947600744504) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3391851) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 11677581358) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 91269867290656) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 972858889278324756) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911367) (lf 1597518) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124826914795126800) (lf 86867190595614) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510288983) (lf 140749837656120) (lf 6510288983) (lf 6510288983)) (node (lf 68727329169461) (lf 891803990382395424) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84023517546404981246148614) (lf 109960827043856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 9297978767246163886132) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 140754334695542) (lf 6376054815) (lf 6376054815)) (node (lf 141304224686305) (lf 130852890460196) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 2214846489) (lf 774702704563159064) (lf 2214846489) (lf 2214846489)) (node (lf 1728707) (lf 698140415009931276) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 140753461166088) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 1153051260133146692) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238059478307651596) (lf 112162400469046) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920488879339945998) (lf 828752501791981604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960527) (lf 129752305074196) (lf 7449960527) (lf 7449960527))) (node (node (lf 26940249612301) (lf 819744752982736926) (lf 26940249612301) (lf 26940249612301)) (node (lf 64325255864357) (lf 9297969755648862617644) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159866671304) (lf 140754334285892) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986667575) (lf 1062950674377408544) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 6641602564839673528336) (lf 13745439023113) (lf 13745439023113)) (node (lf 499763) (lf 8265042165009354391606) (lf 499763) (lf 499763)) (node (lf 1153045214564942040) (lf 828744798566531080) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3514795) (lf 17181229094) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 8264952076524132401176) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 1130534357749841932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 9395634188) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 134154915053656) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 134155988795496) (lf 548869)) (node (lf 10773132750418740527108) (lf 900803494129762328) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 140747891376140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258185) (lf 108861046964236) (lf 7047258185) (lf 7047258185))) (node (node (lf 1006739467) (lf 3416479) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 131953610063926) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309199059) (lf 11007123492) (lf 16309199059) (lf 16309199059)) (node (lf 7449731119) (lf 8781713109969049321492) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731948684) (lf 1080950779504255006) (lf 9731948684) (lf 9731948684)) (node (lf 101716973740181) (lf 9297978762848117375020) (lf 101716973740181) (lf 101716973740181)) (node (lf 778333) (lf 1071965573368102982) (lf 778333) (lf 778333)) (node (lf 135805928259766) (lf 972885277557686304) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48930482233367) (lf 6715398548333900709904) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548467) (lf 1080963973643943990) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 1098960780235292680) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 1107986671322202160) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3457359) (lf 1153056760509939822) (lf 1597579)) (node (lf 10847144907794593103878) (lf 94568603549726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 1130534357884059662) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164705535279146) (lf 9529851918) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 112709673787525) (lf 1080953530431176720) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049810471) (lf 704590) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470319301) (lf 1071947981182058534) (lf 134704470319301) (lf 134704470319301)) (node (lf 13577312605488510992432) (lf 101165136543766) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981044251920580612) (lf 107214464008244) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 7379508373079091216430) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 16846274670) (lf 2056415) (lf 2056415)) (node (lf 1693418338862825528) (lf 16509747232) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 101715094462613) (lf 1134986279256702992) (lf 101715094462613) (lf 101715094462613)) (node (lf 499765) (lf 8855446078252865290324) (lf 499765) (lf 499765)) (node (lf 1990851) (lf 1071947978161569800) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 140753863868464) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 127555698213028) (lf 112161729380396) (lf 127555698213028) (lf 127555698213028)) (node (lf 5302214667) (lf 85222217744406) (lf 5302214667) (lf 5302214667)) (node (lf 139104396091627) (lf 675621311187435540) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 25840603750407) (lf 13087719478) (lf 25840603750407) (lf 25840603750407)) (node (lf 1071961176664227982) (lf 8264916051025648255006) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151174) (lf 891813891691561016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 1153052356557783062) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 7379382255796850196496) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 1008901980485763118) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980386013) (lf 1130534364192292972) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527037) (lf 101166076067876) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302559) (lf 6346391613663047041048) (lf 1302559) (lf 1302559)) (node (lf 175925887434800) (lf 221192) (lf 175925887434800) (lf 175925887434800)) (node (lf 15638241477) (lf 15570108424) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 7969885260326791331908) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 138550143057966) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 108862053597216) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368016167116) (lf 91269397528596) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 783713206245908614) (lf 704579) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7717969971) (lf 8855446048566051340318) (lf 7717969971) (lf 7717969971)) (node (lf 5973385289) (lf 16845930564) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461493) (lf 108856349163552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615582834823) (lf 123154966773776) (lf 100615582834823) (lf 100615582834823)) (node (lf 466999) (lf 7822338320538517733428) (lf 466999) (lf 466999)) (node (lf 15034212510) (lf 747678904554258440) (lf 15034212510) (lf 15034212510)) (node (lf 17248944352) (lf 1153052357497307172) (lf 17248944352) (lf 17248944352))) (node (node (lf 2214797329) (lf 7379481339386699038744) (lf 2214797329) (lf 2214797329)) (node (lf 97926681079912863791333380) (lf 828747552983023628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 666609712812425228) (lf 7986798663) (lf 7986798663)) (node (lf 3309873) (lf 134153707094086) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 134156257230956) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 8265060162915189489688) (lf 12148121765) (lf 12148121765)) (node (lf 109964519030918) (lf 747682759824424974) (lf 109964519030918) (lf 109964519030918)) (node (lf 16175145191) (lf 17181016076) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 846771849111306380) (lf 116561655005256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 1071946881670430756) (lf 1744981) (lf 1744981)) (node (lf 131957436268774) (lf 828744798566613014) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1187980) (lf 94568939372588) (lf 1187980) (lf 1187980)) (node (lf 103916265447573) (lf 8265060173910305767468) (lf 103916265447573) (lf 103916265447573)) (node (lf 778323) (lf 1107994370387132486) (lf 778323) (lf 778323)) (node (lf 135805928259766) (lf 140750642249760) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619751945) (lf 9297942718657935556624) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564851) (lf 1008916274136924232) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 107756703186952) (lf 1892581) (lf 1892581)) (node (lf 3522827) (lf 1062958370958917680) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 109961766567966) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147973) (lf 1130485979774369812) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 108861181181966) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 810737553325326360) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11142328842871013457934) (lf 14227783764) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 119311307415701) (lf 140754334040102) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363565) (lf 108861718052886) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108257235091) (lf 109962102227016) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 8855247898978539700270) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 16846340214) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 140751984590880) (lf 2072827) (lf 2072827))) (node (node (lf 101165338640532) (lf 94568200896536) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107765) (lf 85221546491912) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 12348489736) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 1153030368606601272) (lf 3440927) (lf 3440927)))) (node (node (node (lf 882795696851353733) (lf 3228003) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 15570763940) (lf 123156845821996) (lf 15570763940) (lf 15570763940)) (node (lf 1053954476615417994) (lf 1130511268676403222) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 8707538824106122330132) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81605370723237347941498886) (lf 13423370312) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 8855220868584682405918) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215052822) (lf 1130522266074546232) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 11006148640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836387863) (lf 8855121781696298680336) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 9298167915131978907694) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 1108016360619688046) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 9076626836764408348708) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10551960965571011592206) (lf 711652309242986520) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 130852286480392) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 16509747208) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 129755526299716) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 12080234548) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 127553751547936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 101165002326036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18143082831885) (lf 15033983072) (lf 18143082831885) (lf 18143082831885)) (node (lf 16308936883) (lf 7822203208151649861676) (lf 16308936883) (lf 16308936883)) (node (lf 53332287234073) (lf 1071964473856475204) (lf 53332287234073) (lf 53332287234073)) (node (lf 1135041812513849524) (lf 134148203610144) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 711652314142883974) (lf 6641539514444890226704) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825639449) (lf 8855392017465150701620) (lf 3825639449) (lf 3825639449)) (node (lf 12986944728738600517664) (lf 9932275720) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195139) (lf 108862791794726) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164884619280) (lf 8855220865286147522584) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 112713432342661) (lf 891797947766325260) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 140746883858444) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 9076770970644182138950) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 17181818990) (lf 1335429)) (node (lf 15369412773) (lf 1008889885857792024) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 882790748645785614) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 747675606019473422) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 138551887888456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132995510293) (lf 140754334023716) (lf 51132995510293) (lf 51132995510293)) (node (lf 131957436235950) (lf 1062931982679539734) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10134659219) (lf 900815593925050414) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 1008900880974069804) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765570287955020955674) (lf 140754334302278) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 7986815065) (lf 1071965570347876384) (lf 7986815065) (lf 7986815065))) (node (node (lf 48929945329673) (lf 7379517363785671557136) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466539) (lf 116554004594766) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 127550328406024) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 15838576688) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 10603905054) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760746303684) (lf 882790749048438804) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941613) (lf 134149948997646) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401540) (lf 10603749406) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 15033172054) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117540287063797563540) (lf 1269808) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663541484) (lf 129752439291926) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 117110136316053) (lf 131954482479190) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512781245968695318) (lf 8855256906177794457646) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6510321749) (lf 1108004265991782488) (lf 6510321749) (lf 6510321749)) (node (lf 1711436585663037500) (lf 140753461166112) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118759605084308) (lf 109961363914776) (lf 118759605084308) (lf 118759605084308)) (node (lf 16980091053) (lf 10402136072) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 13153894408) (lf 7852630117) (lf 7852630117)) (node (lf 3178785) (lf 134152767569976) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 2617319431) (lf 2617319431)) (node (lf 7181017131) (lf 100067235512366) (lf 7181017131) (lf 7181017131)) (node (lf 12249124504285601153036) (lf 1044920335768289302) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132507057823917) (lf 81367081943060) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387271) (lf 639011) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288702993) (lf 8264961087021922041886) (lf 3288702993) (lf 3288702993)) (node (lf 48934106603593) (lf 1130537659237564472) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566517) (lf 140748494503968) (lf 8389566517) (lf 8389566517))) (node (node (lf 47830836371463) (lf 95667175669776) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 819754093999734836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 1130538762775740532) (lf 6510338079) (lf 6510338079)) (node (lf 25636552798) (lf 118758262374436) (lf 25636552798) (lf 25636552798))) (node (node (lf 999903581552459926) (lf 9297870665461944008728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1614019) (lf 17181925384) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1108013059601661960) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 17181474884) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 131953475846196) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 17181138976) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211023) (lf 107762072190996) (lf 7584211023) (lf 7584211023))) (node (node (lf 26940249612303) (lf 16912769148) (lf 26940249612303) (lf 26940249612303)) (node (lf 1482805) (lf 7822230229749414133804) (lf 1482805) (lf 1482805)) (node (lf 123709622493337) (lf 1107993270875504708) (lf 123709622493337) (lf 123709622493337)) (node (lf 974963) (lf 12348489760) (lf 974963) (lf 974963))) (node (node (lf 819742003734659206) (lf 8264852992934283558928) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639129) (lf 9298167918430513791028) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490649) (lf 82465519747080) (lf 141302345490649) (lf 141302345490649)) (node (lf 3350935) (lf 127554489745446) (lf 3350935) (lf 3350935))) (node (node (lf 417827) (lf 810731501045317656) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 1044920335097200652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 9002749775282748817420) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 127557845188696) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 9076897081329353392216) (lf 1335431)) (node (lf 8412526040113556504708) (lf 9298113859841822457880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745223) (lf 16845488142) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 1071934784021987342) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 9663963152) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349391) (lf 123158993305676) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974708232082422267924) (lf 891803996086911014) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856946225) (lf 91269531746326) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1080958476085805100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056413) (lf 16846225512) (lf 2056413) (lf 2056413)) (node (lf 7852597305) (lf 15570108448) (lf 7852597305) (lf 7852597305))) (node (node (lf 48932092911641) (lf 9298077826646756917264) (lf 48932092911641) (lf 48932092911641)) (node (lf 2056363) (lf 138546787303502) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 11006148616) (lf 1892515) (lf 1892515)) (node (lf 3195157) (lf 2097200) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 15637733541) (lf 95669054717996) (lf 15637733541) (lf 15637733541)) (node (lf 127557845983428) (lf 16845537300) (lf 127557845983428) (lf 127557845983428)) (node (lf 68727060930605) (lf 9076770939857856561166) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43432789811215) (lf 11678277678) (lf 43432789811215) (lf 43432789811215)) (node (lf 855780147877691534) (lf 138553498501216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 138004682096688) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 17181098006) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087250813074) (lf 6346364587667236257808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015777091735) (lf 8855337970971087274030) (lf 105015777091735) (lf 105015777091735)) (node (lf 8389369941) (lf 1071984265065775208) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 891802890870849572) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221195) (lf 10201251864) (lf 221195) (lf 221195)) (node (lf 105015575691422) (lf 101165472088072) (lf 105015575691422) (lf 105015575691422)) (node (lf 7852564517) (lf 13288128520) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 8781713129760258621496) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 116559910174766) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 10402267168) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 1062930883167911956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6420178585566483398790) (lf 14228414548) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 1008893184392675358) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 140754334187576) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664576213) (lf 11140382752) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421443301523) (lf 112159850332176) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655861) (lf 900818886755680308) (lf 3825655861) (lf 3825655861)) (node (lf 778319) (lf 9395339272) (lf 778319) (lf 778319)) (node (lf 141304157569248) (lf 134151425392676) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 53328528793625) (lf 8264916047727113371672) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 85221546655756) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 140753863868424) (lf 7047274535) (lf 7047274535)) (node (lf 3522863) (lf 118760544075846) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238059478307602444) (lf 12214452278) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644899552838074382) (lf 882795697320525860) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960495) (lf 130851816718356) (lf 7449960495) (lf 7449960495))) (node (node (lf 26940249612297) (lf 89620801503262) (lf 26940249612297) (lf 26940249612297)) (node (lf 64324987297813) (lf 7527091331768779194412) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159866671256) (lf 13288824902) (lf 123159866671256) (lf 123159866671256)) (node (lf 65428660084791) (lf 1107986671322202144) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 31337759301653) (lf 7527046280379342618640) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 8265060179407863906358) (lf 499755) (lf 499755)) (node (lf 140752589668572) (lf 891795194289242120) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 1153052357631524902) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 7379517368183718068248) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 1098963530625744908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 1098955282677366796) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 135254426697816) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p35044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x398a88dc557223546968d28e5d1df205fc74a51a5a34a39640c68e44a34b06640c08e8e8de7045c09d46ef8a8613d42bd46718de6164c377466d8ce2164433651a38a8e46863ae857e8fb321bc3ec519f8ec216028cec5d5043d466e3148690a333022c05651978d861bb28cac5470ec1464e191837a84770eec1de823aa3230ee41a8518f8b1e1644348518d89ca26f28c5c099153d46263fd885a841307c401c82770411379608b814081df03bc6f280fd1c4d461e04580e2a30b022c06f5183811602c28c0c72f0ec51c3636186f08e131c242cd870c8d3b3e5c7cc869d1f29422e0e0908b0a6545fe2fe823a8b070f5c2a1854507fd16062c185190b011fe644e838310121fe243dc337112e1fc643d87f0a2fb163c348511583ce44540f381e113a945ee148829904ba02ba889c1ed222545e62b2857aa2ef079c0f089ac81df03dc0778dfca2eb022c0575173838a02ba8b8c4870d9d45be04580e0860f0c1c09d516d83fa0974016516ba29e02028a9c05922a545a62f6868ea2cf0cb4114501f8bd6101e1e884069f7b407c38f871d1f79407e7e08723203d45961e880650811458e17583a2a2c30e2c1ce828ea2bf07ec2fc85aaa2bb07cc0c1833300f2456e11489a9a0d21e024cac11f0919264e4d489950daa264a4d4c6d70db626a28acc07d0f7f1efc8abc8810f051f9643987e4a2ab182c113906910a91f8643f87e091234514448807ca2a70f44203915180fa453e40a889190fe1e02415c891112620aa8a6c01d004603828a5c7111a5d452624d8889105f21ec41751478b561cc43648532a28b0f440f987c9102a08a437e8408a28710cc30d5141911221e639487798ef221e289fc3ab0e6d0f9e1e783e6a27b21fc40a513b8a4214c4234513983e2082289bca2f03ba26da89ac0f901fe37f2899c18f0306066c7244bb5857e1a4a5d9d133176a05ec5d95133831e060c6165131875e1cda897c5ed0c3544b639886c50a6544ae6f680f11c3544a6374874c816f045c09e40b38166004c05b5071877641c288dd11b0add449e0dd814d039544960dd80cb0399448e37286df0b55448637c8752a23f0ec4321873aa23b15c488dc3cb08b32114423880483af07040eb445588aa142c22c51198a8218f44355117899620cc3d7511583c626b2889c1e713811d3e2a6874e828b1cbc3a6874f0d86172c2d5413f827e00540a2511180960fe23b8c00f0ee21dba887c06f21a544362b8910b8eb2442681e8840a20f171c1fb51058b6a0822881c0fb01f23ba2880c34f21d543fe17983a2a1fb0bac1a950fb87560f2a87cc02302dd43de1da83b7043d43d608b8172a1e70f5c0fc804d005943c621790e8984f096c1474c25984e309429950ef8baa01341fd4811907e2042876c8810f7d43ae361870aa1d317c487347c7822e012418c81408eef1ddc3e34095838a0252207c3d9081d439e1ec8410a1cb17dc2ff82c0a1bf0f6486f47b5842200b23bfc7b50ae21dfc42450db804605da3d6d0db0f59438e33982c4a0bf1dec3d84827a0be209a870c6290d1d437e2ff8410a1bb07ec11d50db9126210286cc12f026a00b286bc25b058943562a484b6a1a717ec20ac3d9082943468628570a19f0f64866c5ff08291e4e43987928f4321943d0486190e62182865c54508d143262a383b5218f1cbc3a7480f91022032006c00d000216e432283e710c221cc4074831912620c23bdc77b104d1f5e44387d6a18b221442150c39062224c4414835908e20d2419c77910651fce41a88470fe54306408883f0f8942fe406888110ad42f60e081c501c142ee36b83af0e7142e631486688d53429c35447eb9122224c3f550b784b60b0285ac5ef0c35198e12d866304260a42859c58f0e0d42c62cd85a10d1d42be2c785910d1d42b62af904ea15717d438350a98cee428c355c6ab214f2244449886890db1dec43650a5a07a220a851c55f0cee1d4a850c35b05930e5c164509f83fa07fc1d1509da1320f2284dc25b052942668198758a06f19dc81b50978f9221fc40550958e5e0edc33287509e571c4c3888f2aa127019c0705091a0f60f22847c77b0f3204023cdd07b078d1df640281010efa1e6a846c20f07660a3a0ecc0dd03b1422e08f81d68fdb221c3f6508987b60f7429950878902132a842c06f0821420e175907ea1030eac54b507f84b60ecc1d1507d86da1b5c1e3873720f722143ff5079936e079c4ae507785c20cda83ac377036941ce09b81b6a0e307040b281d6a0df171430d506d8ba20ff2835c7bd20d321fc3e4506581964192833c7570d2f40cc1e646958d2a166434b50658cf6387a073c0bf20810396072801b01cd418e44e83c7100f1dfc40347df8efe1f7a830c6790df61d52425c55f0eb11db63b6884b0b19417e4378898a0bb0ddc82dc167036941663ac9057855e415644c87dd90de1f72829c67920a3158c3ac504f8cee1d623edc8930fb5413608b802ca09707040ec5049842a092a435c6a90e7621ac442c8871109411e0dd82db07960734822c7fd2087224c3d650418ac206ec33b8759039a40fe44d87b3908e1eca81ec893112140ee285847ca0730ecc14850378abe1d6481ac3cb2067224444987fca063154c2b8502f8376155c0e5502d85a619ec35545758896119a2b9c5750a0e15ca815c365079940a631a839d0a65) (ReplayFast.packedGroup 6 0x3d64042808087cb453c000434d80b2179a042c5890b0a104404283e5069a3d840428c851eae090438d8f468e8f1b1c1d145878e7e1d821a6c585082202142c4834d07cb3cec02b91e0869b47dc2088085190a3d5c0d0800123fa1e0c440880d03f616b420880850be20f646448c870c3610bc7a880370b7a3d7c36185ab0c5a0f94383834b86960d341d143e58b5a161c3a386ed0dd60ecc247866d08a20f92042c5851ea601644488f53010a474402c84110dfe01f43b78f3b23363d02426d0e11eb902167a98411010a3d5c3b78f3b109a3d441eb80590b5a3d048cd807d005e37d423291d307f5466e2c485850f0e20fc3e8822705360a8c7ae8f638d5a466a426c059006e16f403e91f51ebd1dbe8e291f6810b016420885ad0b12161437f915300fa1e0c3c38781110220fc43f876f0fa21e8c0428f3b044e47943618f5f0b7a3d448fc9142810b47dc37f85ad010a3d7c2de8f5123fa450a042c5ad0b12161c361870b064e08ac1a78e9b031202140898e65096247fc7b144119eb616e47a883d7109a17c4208484d8b0a3d4c02c884d112317cc2f78f3b1ec2474437f8890909b01647ad85b91ea216dc7af85ad109a3d5c8e787890ff6206c2f38f6123eb1b0c8fa51cfa39e00028fac5870b0a1e243c387fb107e206c3e8840923ca12fc8fd8f3a909b0f5c21984ad07fa011c087895c8d032204426858c882712cc18b86f0818b39940c78ece81033d64062868108263d840408f4704823cec0f980570bd247868f08787107e1f4411391f9053617c47a082a323363d728b3c1f300ae020e2f49166810332147ab84130e363d82000c0810002020a209cc851eae17c41ec84131e76015c8f08783110220349048f470e1a47d2905c42f0c35104e8fb8c851eae0684905800100aa020c74d8783069e22044068412a41732147ab91e10f06220440692098be2170c3908f631ebe1acc8ff861b091e10bc7a89207879e00dc1f451f98d5a47e2902c1a721e9480635685ed0d25451635690e08d033d6434080c48c470f5c31146819ea601648e28f4704823cec2f592010c420c9c34086ff0e124742340c5eb03e60164900822705360f4403e91530f061e04440887f109a45147b085ef23ca168435e858d0d023d74901c6ad0d25480602c83d10fa61f243fd887f10361e04204808100fa138c37f8f56a3ff1b0c39f86eaa3fb1acc7b151fb8e160d3c74d40c59eb247a406251f99eba0a8c7a0470d879e1c328f0c5f107b2478403e470d806e0fa48e384930e1a3d7c18b8e64a3ef09047a351f184c60e8a209c5f107b2104c385842f0d863d448f88f5ea3eb3d44208c42f0821455e8ab880ca3e300dc8e3470d806e0fa48e3848f1ebe171438651e1882600dc8f051e98be210528f0c42f1ea145ae0f985e9066608a2642c5f107b220962188410818b3d6c7ac8f5307a201648b586ff00fa1e243c387fb107e206c3e880c5064e188479d91c51e8e0d141a18f6123723a6a3c5c6c30e09188e02591e88c4307cc2f58228818b016437f807d0f121fec40d83d1018a3a6c30ed1b923b903168e28f470356031430e91e0818b1e1c41f87d10f121fec40d878311021dbc42683d1190a17bc8f88f3b0e1605cc0f985eb203e1af401181110b1a10241138f41001e187c31086230ab20a6c1508e2108fa038c412810f110e025c3c58088810b056c00781c7010a03140748e20a3e30d3c38446ff805e00dc01991f08c3b3d842f581f307a21e0c3c4878711021fec41f884d10361f442048229044e1bfc14d858d0c3a187c7ae91f38bda1a628f8ce651ea212bc1eb85c723d310cc1fe515b83e60624195915b010145ae7a98f5b1eae47a47a3916b23c3090479d516b9eae3d4c02c83d10bd647448b58f4123d23d1c1a385ef0bd607cc02c91cf01021e1c8f091ef907e1f4411382a31eba47b63588f62a3d70a8411351e980b20f440d0871b0e4202047b18f611ebe1e243c385ef0d861fec41f881b0fa2479479d870b069e3a6c25f84090bc63d7435891e784561a528f2c1f30bd608a4193870aa2d73a6c25f818b22d610228f1c29b01d147862f581f307a21e0c3c38881107e21343e88227053647828e8cf531eae01647b085e7102a21fc3c091d0a3c31c2c2d086bd0d26163430f8f5ca3bf010c05b45e787a2179c25e8408a3bb1c247b051938776464a8edc0110042174425683fca3b312bc09e51d78022007425883170281475641f87d08f9b149423340078b421a62002c06d1e7601bc7a985eb00ce38840018001000a001c15087cd044e071c3e987fb1036102425e8171068e3d828e9c0371ea210cc7ab8417239a474604091cf833a3b3a8e6cecf01fe3d028e5c2a3044d472633485a10dd5471e1e785bd09220fa28e2cf4107863b3a8e1c07121bd470636185d10b5541b61eb906ca37f060c76751bd866646b26fac035006237d28ddc18b097e281a8dcc5e7098a10228dbc07f06b320fc3c3435786ae0e3c1ac51b58dd60bbc33851ad83e646b23e6c1f30542089c06687cd0f2f21cc3cb51b3802a00440b651b1802205ba8d7c1f3044e26a403f51ad8bbe018411451ab87b21032432c15d0f9e1e9e43287a6864b01ac2084321864a0e1c1904afd87560e9c1d48afca35305d472c81971df105d60ca81a11cb905c60ba801d02e1469e79c8ed705fe)) (q (ReplayFast.packedGroup 6 0x1dd240cc83f10311eee41f87ba904321bc410479990de1e62360c8870d81189e44386268f1b221c3c64383910e0e0a40fc887103d1fa644987e88fdf224c3f747b990e61ee2174c88105d11e4644087908ed721fc3b546c190e21b02313c85d0c4d1636429858c903b21442c647f7909e163228bc83b0a2d1fa641b85168f1f20f428b478d9072145a224c81d08910e0e3fb838285d31fa417440898f1e02223b9c78d0111003e3b9800e8ed71dac00747758eea003a8cec73f0b9647228c9c5f72355462602f91d4a2ff06b48eb462180ca18821a6c42106990c961ec8324847707ec11d517183f246728aac73122e108262dd8208932b0f744ca501f80ca407a3a7c72f0e9d44962b09124a2230f5c88850f783f243da883c3d7220d04860e181208d9f1cc4367426583fa0992227c3db089d40be0f2902e843f07e410f43f987ae0fe21ffc3d707fd18d639986348e9b1cbc3a6474b8e5e1d2a3a4c72f0e9112361ee848c83ab07040ea41db8382076a0e9c1c103a51d46397875087f70f5c1fd43f787ae0fda886c5fb010943be1eb90eea12b153484a50f5872e0e441a9429982be00b2149c29307120a62867c28d0745433601180aca10b17dc87350838c52199a7b0c38f070a464a412c5cd10493d7e1dc90828fa71fec3e94f59889a11b27a9c5f50e093d1e0f982a30d4245527a0c555221920b6443882c9d370f447af4e65a25a26542994d9f823614ca42dc1f30552089a1f4c3cf07d108a60f98228902b0ed41d140ed81da01f22f3c06d03f60d3c8bf4005800a3d02062c5cb23fd001606283d9000a18047ac824887cb00cc0cb807e818b00146cf80c509a618047a9843d1e8e092402c80050bba10ac74d8e650066065c03f88150f12179c3fd8f6110b60f9274dc005085642148dd8e9b00da0d0c87a508580b200142ee83d1085605e40d388151d363d7e25f84089e8f001406287231e8d3d6e0f991ca9eaf177c8ee4ecf80d61052426c5b30bb21a8430540c5818a3d5a3cfc0fb00f9104e36185d108250f962fe834507ca43ac30585b11ebd0f96002869b0d461a844268f5a824f17f438240c5800a180412483e51d3601b486780050c02093c1f28e9b0492367c7a98127068606ac03680c4824f01640028423068606ac036817302e2044408b81c71cca00cc03f87830f0a2204439879f0f723b3c07f812709fe15a40f74127891e049a062c173022e03121f2cd9f237e0014300824907ca3d761ec8f5980e24332710c6290e7e199a1f2c3e5082e367c02a80050c02093c1248f5307a220548dc91f51ec118763c491890c150f966cf80050c02093c12483e5064e187471049cba3121e2230ec055000a0f44211861d102b0014211881510fe1e044e54f518d46182a79dd15700fd0f967108f3b1cca044c0198055000a0f4421183e500fe0de41bb87830f122d4444087fb0f3e206c8dc8f610bfa43ac09386db1ebd3cee0d683e51c43470c7a943e580aa00141e8842313fe0d141158f6113ce46e416883e4928f26a403c485f8fa616343fd88528feb17c420b90e6894b01bc642440d894a14ca042c3d9210900167ac80850be20f64002841708191f26440885e810b3d4c00291d1010a3d5c2108d9e8f2b21fc3ca46ff84ea16e4229919a810b3d040028f591b3e016420e86ff1ea2188c73280850bae17cc2f68f3b1eba07cc15182270f9221fc3c08ecf01fe063c03c478780b205f408987f4810b367c7a080851e82367c7ac8005082e10747a885c704823cec2f581f30c36188c73286ff00b23b3c0c7878690cb1f8416e480d8356473a3fac333098a2194310478780f247bc3c3476f895a1402311c5c70c451c3613a84530139188e25786228103224c3fa8382800b3d640408005128e01ac7108d9f00de3a6c0388f3b00a200847a091cd1eae062c07a876f00020ccc3c187871ec2220441f880d0fa247742c285e50e1a3d747a891ed0b11473621885f10819251e03780711b3e01440358e211e763d1c74d818906561dbc7a045898be216223b7c1f301ea0a8400089a9044500167ac808123a2367c3b78f3b1ea617ac8e689471e82019c710805101ea47743e4887f0f0201f437f80051ead47760f991ea928f367c74d91bf0ede3a6c7a98f3b0bd60f4402889471eae12fc204881510fe1e047a08d9f1397021400049479d9e367c37f805100fe3d043c4878701fe1fec41f881b0fa2014474d8f5307a246e47b085ef0ede3cec2f5840900e647340f98621044e47947a08159053616841518f5d0d2618644a380d5139547360bc8f531b3e474402891cd00ce06ac0b381a71c423b3c7ab8e6501e600cc03d87890ff6206c2f391dca39b3d4c3b78f3b1b3e47440288e9b23ee47346cf8f530bd60f447ab84bf0812205443f878102f200028fbc1790dfe01fc74d83d10f121fec40d91b91ec20ddc38451f5868a1c228f0c5c30c521ab433551d58bc611dc20340818102367a1fec3d707f9205e0678797102d1f863f087c8a3a717bc3c551d19d9e3d1c1e18f408f4721fc3d14081a39a0202412c3d7008e20928e7c34702e1471618b84b10de1020e0f98082a337187c3224df58536038a644c3d1066646e43108c87a3aa2062448c3d90b86011c217882588ca0fea231c46308ba14ca2c4c5c7241510461ec85ef1049021607f8ece8103) (q (ReplayFast.packedGroup 6 0x4c06441903d25ff158c93d52fd85c20de453552758a7e1ca493a8738a5f70f1c97cd27f0ff94bce1bc92f2a5ef0f1c83dd07b0e754bd636a8a8ea5e74b7c1ae92e914d64bbc54587f325e62a542c0875d0ac61bec54b87570a824a6a3f9c4d309ee2a44547855d02b21bf424087f2a5e72a3422185610df619dc3ab889711321fc43bd8337039211f2978c6770d514bbe054810ea14f429c35252ed8aba056437e81cf066e4bae3f887aea56f151c95b52e983c22572973c6d70a821ce2972c54309ee4b642bd88950a4a221439c87370a8218dc54580a908d94b8e2a192d91522225c3bc86f90e4d4b7e96f9136a5c3122409052df86ee29ea43ec80710f94ade3ae92b6a5bb1d742c052db910a1ce296cc57b0a9e4b5e54892d58df21d5a969c1e515254b4644190baa59f4b1c966c20f049e09142f9906ea597158406581cea593083c963873f05214b1e107831ca58b1b6c39452c3841e0c6a960c20f05214afe37c86fb16f54af637d84d30e514aee221847ca37346e423652b9826e0c7a5b0c6d50dae2d8295bc65b218d4ad6411856ca5671974958c0a905294abe29f90ba98b319dc54646a98d521d625e9cbd30306316282fd05f08f94ab62b29070a50f1c0c1709286a4f30ef493c52ab89ba15ca954c757207e0732953c5fb23554a964138478a547157c950c443252d4a7e3438758a53b166430d529b912a4a6644290baa51f4a3c55552978eb2209c23e529586460e5c14852938a7e1b5439c52918df6409a947c68714c94a368528738a5171ca4944c779112d1e3e3c7889aa50f1fe43ad4fef89c23fba251c4a30a654a1620184ce89af157c201870309ae4a0e24084c6a5031c0c3ab527fa07a49ea93ec55f24f71bec3ab527981b23d4293bc0d905891f7e3ef8828a4eb1de444452738c862b0241ac835113549c637a8756a4df1fec446526d889e14ca935c4b9096a49a6025911aa4cf172c37685a10ccd3a760a386f506a9368e11582be9aff01bc2074d799d3a35fc03280631af135fe74e8da300c235fa74ec05500ae016474e52658b8200e2931c94b1282032c49e526180a603d403c525f832a488c3df8000a09b019c826525d8bd6089a40ac6f10dd60bac40a525b807203ec8ac5259811602d292bc359000149560349208a4a7022c0875251806a03ec8ac9242a207440c000524f80d64212926c313027d3cee01b81a11e76471a910c8590c1547fe022810ea39712648e548938d361a5228bc47d0ef6145a3d1c7810f4641a43c181f324420cac089858b0446224c8ff420785f6081a918c5d524611fce19b87f30995492e3e8841706b201f2924c5bf05fe01e43df820aa48f099c08680b2a48b010c0a143f9808e0fe2921c5b5007149062ea804d07fd48fe2ee8423006a48f62da861ca47718c41325239806e01fa91bc5a10b221bc291ac5b50bb21a8490d803881db00c402980eca46710b486f5231809a0ff230ec61d00f904a6094820aa45f16cc4105111895e4442916c5c109253d3e0258f4e90430fa41f3853d0902115c41085169eb717947ad522b80de43a2914c5c107cd112e2258634a44f0bac1aa44718be20c92094c4710251489603e89a9044d083617b820ca29f014c8c4807ba29e01ea85fc3e7217e182a01cc03904e244e2911c03f05f6082a910c061065608a290fc3b321354876054846aa43743b442b860aa43312dc90bc5230af5485602085c109260bec909c8130eee082a908c0650bd63d6a249c49307d1483e20b920ca37f17b48df520d8b8244e486083e888e31e843e1446b88d614742384df58bd601948348df5044d482e32e86b4a4130aec2fc90dc8957122c3658120881b12ac20651ff822605fc0ad4e9b80c63a6a880c5fd220147f6142862d0119205e2b7878d1085017e02f9189054a205a8fdc2eb063547e613185aaa3ef1be450a51ef89660ffa7a6c5990ccd023604682649e933d243c58f4ca3db151c3a451eb8b9a0ffa8f2c33d02e5475e2fb8414a3ab151423351d18c52211a8e7c131024147363618f52a39716f41f440cf870a0d6a007c00f019d47262e383faa38314942bf51bf8d62186a4c8c36d13211e5e1788120801f1e5c00751bb8a8a11a48dcc5250af546be16c9036a20b15940ea4f4f896641b27a4d1051e9e1c5c7a4515d889a0252641cc81190614ca850c3b92141450e89085b3007e215c40783e8940f13742788a069eaf01747ab51298bbe089a890c5b30c15407e80f8c87990e1882732ce65203d446e2e683faa20b1c6c3918f64a08f42bc8975029a1623d4a7a8c56520953d1e857861a9ccb206c3e982269913150c25d489381861dc2443d0891cc9220602a915c90ff015c8d7487383ca446a438c1e1208d21be2ef8f4690bb16bc7a848538e6640a2428c0531ead1bfe34f86fe909f015c8ee484787ae4702422c065191120fe1e891b8860f0464183483d83e244120bac19b02e920ee39791289073156c89048378b8e450a0e6c1bb039908360f8820c840f07c4103420b83e2082a1f5c3cf07d520261af9076839f06ec0e741cb8376072a111c1f3044510261e88408844f07cc113422583e608920ecc3bd03b1102e1e8840a81132024044479d90121e723c7c8470f1d1dce42387729047211c42247fb908e208a3d5c8470f551e263fd8788889320fc2244775907e) (ReplayFast.packedGroup 6 0x4d5613a8c8d88a6291a5fccc8d26aa2fe2646c27104ea32329b1d363054a0a8465353638a6214a4290852d181e0a8c6125361838a07040745359996e34849ac827517e14d7e30c8438a6bb07140e080e9217a0a6c0759224a6b726a403e535987160e7414a9358a6af4d5c5f853598386071445d88bd0059486e90d883ca6af114c672535584e62f829a9c0eb21792f660e281c10002498407580e117b120ee2a583b510754d46116822f08294d3e115865586ee0932324c6490caa16aa9a6c7330c5e14ca9a5c1eb12754d26119824891970c64465534784c20b129a2c3d707b6119a9a1c5392631191e32986470b554d0637086e70b554cfe2aa92b7221215ba166c25301820b3299ec59b0b1e1bc28f4c43f23d210da993c3bb02ca074a166c2cd26231a1c82c52e9877605ac0e952e383c602fc0e6879d8f5a15ca080c57302021e7442452d7839a4b4e3d6856ea58b3f346e3841d1fc144de11582c2a1eb163c2cc866f0d6900ee01d9136a07718ac227403b945e00ec969427d87520b2c13e48cb8ba6087a464c22d04890b1e1bb823104890b0e1638391058509f6129827c8d8318dc86346058cb2119a181c55d25a900ee9748a2f060600ea24fc22b06ad12761dc822b21ea0b02202c63f267109fe2e4821e84af1d5c944815484ab0b640abc6410d5100ee0dd8a451196151c96b84d309ee2a3c548855d090200ec54a875d151a1be43ab8895112e1de40aa8a6b076a431c32c8a8b088614f43c6415586da4b1201dca4511960b6496b84f7151e2a44240855d09a6151c1d486f9267a1d5c44a8897113220cc3bd886d098e132c0a381c902ae05540d78a8d02460db453583b5105a0d9c53d8a910df2291416c8a8f09020ea446488cd0cee1014971803b0c6e1d44368903b093900ee09183b505d620b43eb869b0d4e180438f8605093e4c9c18e820104f609fc1c0825704aa00ec3609310a64f1b848ce83192022092c1198704a5c70ed486386370d514b5e1d48a8d0ac64b7454a82d90d4a225c44e8833100e0f1c1b68a6b20e606d4547814715223d2637c93149197158c96b8a97148a0ea49498a8f09ee150c2bd8525233e232c31b86431516119c9978a45152e190c54583f50c6e2a4437c8757113a201c1d48a6b22e20db436b9327078e4b8c16582730c021ad452c868d1e91232e9498a8f09ee1cdc39d86d10dae232a974c37925d14cf61e3933b8ffa40f48568a8c8f1f1be424084430a7a1e3c3ab533985b21aa299bc687055d4cd68198756a5d30ddc517835d25d2043405c8a6b14f60b849768a90971b1b5c36d8b8ca6671a1c82b875aa66314ec85d532f89ee41ca465c8cb14d54cb688690df06a520be4178888a5af220c81e92d68fbf0abc3ef847ca657150439d47f98df60b843fc8756a65340f43528a8ca64f2a4454b86d70df24c963949323a5121d5a871d03f039d144605c90e288af115c288856ca64308ac160531f8bea1a4298ec53709ca15b288fc541223d4c6e1bb8244a633110c22b531786f206da98ac48109b2132a354c6770abe1aa2417c82f09394c4e11b9190a6231dd440e530f8cae192c2d5530b8ab64b52181c303145d4c1e43a872aa5eb20d426552df841e0bb418d52d990824b3681e92b78aaa49ea415c48109b21be424e882b0ead413e2ae903d25a93ef61db92b69f7301bc0da4f858a8a15ea7c0c0a525b11fce81e86a58ac2413a181d2df226e4b4c18186d11f0a1fcc53586d7152e0edc2a392b70ea22a5431b8a8d0ac619dc354875905a6226452c886d26161a9438487111f791fce9698f8507661fcc95b907325ea2a5a465c5350a7e2a3c09b921709711fce0f0895d25a63e1454a88cb0fe63e048398a8f09b22a427c2c6d1037613dc5488a8f0aba120436a8a97212a2a2c29e86f90eae22543c6844315190c0e969913725be0c0c53583b31f72134c27b8a91151e12047c283c107864c1c9668a94a60f4adc54b853f0e724c1c4444f8587663e1495b8a97210214fc39c8889111e20bc403849d078e048c1b38a7b259f0bac9614f8587663e141b38a7b05d64b3a979c5f30c354b9633c87589197232c46782d314b2083c12d81b7036a09148468133025a01b496cc09f00594b3610782d3049e091452c85f304b6186c2e182909f0b4b347c24fb9a5be44dc96981e112ba0c0c535930f25e62a341d98fb9256e420496c4fb99f722a5296cc3b3256e2a5c9728a8f0a7e1ce4441903d25b21d6493d851f0a421a1c53d8f5f14b14c3e0f087f312b94bce2b08a8ca48b083c12247f39196233c1b38a7b05d606dc0da8133025a059c979802d013e4232181c1e125a644dc96f87f306da2a3c27b895d0a862a341d39245076e4adc9848a8b088606dc0918a950ac219dc3ac889511321fb43bd830308fa0b840658a7b261629627dccfb715221be433b8fb9239a3ed2984c0a90cca46e2982c52508d9491654b8a8f074e4b923f9d2d3226e4b7c92287f3076e4c123f9c36d0fe629ec1b683a7260a4adc9848a952616200452c930d85a60f1a3f9c2e10fe54c2e12d83b90456091412682c1042644ba984ca9109a64c1e3bc86f90e514c161b6848f05ee19c47db5245891e0bdc0f0895d226e4b7c0db81b5022e491408753038b9a0ff297ec79b0e714bce1c8916d02ce08c41a852dfa5a644dc96f92fd25e5)))) (q (q (ReplayFast.packedGroup 6 0x41ac7ad48cb806a00c45f047c18092232a1a6c05922a20d32237cbc908de1f0420b8423210a33fa3e0c46f038607143e090f30fcb2f242148ce48f8311bc65b8bc9085610a42118bcf19ca34645f88d25000a33fc350827124861f043f282dd054648cc6504bd9807230f2237cbf10c02070c0e281c117b243cc2378439121700ec634446f8a6214840e281c317b243cc23480090b9e07e448583d9005a2fe4314846e97f32f6465b8bc9179e07140e190f31a4a33943508c4897b332dc5e48bcf000a490c91a87c506b22fe4692490b996e2f2434d8bcf17e22f644858c4d18e32f0c0024c4d8c0214c429485210a5a320c928923500ae014c02a8d07193e306c62892090686093a625cce1178631fa485cbcf038607148798ce5006233fc2ee805912152f6665b8bc917e22f3c34d8bd9000a18040048cb717922fc462586b90d362f3c1ec8531038614840e281f921e600b42348049189233bc61b85d9189a182c2d88cf30e7e173c10a82110dda16843374c4d806221641ac8c7098930f640188c4d10b20d646248c71a20600e40bc87e718a5313689085d70829312e34d8bcf17b20f6401881c3038a18a435785f717f21e0c1ac880f10b232540fc85cf21e631242d58cfb2242472c2ed8d290d8634b2624c1c3038a07e4016804918792fe6018910301da01f40bc805700aa1f9c62582fb18152f66138924324a21f043e2805300aa1f941ac82dd22060a6c0bc87e726c2302a485c90b22412f3e07d8bf09787016491f40f1810e03c402fc47700bd2ee635785f521c12c4e2fb90e095ff2bfc2fc85f519512bfe6a785fd194d2bde01b81a122062f62062c0c521c2352a062c5cb018a353c7108d5a818b172c36180c51aa632b44e5c62922bd10ee1eb83d90875214e1a2870680f701ec41f47e7838607040b747e38e7e0e741c5919d0ce21f2610c828e8f27068403f470d864e188224ac5990cdd11be108866a8413170c356861a8013002465b409d8f7e01e2004c0091a4100e602a817d00f100265e4800917e100362f5935c8013002407d827526b20e2c1ce8295001a4d5c68e804d0d46001492187c10fca0b7414d936110a50036298852108da03ec13a838b073a0a54087897e801309d40069359005e0e2c1ce82950732082410085bb0e1a002402c925b083a3394694804b064630f417f8a4080131c342f680fb04ea00bc1c5839d052a002420b89550212493c23786b11a2900262dd80390f8a0d643e0879301f609d492d80ed001202749ab8c1d19fe10bc927446f8a420e2c3a885bb00721f144088275005e0e7414a8d0b092a14c4290883708de338422983eb0daa2c4a24acd0b04020e2c29083990a5a340c2138ce100960c8c61d84b905fe125457b470d8b7600e43e0879301f609d4017870d013a002492d84170b8a46fc698479199fe108468c470d8b7600bc9ab804b0e1a105c217925b00b233fa386c4510b7600e43e28359220e12b461e8d19032e440c9308421183a493c67f420984ea0e2c1ce82950386071400290f30a4214c423782088dff455c03e42fb838a070415d80e884134d5c523400d873a0e4c17d82c505364d640e281c1001a1c345e78209175d187687687e284131a7c13a82dd0fc61f2487686ff04122f0c0268bb8801b0e741c982fb05820b1414d9359005e00345fc861d0b7644e43e087e50f220b7434f8d248f230e741c99353058900361ce839305f60b04162935907160a5429881c30a4207140e090f308de0034386c0eb01c1003602481c5038643cc14d802f03820034386869f0f22272c13a82dd0fc61f9c3e483590dfe01e461b817902fa06546268cc315eb0d0c8d949cb97d6107463847918d3e07140e190f300fa1e0c3c2880f0fca3122386cbfb19de09d42298215045608f457a8aff06c6334a006c1c5038643cc00489cb001a00043c18785101e1e443f28c7d17f61c346774c7d8d3e312616e827517d616e49ab83e6801b01540e281c321e607040bc8c4902de1a7c30f8bdd189a09d4229800c989331040ca823d19a5272e02c841718e231244e58d0698e3105c4e58bee98931a7c13a82dd0fc61f2437f8ce1139717fc192461d805e14c429485210a5a2fe45f08c8f01f61a7c30e82dd0fc61f9c3e483590dfe31fc0258c331762440c03c841700b2272a5d8c1c3038205e40ca817d18fa31241a1816c85f74d5417d800495d7155c96b49cb864a320a30ec5d70bfe17cc6408c8b00b216bc211861c9217272c03e42fb85f60e2c1ce829526b24d54638869f17f207140e082090f821f94646890b01d22ec2485c2fb26aa03ec5fc81c5038203a41c5839d052a214e082895485f70e2c1ce829526b24d546388bf90a4214a4298852d10a600bc5f08baf0b7644e43de906905f62f8c322c0571eb50bee30f869f17c216ec01791390f82218432290ed10ae1ef486f8bf70be609049ab8be717c207c400b801907160e6402585c717b60c6c2d582fb0d7a242c57586850ed9437e2ec860b082e108c86f8bee991b0a9407882dc98e32fe46478bfb005e08243e28359191a012c5e78c410a6214a4290852d038a0704638926101d23092638c18f18e132365fd85310a4211bc6468ceea6ab148429881c5038643cc237838b073a0a545f8935526c91f8615185e500ae0b743f08226a6cb07140e190f319c9) (ReplayFast.packedGroup 6 0x1a4028829b018a341464f80f1225103160048051175e03145fb8ca5006217ac91240c5801201445d780c481e300240288baf0fa20d6403e800100622f7a062cbf1194200c49ad912881073484314800900e6019c034803900a22ebc35780f1046a3454041829b01ae43440048051007201cc03480670d3634542c9884717ee2f8c06285dd22521b0c8348bff10aa16c43054847801201cc034803900a22ebc018807d0f0241a4124884708722572423c00900e601a405c8011175e34840e08847007625c4877899b049a158432e821f039a0dcc3d9899711364bfa423c00900e6019c034803900a2004469085290a4210f41268d4b108e490432e821f06f215fc88a8c76908f13d427c911518de44a462e4235801201cc034801f004234842d585cf049103c634d85f519fe03140188d1d0bae108c5e1807d0f020d6489e88590c1644842d88c530bae20fc74d8c93195234dc67b8d5522b612b466c8315267903165fb8bdd17c6300c211884481073254039c03919fe03c401c800900a22ebc68e84230bba01cc5f8803100fa454c3c1878106b2203c89e8859183a0024036847718a6014400f883f0106088457f8d2119ca34946968629108e34a438f91f51995020e1108aff0bba348401085b322420f9c1f4869b08a2123c062823d0105031657f8d210e3e0312041c69b21c2334a039c07300622fc2039c393073a0afc0048073084601445d78d210a6214a4290852d038201f43c09069184630446078f5b0c4230941938171010630a42fa82351855020e03e878120d20d340418c210356304a611c423001201445d7807d0f0241a465b8f571941213e2d983e688df17ac42742358c521abc34840f1807200240288baf073a0e4c465913b00fa1e0c876823501e208b415f42359a0a32d4237883d190103c60048249046a2ebc02888cb007244ec03e8781227a03c46118cbd1786323492886a117f5308e69086290d261a6c63840f18012092411a806d175e01444658d21007244ec03e8781227a1e0c876801f1976322c5fb8c2318ae499492d80f1107e33ac2df8d3f1a8647446a0513b99fe43462118d1c997b30348c48c8e991b323465a8c11197632f42ec80cd88ee454a01cc00900e201ac037805100222ebc65b90d1183a105c6908d1d0fca10ac6298bf119424c0c68c8031010e0a8425780cd187a1e0401c50d180a201c4076c06f00d630746298bf1194203b40188087054244ea076c00101da2f7a681d0d10e7532666818c98a38f15ec3af5115976644528d9c04b17c92f7e5ef818317b946760f288eea2b345dc49d51158382445449d4bcf838607145e75151838607142d185a5005904a62df82ff025144ee0668780910317a444049a98542062419592611352088a897d06b227143ce1ce838b038a02bc05980450521437e02180ac8f2b12b4378476b838607140fd80710059162e2e0804122b244e20a9c5310a42071405980ad008e119a066c1f30f2a41a41138223019a162c0a9876aa10b13ec8d54e218ac607326adc01101d116be2d7860a9a6301a40744cdd996e34947ad8ca0998741141e44c958382043c0724c8d9976108c65a4c498ffe0f12603c7d910052f960e191d88c3b158c97f903f224d0b7630e82dc977b1a7c432c2a310ca3d6a5d7cc07175e2f9407c8bbc975f03fc07e8bae980f317c5ef80fb176d2f3e2ca859700592efe5f8827100091f8e6468c7688df14c429485210a5a2fbc1388c82840f18a4900400d873a0e4c6614009996e0e741c981c503821f8c5e48cff179e0024692800d0582328407482a30212307423b8988801b2f243f18cff00b2301c65b8bcf17e211bc68e81c3038a07ec006800504e209046658207177e00b41eb8ce5083a31225dfc059177e012c20e8ce4840f332c61e9085013a081a5dfc27100fa496c3c185c121da339410390de801b11bc11f8d1c80133254004862908de1f8c68e86ad0bda1a4c5e48cff00b2301c1ce8393177e0afc0068ca0977f00242378d1d073a0e2c5df823f051d2efe35685c323c22efc89d4c9588de347400484171799301e0e181c5119643cc6564beb8bda45125e8c37904892f362e186ad225d2efe1eb85ed038607140fd802d07de186a3f1c46f1a3a356c12087f50fc52bde68c842719c91f8e00487e30d6634c23f1ccb7177e2f3c874843121e2356c3f18c0719ba2bdc00081a1033631b257bc78321da33ec932823f19291f8e5df90e9086214c429090f108d207140e183d91ab607ec016802f196e00242968bcd17ce2fac5fa8af70f06203c8e38bff0e7e1f8c9338139096d2f365df90e9086243c46ad8cb719ca332c68c8af70f0643b4932823f00092efe87484310a62148487884690012356c1ce838b177e2f347108bd50e422f4411f873f051e19b2632c03b18c938863598bd49ab72f245f88d5b0fea388286fc04b1879421661e81951995251e02b89471eb5388665b8bcf1ab600242e183d90a620e740e1838b0a4207147108469210a18a4356866b051e07e43da50858062328402b807d0f0241a47ad8d249c4343c46adc46f1a39352e0e18049062606b409d4d0397c6329c64f80f1181d330e1609360995b00c401b8bea991b0f0c66e4c4d989a31f616582d3130531364bd82d913191fce81887f3108131262e0925a97f3170c94e866a97c3)) (q (ReplayFast.packedGroup 6 0x50c18c80f0837300040628083006200cc5ed8cad0c462fd4465824317ce12cc078c72117fd03160418035000a34840068083006e071414580c4810703c40418059196e003400083e5037214c403e8781227a30748c48d24837308fc0fd8097038607140e0806922de00b407583d700b201f43c0913d0f06203c0dc8d2519ca00142f192290b82454c204844308ea20821f2c059073a0e4c0e082c107ca0394075847287cb30742968ca081e300042f687e4810734840008beb00b22ebc03e8781227a41a465b8001010603c41f285850bc62fec92d823f19790f968a98d2508ee3072078c40119324d8c92e40cd87ce430489c403988a22f7a006ccb7002200240228043008e00bc0008039001a204c1f287e30482211c02c87f5019a0654078807f01be1e0489e8cbc81e333bc60b80f5229d03360088009008600bc62080f11812178c06647f599a6304c2f187f481bf037c0ca91b70f89211e6708c3b1902306c66385c101ea497a3f1c001007200341f2801100120114021802f038242f405280a70fc6186448547e39a4219b412080eb1a421f8c39f884718ce30c46318c5b18e601640ca924890a307944d648478786332a409c001001a17cc3f2d1451a4100363f280391a4200045f580110012011c64e8c9f083a00bc653800d0bc6303c3fac0f501991f9601c8d2100020f945f587e48fcf17ac73247e5844200bc008800d183a14b602b822101ea11ce03e878120d233721f2c0110012011c17dcce5083a33fa01cc0110012000401c8c850086011c6728c3d008e2bdc02b8045005e0bec3c1880f000a48b468c42fb87ca346206fc5c12445017e4ac8125127500e60008011001200e46508043008a017c023824119ca30f40028ccb242a346202fc011190900e600887f50003348401c8001082e20943f28d1c8003000468e400383f201140164001807234840e28001005e00dc01a805e8003000c01c800101be0bec1ec876b008e339206fc05100e2037a000c003000211cc02880df80d632dc06f8ca088e7000417dcca100ae32dc2ef935d01bf307407a935b10a1000600183d9007201c43b58043000203ac17d80f501be42f460442fb81d601c485e8c1101e6317a06fc2fb01d60f643b5804500e216cc692852d0bb21a8442b8859228643b41ac80df00fe42f423942fb80e20bec65b853181ea3072078cc3501ea3022000c03900060f643b58043187a000c1ec876b0072010c02285b301e201c469080010f06203c87685310a5a0bec0029247107914b6692884d196d00061ec876b008601142d980f100e201f4000818f08e60bec692884d18bd11ce0298c1c81e3004442b8859101e43b41ac83e900fa000402a817901be1f9c61640df976201ce092820a800700e469081c1000632dc06f802f006e00d4019807308ca14b2039c1c5016a0a2c63f8c330b9a20941ff84af0879017e039805e81bf34840e280df08e603ac05780ad0a62099c145881301e20012239c0df012e34840e28cff00b201f43c1880f21da14c405a8267107a11cc4cb453188a214c2296c43918c9037e69086290022010c296884708a2029c06f880f0a63213c039452d808a010c0238011012e14c429485210a5a099c05280df101e43b441e8c8318fe11cc07f8c5a81bf037c0e181c10f0601f403f80f502f242f40b78c0902fa302a06fc1c50382016402b8053193e306c15d80de908f01140218047012e070405980eb108e1e0c03e800100b2015c02a817919c230ec6408c9f18a216cc92f8af5198d211e69090ed108e30dc6258c7f0d3616d4105866b05fe172c6794847a1da203c69085b307d2123c2398c3b1902472c1058d0b05ee04942e580010de219ac1ac86c30d36216468785db224111ce0dc80590bba01f48a98781227a2f0c20440f18eee20f2001c039000632dc0758cff1a4a177469086a101e201cc8b980b3005e011c022826718fe16d490d40f18bba016404b81b9006e213442b8855101e44f4203840908ea11cc91740038072070c0e080f103f632dc001899b1a0e17643508847109a16cc42b8859101e0d641f4807d0002123c028805502f231440b68343198e06548ef8c3a908f34840e181c519c20f5c023802d108e014491e499b812e34840dc81c500b217748a9807d0f061e041ac880f21da44f442c840915fe2f745e18cef1336119441e8bdf84ce02d25e1c5590b662f0c1f34bdd8ab2025c0dc8047008a33bc64785b324522f0e221882095ff3484350884d1786265c02380451895265e03981c500bf02d41458004800707ec69081c3038a00bc0018037006a266c423805f132e01a401683d719c9211e29885290a4214b40e28c83108e33824cdc1c519de211c6474997838a305c4238c0c81e303c465b484788ca08d614580b481e3328401c8d2500ae34840e286a11eb621bc43287d10b66099c1ac807d005e031605a807388ca339201cc0730072020e004839d072601a41608c948073020c6908629001201cc0338069007244ec06280f11a0a329462b8845263e350a078c03900e644ec004806700a200445d780f10fa20d6440c807d000232b4018803302f22fbc5ee8bdb17ca177474d8bf481e300e403980832276031469086290012019c034931f01e2327c62891bd1a1d03c6004807300ce01a46508c53108a34b2062c00900ce) (q (ReplayFast.packedGroup 6 0xd4c25981470dea2b1c2b18d55975e352e81f81ca9a830ee43fe9043207a350451c85631a872ebc74e81ca9a831ff481e8d3e996f0cbc65b8d2985ae293a65bc3ab079631863fe903d0fcf2a1493e8aa88c9707fc647432f865e34a4630432f98ba0cbc107822b0489144682885111c410cbe12d83b30756083c14886370cba192c32b800119261cec441888f100e2a141e488ef11d60cbc3f383bd1471318662e8d3718c232da69fc3b902ca2aa41aa855f24e134de54283671dc934b663b8c791ebd34a616d8abc9a4b14649824cff8cba45d265bcc5f1ebd31765318cb705a20eac1e587fd208640f46928c5d19fd349617583bb02ca0d5437a87550d0e2aa268cc56318cd0cc619882ac9a1f19cc35a4cb7950a1cd43b18cb69a0f220c4478d05865e307267fce2114710a660b1829898ff0eac63f83ca99ef1b445e144d1a11e1ec223dc47b080614542684cf382be4b8223dc40308f533be1078246854f0e04153833499d7221439d4ce583860bb483f4ca181ba3282670c21902660c8266ec6d509d649d266cc3671509334e51c8c351551332e30c845a998f0dc41b38a04987b152461e4cbda08a0f2a611c619184532ee1f6846a996f0d9c7804cb5812e09f2656c44d18b532a6021813c994f0d9c56b4ca5872e0e241ce8c849943036c0164c9f825a00b264ec1d7211605ca367c2ef0d9d32663d58804992b18fc5874c938a822a7a647c2ed005932362a483ed17ee12d2645c047087d321684f91f90745320e022919898ff1ffc442847298270b5c6094c7d841e092263dd12b1dd131c617783a298cf02f40e64c658b2642ca631c3a3213e097c2d54c5d98ba2d0c05f8acc98bb02f40608ade98b7075c825806701c5315e02383fe98a7008c0b94c51a0d6082a625c6c90b5531063758f38987b0fb42334c378122099261ac0bf0ac20732619c2db05ae2c8a616c219052530ae63b8f5e860b0c141d14c2987660b4416d8b4d041e2faa612c2d121f5308e115824c9843097c2254c1d900e0f2260dc6190d69305e2ae81cc98270eac88f888f1823201c1e54c0f87760e8a606c7d904f9302e1078475063530261b883c8980705645ffc55d03952fee1d9820f25292fde295846697eb18f49954bf1842e093a5f7c2610a61086e1d9821b17d7096c1484be78d161a342d547a380c21e8a5f2c03d249126a602b89a88b5f177c2d74be38aa64b8a3c9c0570f250d36210834c97bf151c9844bdd85a231f25edc0d702190b362af82cc97b307b49a54bcd8ac64aa25e1c3b3258d2efe020920c892700fc2494bb1823a4792503c4ed140d1dce02e91dc837f06fc3b94089837e0222174c1f705d111261e98448975f158c3ab4aff808248a257bc06524b92bd601f91ca907f018c41f499b875641f20ecc1c103b108ee2e7823a80971744025404d809a45c24cbc5390ae1261e2b284f70af925ee2aa92f0921743bc412828e9197158c441888f208640f440381cd20a20a9487d4891876a04dc374831e908f08ac8c848218ab64a02409c55b0df24cd43f143c587520b5c1e2432f8ac6410c81e81cb065e1d5a3fac5550add1f9e3f285ab0e620bbc83f47e5845e1a3485b47e386e20f323c8d11703950cc681e87590eaa144c19880808ed70e441c282908dff15740a781ca8bc715bc2c2d1090ead14c61dc8da28a5b142428386f925ea1d5a259c16507760d4223ac397070e4b02239c3ab25251186332874e88b7083c12743e5a30234ca11dc0450516087a104c45b08c214ca0dcc23b03ad03c602b91288097012c8f740038386071400140eda3b6439a066c06701d100060008bc88107170404140398b82010401c40c580ca1f9a041c041019900e68e582ff2425003602085c122710006690839d03860e4c0e28001001a32dc01c8417010603b40fd85f301e2349417d83d7104a00b45d78069058a042406282a5183903c620b820881db34840008039082e2f3401c80830f22328465b8d250546348401c80831a4a0e741c982c1082e000417d88250c4600245d78051018a04240338cdd0fa20d64076803100662f6a076cbd918a503160e080e51312307423b8cfe810732dc00680011a420e741c983d90ed6020c004806f00d60afc0dc9363194204241c9839d057e2ebc1cc80c506a2261c629832b199503160848baf048645845df897a810732dc04180eb01ea307403590bc810700e420b83d9001a1dac65b839d03860e4c0e2808300d6493c6508d25005a0b0415188be810734841ec800d0ed600041ce8393057e06e401c84171a42209400080c52456020a062c03719c9020e1ec800d0ed632dc6508d25128e314c0c18c688073020c67f80c5001a000469083d90ed622441f280ed217a03ac0788ce507b21dac0e281c3005a07e401c803700fa1e0c407935d0b0a0f9c22880b504ce162c002403980723272078c057194103b61ec800d0ed603b402b8053181d03b61c983d9001a1dac1ce82bf196e0f948a880c50002348444885f1240603c201cc1c518f603b401c858a87cb03140008d2111220f64006876b196e0e741c9805100d60afc07881b98be23d8a078c53119ca337401b935a81db31ec64e80350dfe48a2062c083196e00340048baf00a2008467f876b01d9020e00680010386020c0188033018a32b44658bdb0c46090c5fa8be70372) (ReplayFast.packedGroup 6 0x21ec4104deb846e0afa1a4c349057d34a617883a2990b05849704c33a086388258dd043207a350c1cb8510958f4294985491d8fda0c0240ac1590aba0cdc97581ca865f17143764309a4921d9a123c247158e0c241b99267123a0c241dc82eb076a0cbc924865904560d4c8e991cd0d690cbe0758247123a499c184832f102a462c6f58de906e24b8a40ac3b905d60ed439780b324921ba437086e726664a540088815217a14c2581c0b31bdd0c26123832f198e0c2461983cd20663212184c30924ce0ed41238b032492462c6948de896070cbc8a18f89198e0c2493382470e7e0c5458183cd1bd23bac765880104ee1de458d5143865e331c93383b5048e37ac9248b031dc93e26184927124cd32168a18abc8613091c1848ac798663e22184c32f198e03ac12393370166247456383bd24ce0ed439781c1213e492432c86e10dce2f9c581919906124d646425199865e331c7724ac7865e331c1238ac7078a28e494091990ff909ee1d4827aa6b7186412753598c1e1ad2581c2d716062c5c37d8b1b0abe4c8a58dcb0313be1bec58d5357a4fa4d5637d928aa6a716d410550678df6157c8334f6386f23d8a9a6c01102794d2e18f8049063902c600d801101614cde013801901594cce94a80ad038a0e8a732c2151cc94cae2b181caa63f0ed437493138a961d42982c6fb2151499e9829266a613105c57f530585ae31726f5c0eb0166462c6f552ff8792411474e4b938c862e4a265c509099509be1378736a5f317242e28320a5e3157c97c83c8a5c70b5c4ef52d78ce602e416150d587da4352967c5cb0cd14b260fe81fb05814b1e43686a69e7b3e0c79e82771bf12b1e4ef8ac70c3a2c0a954c5cf0cd14a7e11782c2a53b1c0c3ad51f18e6647c2159c2b323214a5e2a483ed096905ae0b5816900593d8e1758f6298e31cc46385295872e0984056907f808641fa940c6fb150949d600880e2a4e30ed41238d41231637ba933c247149d462e8c58a4ea477024491d4ba5950a187451c44eb89d62e920edc0b903b542ce36190b30dd5499641a84c696371b44374872909d62c6a92fc3a9079549762c886ea9a87158c821903d1a85496e0378172981f0bac60752098aba136c90452518abe4cca924c54d0cb21d4291fc89b0f661bfa8ccd03d175d0cc63ed8330a0fb04cc83e491d94c6091c48e47ef912a4182153d03d0fde0a9c040427984a609e28b0c5f321b944ee8c28011233144a606093369de319e482b92e4855f19e41574d3f8dfa120426c8159099521e62fe8706848f091c43c86370cb62af416d913a99530b6c1e64c298ece20ea43cc0eb10f2091c84a820f07662fec91f911490f3091c43c865b0e7e2af416d8ef290f30ecc1078beb18520dcc1ae82470dd21b4419789c11562298c54284eb05a240ac37d8879100130a612383b3041e2fac6148461065e1d9c37386e10dd2083c1d99129222a0c6c1488ca903fa097c0159341048a183c8af920a98530cbc92483731de230a455e8a851a7e298c8b087fc9de349241b9824701d6083c1d9829122f607f412f80192682183c12485fd14c62a141688ef0a4930cbc4e0924786e23bda91fc04322f51e462ae8790a47b1d9c8634ef18df63bc291ac60d0d6948ce2af9296a45f059c989522d872e0c2c148522b87fe4904023828ea45316742d1868ea44b0ecc37386610e95355637a81471aa9488e3438e1ea42b1bec7e1520d8df22f32904c4810f21480e33b8f36a403106c6df51f985d60d428f7c07709e606928f2c1d700ce412a76cced91c320aa47765187a30e074a8eec60f0b55476e37d8bcca3b30e5c14751d1a07a1d528e5c5ef0e0d46de2468532a3131ecc44d8bae9a97157441081591a9545ce246934ca2e31fc419c5161a07a41828a9c25b057e42dc05c867322a638828adc6791a32454e81f9050a2a30b7c191514f8ab64b9210dc6570435421e26d908683b7051c0ed414d829a0cda847c14706b53a762b19126848f317416d8abd18ba423c74e83b904b60ecc107837304560a4485b86ad048d423e55f908f04b60ecc19789c125820eac31b865d19261cec4478807150a45161b283c8a11f317474ec2d114c5368e12f82909a7f331c1e64d37872e0c8a669c3ab0e7131e68c08c7898c3096c1da865b0ea20c5414847e78ffa0f32197c32f1a520cbc3f3835d06ea31846d147e7865e34dc74d83cb0ffa410c81e87e705d634fc6694d37865e34da74dc3a9149d34de531891d949e0b34554432f86f234dc16d8abd1a6e0cbc1da80eb1d3a03ac74d865b05a20ed484a820f22520a4484781fd04be24749a0860f049d450e8568aa8a2771aa45544d3786f234dc7c4c7671de534de197865b1f1204cc09683b51a6e083c163829111de45b2895c55f15513e2619783b5259e44ac12d832f076a083c19082910e7e33647c4512b865e0ed4107831b22522a141b383cd0ffa40f45319061157944a632d8474854f0a9c3aa51178dea19cc3ad5115841e0a4a197c32f157d434632e829289a330d405f84d0a11f096c1da92c8a0ff085418d507d842a0c827b1c22b09653a766a08e9b876a083c32d917b08ea3996099831a9b470f145274d418cb21d3a65bc55f253d0cbe1bc832e98bb1d8c77944b7808e12da60ecc1d11390cbe1978c5d075632dc17583b91a820f2c16b822b108e))))) (q (q (q (ReplayFast.packedGroup 6 0x17c48d542f98a6e258ca0994110cb24c7c4ac82f907e625541d6836d289a227440383c70596255c3469358a89b4c2c4b250df8ae6112e22c914287e70fcc26e896487e7504417c83f30c1e482a1f9d413282214dc4b18659263e25641b690950da2141c3398759112e1de4a25872885f314dc4b194132822196498f89591142228c29a850b21be0fcc1f6895d05f21b7c89184ad09da51341db825f089619cc5f3836d2466255c1488f931f620a8411e8f74a89b5044a0986590a6e258c29a88a31142437c17c84ad07da25742768ff9263e2554026800504e63e4a17cc53712c6504429a94131146228432c90df07da25741fa83f3263e25649249095074a43dc4aa800509da0be4a25c6f912c94eae884857285f30db428685070eae225444b889d0ef2201c39483c705f24eaa86fd3f308d615d4295844d224612ec84a90dea8930db49da46e58c9a112a32fc65f0dca1d42a23c569288b1d9c230482f8aa213742b746dda55e1b7441754438df2133a69fc55d1a7d03be0778c7a98470ddc611544183ba1bfa85ec377217944ae2aa912aa0fb0de483e4cf3825e33ca649c53b1925261e2a18986a87f0e74000863707160a52a1ec035000920ae2ad882a9a0714ec681532d80de4cb21f8c3f1239e00b29bac1c326e950ee45c81df1159442e2aa910b0add50dea1b80b4a77b13c49de543987621ce2a1bc023027950d62b4919ca867341c88f4ceb875633aaa18c01b002202d2a17d289270d46768ce88b89fb3171c7ec542d91c61b5447d542b9b9e03cc71c54298036004405653e98bfe16aa6e9c04707f5315e2328c569b834fa470d4db99f8e36e46e08dd2a84f0ed43a854258b0a15c2a11c5550ead50862aa911ca83f15cc22c83cca83b114c6f6541b823604f2a06c1f92819506627c843ca82f490421c541584721c12a09c53b12d5473e24491cea82314e44af44a985de12a2a07c4291f95303e0e08c0e9fdb196c98f4fd9808e0ff2670c3b304323384916831a9f8f3f1c7ec841d1fd950360fe82909b83106c6e04fc7884610a47e3540ba46211aaa04c6370001501e2e891b4a80b0b5c1688a3ea80713b4545540189da29629ffc27304e2382a9fec5c707f94fee29c853715354fe637d8a82a7ef13742728ae2a45b0ecc91653f5876a4d043a845e38aaa178a9e9d13527a63ba29f9c54d08cd46de176839b05de46da9c9c379026e4e4a9efc1f927bd4fc683f80b4a7df029c01651cf85da473a24ac58f09294fb60f293eb89ba28da9f4cee901ea364a9f3cf1f1e4a1c7c77b51558a7614e455144a98dc64552251c4a90945318e1d98c62a7cb079445a53e38a7614dc55a53e189ba2a4264fc043193d4f7e0fd8244a7bb02d408753db9fbe3fdc2118dc4a7b30794518485183d621429ebc5cd07ed315e2e68c56a7ab0e3c1c28322809f04cc02752d387520eac529518d89e24632186c55725a6072a182c30d06094f4e6f680fb1b254f461cb838906454f3e23a837917851f9e82187e6a79b019c03491f8a79707b40f28952991f427c64783a299df0de46774ee1854a0a8477053c98b36163c37553c780d22f461078bd0a78b11cc1d59090a787221488f53c18aae15c43d681cca77f330c0e653bd89ba27729ddc6010d694ee61b3894498a7006c6294511a07a410c12d83b90a214ede2ae8159039d4ed6831930aa767169c2ca86f0a5ff077497f44cb899642ea963d2c711314ec697290a517e94ebe368874ca75b429439d53ab84d20e0a9d4c5d30dd9037e01b80dea74f019c0b75135a26a357c07e8da8a4eb004c93a53a5802600440704c4ba112312c29953a386f2085412250b98abe030485c539fa73e2af29d0c54b218d4b460dd8a38923b247444a45138a264b429cfc2db1f3d42f60b090bca73b078451c539ba0c62082950c55f0cee4a8282ad2890e550ac682a82b0a73305647c44b1b87722c6a57dc2a91ed5217e1d383a915f508960f9885f04494d961d5873aa47f16fc89c4513875e0a9e81e82a70a2649ea8a3c5fb228d32b62928cac9d3b163c9b2414d9d3a1ebc3f886fb05c20d840a650b98d0e4aea003c59b000d355691f930a992b0ee41158563108e35541a94b95a17218a48be4b93a15e420a591cb23172a2c943208bac96472c8c31e8c9496472e4c5914461876e11829cbc36d06e227f29cac67326fd4e4e27c81b6a7230edc1d1538f84560ddc259538d84260a4a9c5c5d10de1477630a91dca7130a3c31485cf0ccd4e1e37e84d90e514e16011801d01c54e0e2a4853308ba12ea5acc36d16b14e061798352a2a708ac1dc915286030b84180537f84564df61dc90b6a6f71d947945379877a167c2d2868f2591446616d91189c1f3e7c70780fb1ba14dde16d9036a6eb1cc417a83a2a6e7167c2d2868ea6e3008c00a80aea6df410c81e8510a6db4d8455b536b874e450a94ec55b25390a9e17082a6a6d31ff481e930b156d4d9e108824ea6cb164434c5363842202ac1494d0f8c02343a9b0c1511f114d761788354854f1bec153533389c21caa619cc330ff94bae32c8748a5c71ff494ad03d26151df63be83cca4e3186435d52678be216aa0aac4d902a92d661b38b58849708cc125523b845642828e6c0b9028e462e8c58530a3330b041bb918b872e211a8a1c36d079142f61788846856b0ad491d4f898e06) (ReplayFast.packedGroup 6 0x6fe5e5841d19cd068e61f8ca31a4e32e46358033031e03fc4a341279796108468d40fba2262f644b3407f9796108c680403180fe34040fc803101f6174c11e823f1a3e333c66640fb8e661cc41ec93e880ff2f2c018823f1a3e00c403f94750bfa03ec38f87230e3234e46648d5681f700c403f94750bfa08f464d8cda80ff108c2ee8059006208f40d1807f1962331466b8127042a083c07d82d5224103ee01b885710b2203c1ac884f00fa114407580fb01ea2fa48c18c1480ff068c018807f037e1c641d08d56837f016401887310e5e174c0938319088a48e43c1880f0dd6123c0df4445832a062461791010e32310a093c7310e5e4ea203fc1a319ea01fc0bc81a1032a06246748c39189e12c43e3407f834633d465984230bba0164093881b10321e2442c807f220621740198bed19da30e418c823a824f00c42118127189e51cc39885fd069e1c3a093c731107e049c67c41a3806208f40d143a18e62049a16ac69b1781068e39887110e3e049c66d40c58e620312018c0311945052e11d810e806300c45e540c58bf61c12018c0c5125221fc0a5906910aa068c21182d5197216bc3e8835900ae00c42ef87330e5e51bc305869b07421c4460084451a910e8643f814b20d221540d184230bbe182c34d8057018a0b5465c886f0b5e1f441ac8031074216c438485f506e651c411d8bfc8b631ccc3979011180a111614592a887431ccc347947b1aa10b5665c887f02961f441ac906910aa068c2118057006216bc16a887f018a0dcc657870922950b56691823b17e506fe2d98429240d068e43f80c503f224a40d183d70baa06fa14ec711202106fe399852f0742149c28f8d011a56451c8a541a3818a24a40a5906910aa21fca3781a30852339a0d1c5df0c161a6c02b8cb91a0221bc2d78d271626348a0a5c05710fe052c20b842319723d5c7ad8d271a02493c60f414b818a1cc4397892110fe16c465c82d510b20d640d180370296516c07f8c748347015c062887f0b6232e442c8359006221547ad8f570bbe08a419380f1053633c460c8bed0116068c8de8c4f00ce06fc6718df501d6481403e8033187106fe399947c834733c4399947719f1052e062887f0b6232e402b82d510b20d640188857101e2154a3780f1053a3d6c7ab85df04520c9c0f9835d0e221c7466083cf006e213c9038af52472516c36980ff0eda11140a5889b0ea9052e3d581bf0346052c3b842d5a8de015c7ad85df04520c9c078829b0b5e182c34d8cab0e22330401b83cf01e20b5414e80571eb6177c11481f328b61e0c1ac880f109e1fbc9034cc18e6233e48558cf099571a546a647ef8da6207422286270fdd24a6398872f124116c665c80571eb6349c43f947501e20a6c2ef805704520314398872f0bea24a42d880311a5e32ac2d78711195e330411d93a918013306398872f27523522657c5d50e661cbc18a820f1a923004232866e995721fc06285df00ae08a4a3a85f5125234bc42a913d28fd16c62ef87310e5e1e041ac913d10b2459434a869b0c161bf42d889211aad24a6a3a85f50bee1cc43978d110e223434490c315275116be35185ae90ff03141218d1e818b0934062860f10fd246637c8d5c90ff522469940c583f217246688bcb12321ccc39894750b56031468043698ac6438a062c3950736339c01b841d28f60d4c062839b072a0d4c1b4887f0c321bec494487fa91232ba1b4c32d0df23352062c39f072a330465585eb06d2186491482c11aa20a8c062867712410da630d892906d221fc6ae82a30d62354266acc8722c93346399873107b2499a08bc117035205ca667c71f1a5533262ea87310e5e523264dc72f0e22333c66b84ad2791246648c8cc528ea523c668860f1783522466f4919849a2f04a488cc9083a326c1cf839503f2172465889190c1e18442f682c119aa0a8c0628b3f8cee2cfa48cccb119361ccc1cf8731072a16aca4982c119aa0a8c06289190cee18644905493a4521ac466f54918e661cc40fc83d9291e33442e49266a91f1804126548d895a1baa91cc4292471522e37c8b3297af33f420e8bd692571be449554898e5e1d828e5c7312395521e25886eaa90b4f2c9ce8966a90721444e081dd1471520666f87191ab951fe3819164a8fb17dc34c4ccf8e321c5c667547b8e621c12a3cc58f0e0951de2fa8698a8eb1ccc39881f907ae17542d542258546187c11254738e3233e2a38cd47109a33b2062c2a3018951be2d985b119e944e6835800c935709cc89c41b9868606e24cfc63d1a0526764cf89ab0c8626724cfc6410c7e267a2fcc5ed0bf209221a4c3970691513e29d944ea8db139429b87f4a8d719e47a054698cba1adaa33c557223951960eb803aa8c70d9c1e45461806e16e41f4545f9ba240042108fea8f3f0194432403180621e7aa2ec03500f9516e02b807ca2cb17ac8b254598082430299ac55b266a43eaa12c5552849515e002901905fa3eea9a6c01d269951560548292a18343041f5528388064a0aa29c4f10ae54d861709360986730cc1e6545185b2497aa27c3ab0fea178c4218849110a201c669871507914ae61758375257145068a08cd2a89b0eac16c863f20f6497aa09c2d9078d50461e484590ae54d6637c8ffe85f3258417c8969282650449ac846112aa0b647cf535992c20be42b4876687e7)) (q (ReplayFast.packedGroup 6 0xf6400c83d7070e0e1487b835512563c647868d9b1daa3bfc730805901bd11161ec83d7087210ec27a85950b4e1bac22288b91982240e21d8cd7196522e62ce85a70aca1c14794901b0df2240a222c43b0032009c2228853071a1d84359810f11aa2f0405a4445805600840e0816f196622b422288b91272311a66bc4f5187e335a76cc85d1db23b843b38c3f0ec13b8677088ef07b60f641eb84390482090c7738ccf1e6d3b9e7cf80eb1e5237447be943d03d6251a770ced9087616542d384f50aca30fc1eec6eb07ba406276cc02b004205bc1ec83d7087209046bc8cb3082e03ac121810d1dbe00146c983db07b251743c090691db23c5c7ad8ee69db3008401391e315ed37ee05c8dfa9d3313147734e919136208c731c4dd0ad91e7637f84df0f3938ae2aa92e495f738ac57d8fa49c7f134c2b64dfb9dc23b626fac5550ae1370e42792b69b77442498e4d5781b2043223bc4771c35354637c90149a9b09dc1388f969a771a1c06092329a2b00c40028273197123561cf8d1490b302fc90642fb87b20f5c17d8bc88dbb06fc68045a3a14a447a234c53f0902049436e44358776075a1edd22911aa10d44778bc10cba0f5c1ed854508d24cdc31b85a30d5e311421d867311f622e496985630eb22254442873b0a7e238c27b8cb310b1335e2ca85a70dd650b480c48d5886a23bc21d88d510fe168c21a88ef087632cc27d8cd70075168e21a88ef0b46167493c869899830f7479c4c439f760f0c7cf48d5886a23bc21d85950b4e0f5c6608c43187e228c0f388ad11aa13dc27d942d0dd6238c46783e11fa5330621a88ef10fe10ea21ac673086a34ec4518cc103da3d026a4c4d50ad934ee2ce85a30d32043406c84350ce63304a1a8f409a73521c18d4cd7a4520f641eb8cd70d6234de7eb8feb083a374221ad229188a10d433988fb0a763d0269ac5b3008242fa21ac8fb0a7648a42aa83d907ae34d431b865d0d5e1ab445e8d110762233c39d8435111a134c95a4d3587b60f5c233846b1a6a02a40f688a29a6b14642d1859d266e1a64a1a885581b2215268dd3ad20a131be0008c6f18bd32ce65988b898df1a8c6374d179e0a5074790492b8df624aa68ac031052134461ec83d71fae3fac20d900a9a1b00c41cf838d052134267ff8fdf1eea21147594cfd9e223c7425f8e9299f706547264cf987562fd267accc3288124e60a7893899e30f641eb8ced9e0a3c4420d8f1e99d314ec1d5946699c714dc4714cd787b20f5c66b92c50836336e2118db699af0f641eb8fc515ea3f8266ac40308f1116622c83c88c0b14d43028cc0999f07ac4564cc98ada4a644214cc58a9212ea660c53911a922ce27884dd1165325e1dd8165244d1d2e1db865b0e9531162a68604987319e47764c1f8cb62faa43ec87d0e592fa637c879097af0e9c971914297ab1d9c9cf492785c20d8c40ac6fd1029248e1d592fc88eb11d45e14919875645121eec3dd123222b449181eb11dd248e2a3942c92330f5c787802b003204f447184991cc50f7648c908907ba248c4938c7690b3216427a88ce924f07042bf8c3887bb0f5c67d83dd096a34ec24888e292470f5c48c908919f60f6468a81c117aa31dc20e919d09f600ea48cc39b071a00c421d8923124e24640188c9707ae33f41ee8c450976307a48cc031192e06b466f82fd1231249e19181ad0639248e491848f005600641eb8cfd093204f4622492380620e341cd802b0032249c5f48923027a0c8a493c3d719fa00c464b80410b7a0f7425d892705ee2f5c20b92130e392f5e46783d91a2e0f5c5eb49278056006409d49198b3a169c3828919124d2fa60188c970056006417b82ff02823112427d1090ad918161ed83d70c0910ee21d8be9109d32ce0ee88ac99631be47934c3f8a8e1cbc1ed83dd187d32be37c8e3e8877167421d859507b20f5c21b861a987f070461f443b8876213a655ccb7214a11ca64dc7c71d2931ce1709398909f213c4674c4f9f1e3cfc13b8dfa9887228c0f088b8988309cc0064c3f8aca14ca481c8b303ba240a61cd43b11dd30be7e384210856109c7e44c058832107c6dd484f909e301260fc49905fe248a60cc4251b8530567838f13083a3652602cdc507b20f5c7e58b8b883a3f7a42ac3bd209511165c585a30b3a0f6443f8f1d1e221a3c79188551e4e12f42224c018cee3c8a5f6cb130b02233c2ca85a709ea50b46204b8b9e522c4c467873516262e2c635885317d30f641eb861908692f062a293449717233c29485950b4e1bbca1686eb18e5216642c83d91e36106443f8f2e96270f647888859135710746c9484f909e0f641eb89aa95eb10a490049ab9b6e24de20c8dbe909f109c42749318766083c69b908c83ef0bac1d992c283eb07d40fb838292530b4c87d4921a07a32da43fcc6918d6214c794486f877a075a42ec3d907ae4d7a42cc3d71e0921562ce85a70e09214e2bc85772111213e1ec83d708423f1241fc49907d5182e2c785990cd516d62da860a80f7015403d481b8dd24ae23f7d2ad0e111f1e3e38e9109823c623e3c4bf097a3a623d5c5bb13551e262a1857a8e4718a48be86668e3b01041f4471999be1c8c6a2470f9a12354425e8d348da7015c5de45fd80ce45ba2eac4f103d6513a2d8c73322d116be39885fd10a5111649b867712610b5634386791715) (q (ReplayFast.packedGroup 6 0x2d861de8f508dcb098c3724b49829e137c1864b3f877a03640e94b398c8624ba59bd04522492c4e1d3944896130b2c1e34aff8aca0a6406a81d4939730d43d690309273137c2b743dd89aa0f72497c3ab20f60f2a456c25b115924b612d90d7115b0afc84d88ad051d24ae2b28f510032075a48bc3710756077467a4915876a1d32489d0432249243636b836d2281240e0a792088f4b00d402b912f04510a0e1418289074518a60458043003105162fa90c70c520512174c06b081d057631485f70b55045608a832905d21e940ae48fb8a6e15ba460c1dd118123d62a2857e91df05840b388b891d3011c62b83ff0ba21d42471c62b011e113a00cc01920990fc600c83f091bb006463148d580324fd2325c0190c95233e00c8c8e90cb006464f416b803205aa14cc0190531215e00c8ca0909b0064652483d8032272a38ec019261d19a600c8be68ccf006486c46478032191a324c0190c91177e00c93408bb700647c045d9803245b22e5c01922bd16d600c9122828b00640a245ab803216aa016c019005916c62cc844e8b5f16bc6c884191b1d16be21384211e0501fe03f8c6b19720f0c66643959242220a16ad0a5175d06fe00c93df23b9049e30a876081e30d9497f40c58b861acc33440838e621cbc2e8948c80ff32e404180c51a6600c409381bf01e2001468f807f05aa215c876883d006a2f2a16acd231a021a8c2ee85b481e306fc07887330e5e173441286690cde1abc68f801905aa1a6c018873100fe243458486490492175c11785b515da215c34390ed24862ff20dfc031037e2094002827117e5049e0628126837f34546914127a3860e52078c031073e0e34147882511a9020e0628d1f024e34cc01887330e5e001467380410b82020c69385d90d4203c40df884d1a6a215c228880f21da19bc38e820b0b96123c5c68d2a837f06fc67340f180620014673804104ce20f48768857037e2132041cce700620014399872f0d5e2f2c214808304ce19b45ca92cf08a20a6c6958aff101641a407885ae810710a43578031000a0104399872f010620f422887bd0e46199c834829b0b9603c469585af8e2216ba1cac0310491049e6738d23072a049c2ed85df0b5f34bc2d78ca2872b031468f4127824e06fe2148bca824f00c400286a30b720104139921a818b09046998733073e0e5409381bf01890e6e1398864837f17c492786b1176903160628031073e0e3429383950a3e1cbc47182c1052232e46938031000a328c691827305461a7c5798909037d03161cf8395018a0b0465c839b072a12941ad82d51946233c2d88d2e919f129462a45b183e216c46934675806a22022d8c5e900c20ccc11487d3054624544898cd10dee16b430a858d0cea2cda16ac031000906fe30a8cd0834709cc5de41279a66049c00c8d0100621ccc1cf8731071a0e5416a86b10d66183c30a82c1052216ac5e581a3125a243448b868711d232fa0d1c1bf0c46068a16acd010b620b540df862303462f2a16ac39f072a0b0416a8d26824f34cc39988dd1a66233c680872f073e0e5416081270ec11c3e38786870cee2d22387cb410cf22e7216ac2d5167e2ce2093c0190e661cc43078615024e16ac497892d122e1a1c38748e9806232441398d4691c71acc8e348dd8d6245a2467c7310e3f17bc382471999be1c648e58d5d0e2a1c6c6ac88dd1a791c6666f80310e620e34397839b1a8a1c6438f94811a7a356438390b30b1e233a46ec0310e620e34397839b0b8a34e419748cfa32e12c418d48c7971a2d845b248c186d633d23dac019052a0a4404587b4917b00641dc825b05d63d7c67281c5287e41fc01693cd1bd51b7636e8a4e9173006405093ee916722cc7478d8d02fa3962459d1331ad605ec6be48ad8032173c4e540038032000c00448a3802a46c243fcb6917ae2e4242ec6c327010cf60db833d0361214e9ec8a9e9057293c3208abc8dbb0794513460586fa0f222d3ccb7207e44922cec3a721bd16562628f128b0b0b5c92f4477877605941ba922688770b649da43d98df2095a00cc0190b3a0f642d388cf11ba1c1447483db88061be47f4401991d2217421d88ef0aaa237400c88f5215a19dc44d882308ee13e447783db0ece137480e4477887623bc6718d4911c510ee21d8018888b0364993443b89f610ea1eec6f90ab614dc2c2856c878b1b5429f882a80330f14477843b003221fc0f388ac878b22cc6678019115a0dc41e288f505b6507a1e2c3db289e23ec1ee8841109240f440392b7079a0f1446382d1117a4dfc46043dd8c0a1fd21ebcf2308ee3c4200cc01911450bee06c83bd21ad037e1d3836b0791009e1de927680430eac43940198042233c2ce80210b2a006430d8cf1004e23bc06f80190b3a00842ca861b0ec23442013c0270042233a00cc021119e00644778027999e2c4a00cc02108760064467802705f6214a013c3d907ae1b7200cc019004e043c1ee8c451f7a02d21eec5950b4e2fb465985650afe150c1ee40df987e32ca010c02111de333c010885d00571d9c79440219db2167401580210b4e10ec222872f187e05bc38280df10a60e641c98cb306aa24ac79340df888a3b642a3859d0b4e10ec382802b004230fc0b783d907ae10e427a8417003204f448180df0e9a4ecc793892b06ae0bac11f831a81bf16742d387050b2a) (ReplayFast.packedGroup 6 0x2fb61cc91b695f707949e0493383ca2baa48fc36720cd0c160188304923707b49ce491386f23992426c39f10992446276859c9213413c42047df8a0e142c23e87df10520dfc608445988b215ba482c913108123fe1788161232123f61db8665256109de45d88df03fb09dc1db8d0903f909de1db827683ff02a486841fd83fa07fc07088f78e5e4e42478c4f7233d21c643888de91a323dc1e447078d0e3cda349c3a9117519d627d917881c31a4c46883c301c20e4c1c288710e5e169400b802903fe07e401293df0e0e32cc1dd87671222151c2b28c9f281a113c39f867506f60c8c09e840d0f111c1e9ef88a506ee0de438388c5118631cc47247078b4a167c34785a90e0e241447e88ff0df619dc80a48d1a7be0d741c288d11a725032468c8bb07524ed447246758aca19d42bd46938d2616942cf887119661a4445f8d4711e20b4c77646938b4a167c0fd868f0d260b0c05c88f111b2410445a48a19bf637da349c01f004a03a42d2859f0d1e351233ac59f0b2e07ec0fc84fb18a9038633a8ef303f63b8c43885a50b3e038465986911e6e0a8c48440e18cea16942cf801f004a038434980e91a89038633a80e10772337a33ac0e110e219d465988a48ceb16942cf869311e222fc46c82d30cf63e92070c67510e20e1407088d1123632cc2d2859f0d223e942d483bb0e0e3ea40fd8f6b03f23d146d6803511023a940e888a09237165c2d48c910a8e1d349ef8379197d19d6070887111a2167c2cb81fb03f24f7c1bb82490c3619d46598c91121f13ec2c046758cea0432450c1fb15f6242233ac5a50b3e1a4c00f85a9004a03a40e887070cea242416988a09213247c33b891a8ceb07ec0fc8f671efe37747638675204d23460bc85a50b3e07ec0fc8ee31dae3bcc6ce8035128e3cdc08682bd0d25229645a81dd11552286343893290e30384450469786ce4ed2268c2d30d2e414a13bc65b2819038607080eb0e5e07f40ff890904ee22945fe84d103820ef41d183a511e240dc46c44d1921e0384484827711e222d42ab84d111a2307c5f6887091a3025c0fe81f918b6234260fc3a9193e22ea268c0eb01c2242413b88a5116a134446c4bfd81c2242413b85a50b3e1a446a387671e6d243e07088ea921307b4475427781d6005c0fc802504ee0a5c056890911a22ff2484c27703f20a5c0758017004a02b432c8ded03f2328a14bc3b7183d09de0758017004a357413b88d9018222fa13bc29701d6007c012827711a2038c6f14277852e03ac2d2859f003e07e4012865901c6387470a8de304ee1a644849223121d0a5e0fe81f9076e196c14b4df79c2e387c1518e189ab30c5c1bd4795876a1e52635c3b5181d229600b802518d635644524deb87720d6a6dad0330fc5366e4618bd711c931162b2857e81c331143ae8d9b0a8e03ac00f80250afe15940704c6b83fa07e44528c5b876e0a3a622cc5b188a22d447888d917da410262dcd9b01d61cbc0fe81ff038231ac62d83a303a203ba62dc0eb0aca00941c2937918b5366e0758017004a35760568d59993e02ba6a4c6092609351e45f867911e1351647888bf116a419446c4d3d8a8e45e269cc63711e21aa446c4d35a59a1ff2699d03d28453426a04940c93070dcc4c14cf583f607f44889373058132862b281d691bf07ec0fc88df11560dc4472930b09c61be444b87790e56180412448f78ffa410c81e8ce291bf3424462836711be167c2d4870b11ca1bf47e18cf519421d8a46fc8f71a1223141b388e50dfa34ac46f8ca111d614ec26e890d06f2230a695c53f0daa13648a04ca19a12231447286fd0b3e16a43858597003e00a427b8d2f02ee22d40ac8d2b026e1bb44618ca11d9134be27b854322f134ae00f8029038e05dc0d84d27a60211ca68ac53b03ca34461d5836d212242ea684c37727bd34060f2853b19e243144174cf5918a239446f88f70b3e165c2d486eb0e160d9c37e86d51f8133c629d8cd299c7388496b905099bf22ac45a861d1189335e45d88ab117e0b2c3f187fd207a32dc46c4cd189ca23ea667c885266133362ab84f1198714ec2b742a985520a947b44cb383f607f41de8cb2998340f42aa87588663094c33c833098ab186c12448a7a132450a452cc55114a0b6445349119222242416c891e92230b2c1698910997f1bc427b858095f719cc57d82a50546389265ec4a108c532e665c827704ea3d0a65ccdf704e637fa659c0d9057d32967a58f8304e2380a651cbf31175038607080ee99431b5c47b4c9f8cca0edca064c91a7ca23aa0c9c1911ac505d60ba8193033a067c6b5417582ea36c40c88d7082eb05d40c78e70991f323c6488183031e3932648cc8f1ae205ec6c14c8f832606740c38d62982b066c0c18ea88b5f16bc60a4c6b8aca007c012910503ae0ef40714c4581d6311445a4c678a8a46e2631c1471f11315616b82db122131266b78e79083a39da468c8bb01322342622c1e1114130fe1c18c4897fb22ec16b8de897e72fcc76882711dd52fce13b82751d952fb645a80bf11b12f9e1c2835097170844122499d8be23b3a4c2cfcb1a122e2c6e24983845643f24bfc99d12fe260c31e8984979730146da4bc1858a4b2442b4bb5803600440574b9d82b20d8c37e9076972b330c0e54aff8036004457f4b8d88063fba47ac56511e92d961688cbd18cd)))) (q (q (ReplayFast.packedGroup 6 0xb2675c0d525d123b6368909487a31be41e843cf879e23b264cc765273d0f461b78728879f0f3c1e888e6926b1ba484a490799d62252480c04720d923e62a2917891c346ac207858f00220fea1e8c4e107a123362a388e0879f0f3c46648e18eba15f23f4c3270b490f4e1b887e3193247ba1e7c7e9079e238447c893512020f4c96e8906926b0f3c4708d3d11f1169638485a491c3134c1eac8e707a30f541e888e0916f1be4932930a879f0f541e888b709a613d41e7893511c31be4985855b24c90f3e26983ce87a742b441383d2916f23842a19179116d33d616883c691c3239c47084d9079d337e1b393c4997f1e3465f4cd7875633261b888f3a5c60f2245bc7e9116d0f4e2af83d107a619dc23c48db839211fa458c67724651fa645885810fd21d742b183d107a6236c47986a50cee4a9265fc8952615328e1d583c891a70b6c2a0863d125d1c6e82187b30ffa226c1e4871b0ead1fa62b188f9194622c43f485350a8214fc2bd8523197e234c31b913f110640f418188e691a714944708c3d11a532fe36888d3252e23823f4c1bb07aa0f4c3f4878d110622546698713175d32ce05c810c994732cc4734c91889a191a1e7c3cf07aa1b5429f914908e5249665189249163134c27d8c91116232ce2ae83d507a21be465184c69923239c269855d1922328e4198897060532461ea83d1029e13225a2cb45018202f45704b45968a02fc5674c8586661e9262fc4f1283d30fe12983a9187d312e12d838705e20a4484d804500592bfe1dc822b058223441cb835d192924b666f8a2a8f5b1eb4955492b917e142c69d49258a12141c37c84c691df1a1c91948eb8a8e1d42472d3ff1921237e2b2816b03ad23661d4941291ab14ec94d92b6918b0eaca27853b07921c6c390928d2845230e0b29327035e034406a8646917f1a1c7a048bd8a7237d245dc3a928410b261c782c89173201441185550a7615c245ac0d9058522be8568677214d22ae150805d0445005e00b892c914b005c6424871802e32fa314c0170c51219600b8afe90af005c4774145802e05123dac01712551e5600b88bc8e93005c3da4747802e22e200cc01700310fc600b83f08e83005c46a471d802e312a349c01710c905ae00b816a8533005c14c4669802e215a333c0170e39192600b86688c8f005c33345df802e191a2edc0170c9116d600b85de8b57005c2ed45a9802e16d22cbc0170b5500b600b802c88cf01848b542778e8e1d320fecc3d0a5643520fdc51903ad07e62a692ea81c313dc96e4029807a34e2012c53b09da154c664401f8c32092200bc1fb10e2005c46f88eb03fa1a4c455837107921ff481e801f0d2622ac1b883c90ffa40f42aa875919ae19cc964401f83fa4adc66b83b91189005e00b802903f2009446f872f03fa007c05a827701c233d47658c5f1de6427c3a083b51dde04ec72b82ff124a204c45742778a8e165c2d4875d23464b7432c8d410a4a1d243ca8466803f237c13b801f001207f439781f901c2427c67a8ef31bd21d14651487183f621c213bc75d04ed21c69ef83791b3509de0fe801703f200947798ed704ee09c41398def1e6a196405a45a58dfa3c9a2cfc4f70f1107ee46f887103f607e42cf88b5114a351c1228379118a0d74461810d05c2239405c92ec8b3f07f445d8871196622fc1658871196622fc2d2859f0b52236434c870511ca1a1c6a6c6f91f45351e0fd81f926362292684c56523452cde1658253166d248649087fc966f32dc343905693532cdc87d47a38c7e1e8a3efc67b01961f7c57d486ba24e411481547a38a7621aa3c9c0cb0927094c15744718a7640c2217c6fb1e4d1046563847286574a34181421384262faa0aec6f92616138c82a40878432192a01fc5c90be208fc121815d1b263b7c77b8ee91e4a00fc18c87c108223c1404383cf006e10c425284b120de3a4c378867113520cac35e86c30cb6386c7938f21249e17a42dc82251e4510462178f4e807f3ba41218ef7047e3b7c6c98e5b007e00cc0ca90f100d601bc70d8e930f46498201fce5b1e0a00fc11f824302ba364c76f8ef71dd23c940438431094a3a4c4d484711c35057611f82431b263b7c77b8ee902ba129474984931e0a00dc4d48e1b00d6104438a8f2689271294749862321e2396c03580331352386a0aecd93047e3b7c02b8ee904863bdc78e81a11a123c14878806b00de386c6e0810d1d2606d4150832b1282462c4a240878b9207e47828f1d047e090c6c98edf1dee3ba421380370f261e0c3c0880f20d219148b38f231e4e1b0c0ae8f210b725184249848f1cb60c64378400f80b6021c0074235808a08d26a2c5a10cd511be23780f524ae1f4216ec7ab04e60b7269cc113025134a62578c569a13109c79d4ce1802a00440b9433b86860cec0904cdf947a4abc51a4c85813e176c3338c84997f070c2ed943e993f096c298492d8772096c15f82370e5e0edc49685db038634a2496c3b70e5e0ee412d943f21fe24b264ece7102fa36c2648cd4d1bf9316e2ad9442850700c414148c1874e230262ac55525a920fe01f883e980b10846024937884e24da1a4c38f06910d861b0936090370ed440d465f8a9a197a610c563039d21361c8884c91c7117c47146518ca230825ddc0311775307e8f28c9c88f7156423d4c118ab64a1a5fec13319c1) (ReplayFast.packedGroup 6 0x426a225c3a7089615c25cdc2f111ed2e1e1ca92ae970b032c72c4b719b7632da57cc7770b1921ee37d887b256d2b56276856c85631a1c1588cb694474424a2948038b263512275c6490581081651186771429076e8c684eb1441055e8c68f1c81e325940ed880301ba08142a38565234208144b281db15aa4ab4078856519a2055c5998ab915062be4553415799a22ae45268aa702ae2a72078c2050aca076c06e89651f7a2b549568ab915062a9c16d80f116662be66a48a9081e32ae454e84431a7a22c40788a6095ab079c4df42c58c921ada0edc0dd040a0b140ed8ad50a8e3ef432c875d12ca15fc692942922de370256ac0dd040a151c162875d1889076e102896501ba0b147de81db01661d746f748bd847237aa162cab912ca0b1455386771e190b164b2820505b62a9c45e891f0589283627386db0e5922f66da8eee8eeb139c36d860910f90b8e11b90a0858b2a0c95689be840b081455b41bd837a0b8c61f420592ca07b43ba8205058a259478980dd0cb2293492f8805104651b45578c5f0ae626fc26984ed152207f665d8c3d03fa50a4648484ba31a386a3bac20501ba0b144b2884b0ca22a9c51b8f0d017e19cc3ba8bcc8ca3425414b85d304b607041de88f70fca1b1c32486510b2d1dd656a915327f10b164b282c51e362e12162c8bd040a03744b283b70cb63c6c6fa8f41108219cc8218775052e096c84d804522ea0b141de8ee08eeb3c6c5068ec70aaa15c4a10884110921dd481e880728460f3437a93f906ba325a56ad37f15a9283678d8f36917b28344b288bd1082212481e880728461bd45b88b8705ae277443080df0772260c57c4b71a4be0f341b889dc941b081406e8965076e196c78d8df51e8221043399043207a508c506829704b6426c0229175058a4fe41dd8ee0941b26fc7638c5e917b22f42b984f1141908164b28f0f12ca08145d582db048e2dc41d38b9a840b25940f68ab901ba259416d82051e5e2932102d44504091dd61d38a72840b3c6c6fd8aa68407080c10287749e6f298451b80bd15f53cbe1d49037154d3c6e29c8a9c973740dc5cd4ecb8cc2193c2cb481d8cf64aea06ecabb103a259406e8f129b870ee49904cd185ae33425c3c2d71d9511c637d8b8681bb25946e180dd08e2200e0f08a3688e328dc8a985631bba2a0a06ec471103a259406e92ad0fde200c07f93f91b9d200e06e84710fde4ab44014dc392ca3b1c40e48798aaa370a1a5c34b0d9621e2238c81d12ca3b1c2388f1385ae2932238cf0f156e14ec553855308e23d044208673207a4dfc9fc87569e1f07b455b4ecb85a22bc2763c2d114c1334616d8b1e984b45c444b481d903a2aea609cbb522dd2cce27d8f84903b037440e896518262a9c51b855f017e078459981cc98270eac9568a83154e0d9c831927c9667411487d4b0d8c2a4d3a40ecab712ca07b487d81ed1d8d0fbe1f7846a8fef1fdc8cd47758eea207248cc8d51665218637d8b00909729844958aa690074fe479347998df6522a1e9c3b10aaa33420edca9d01322932081c63d0c7e2c32078c0b916c1037655d89bf184a21844b281e701ba03c416b925f0ffa410c77040f183ce0eac0788f0f0ffa410c76540dd9232304c612886112ca079c1d58565077a293416b8f130ffa1ffc401903d110a1e64553884b123e4a4c5418aaf01ba13d4548810303b60f4a06ec3ab25262abc0f38f17017203740818a911e330fb48f44f178ce644da789c2d703ce1f8a609cc2518253c3e0f390fb01be0b5c57c8de315893b2e7658ac481e32c040788ac4982725940f38c129e1b3b8481f884b90962a9a783c55f21393bfe81e8eefa15a2a9a776c73121fd3b9e8568adc9dc328dc61a8aa69db3083c81c4c2590c225940f383ab154e157c1b88ddd213a4e54541492192423092430ced914c11fde43087f69db325940f38c250ffa40f470eccb7154d040e03b8102879f38741fe400f879e003a112c3cf04491fde1e787f6903b0f3c40e4681879e1a022c6c3cf0b191db61e7876c8eeb0f3c3ba4771879e1dc2609ca9d1826293276ac0b9028e4412768d0cd02dd3b2e61a8b1497831824395421ba24e2a0a055c3bd038219741d9825b0436487c6388d0d015619246728bc089370ecc5fd820f027245ea1efc3df0935246648c8ab69d930b6c6d64ea58a7222ea48cc9bf1576259488989191d493b1e29d8ec6923314ec7648a61154e11c47a088490ce6201c48c937f15053b261d5853b05a25082763c805104640c45534ea58a762e1652688bb85ae22ea217c42f170934f669e90b89ce3154c50a47a387621e8a56ac6fb15a9351e3438d469ccb15048a04e618776237c0458f509897199c6254e598d0e4a8a726d293214a4ada712c55508864494065868720bd387600a848c9c3713fc7974e1985a640d49724c5f86e2317a70bc37108b138561d48cb7059640d245cc8b91251334694990c519a1380e169911c9bff1a7c7a04dfb8cee3d023efc2d30fbd37de82187218ffa210444183c919861c846784de385d60dcc64a4ddd875649ec81994629b6321044cb442f8e1210ba6d6c8b921f5366e304902c9abb17441fb46138c261aea473c26102d51c4e69c904a87ab1c4c39c43cf879e0f5426e88e69a8f094c82c4d3d8ef6226465b479ba23e0b2c3cd4d3b8532074a69cc0d501a2)) (q (ReplayFast.packedGroup 6 0xdec4f98ee51dfa1a8c77d4a1184b60ee45cd4a0f9b7230bc5e545f78bee470c1614a0186ce280a4efc6950cf23e924a0c2d313de25024e6c93b013226ba4a4c6791f8d24be4dd80b9254523161658b38911f25244e189c5111e0eac8bd88c4911f26e41d585410c7a2fd4a26892f1106223c169903d100e42b44e689ad21f6454c4d849cd93d649e406c8c9f13bd25264e68a01141e284450983ab22fa23164628948a2fb0eac93c89e91c32157c5054a019402270c4e2917b91a624ea500c9c5138627342a0863d140145c6510927913d928064e09279125e0b4c4d849cd939a26b44da89c5138615041d58d07213d27365098a01139a45b62b18ddc98c314ec9b241db83d6318487881db1542137c54c86f92756428a8b5c67722cb1be43a9516382e246923c8c6fd0f2144be410815122c5448e44b8833210d43c60ed81eb21e23c6c8aa93fb225e3fb48918371183a3152897c1eb17ae29b2878c1eb03b644bc54e4c6183b62a72626c043286d30260a88703210d24e62a8893897bb2f746264b1586e647e2473c2d314a121861d98c0e909715a4425481994e6049455747f584c243ca0edc1eb0a72076c075916901e1076e0f58539225e076a17dc39707120c7a10dc8e7181d076e0ed821b03d614e487881eb0a7230240f58861277a178a10dd165043613c40f585390bc61bd44c18a60843707ac29c88bf21e207ac8338b1483b745940f5853922d61fd4897853912ca076c2aa81eb0a722ae44cb8f4128d621043398a6120860bec10d8a3683b707ac2b48fed03b64fe42f147f5a2d645940f58539225e259429c88190a7213c40f587f522162104339903d18c24dfc5304c619c562ae240cc1eb0ad23fb432d81db0bc61bd440c45218e5e3d7c3ca852118c120661078373222a20643b580a5016e489a8b5d16b0a7207ac89750f1900a208c878516b8aaa07ac8598abaa2d31be4a12516583d614e48979164a2cf37ec5375165a2ca29ca897c4df225d1f063e0824ea2cb07ac29c83a7220107ee05b81faa2c71c0c97a515f8e06178a8aec84f1041452e1a38cb0a29314e43f98aa6a28f1ae435a865b0ec5450e3848cb0a25f1be42f148c5a6ee282a1eac3ab0aaa513c46287210ffe40f444283d52845449e69a9462a2470ea452351218dea19cc91d511d999e210a884d0d70b560edc85888ac92fb0ea41d3897c842b085412751038b5615c2880c5551c2d43fe3519010a1f751444d750f78d1a4a7a879c3b922c51836346860ca1e313c43fa409b81a6035c016400f8136003a7f7c0311fdd423e1d58a3c8ff70ea451344578a72208c3fd8456839f423c0e74f79a6aa4ada79dcb711375389e2a9904c8ea7155442787529c471904939486b8b56043a154c86b0552389c1518e229c6b3ba479182a31dbd2c1e6c58e5702fa3a322ecc63d0c822c1a10ec5ab1d960a54149825f0bb208742cb46cf8b6a1b3a565c553132d272e33b8aca90d73e647bc82a11c69078e0f189ca8fbf07943ef479383ba21aa167c2cf0f252f760758bdc82eb05d479d50e387664b7a249c2cf0925317e0f58c5e91bf0eec46f4ccd875246ba234c4db08d1077e0ef8ccca1bf07ac06f50d983c230d22b8c3b70ae1260e1dc8982907f16f441f42258bca08925a4c1df169104a601e812896cb07845b2479587661e5286ac0b920b143467f68a6ca19b0edc32d8750a18b029408750b38a7642ca85cc53b217142fe0658aeaa1730eac22c4cb58c6e32d2859c3ab1c2f13c470b50a789e2442a852c3b50b6a1d3284fc63d26c9426629c8a5aa12314e4518508984ba097c227507f8df6509283dc2cb13c141de2788371282141ae5118cb698130ea460450678596497a832d0ad14c922fe29c88bea0670d9c95b903316130ea4584479b87561e6a82fc8072619415e2d5908ca0ab16ac085504d8d0e213c3ac49a5a5b215ca4c4c9a50cf226224f2c36713c92f7616d8bdd05ae2bca7f7c25b1fdd3f260008fc9287d41164ab85a712c140fe29c946aa05b01540be8be4921743bc4858290990b17a4642502b8aa64aea147c5d9051d407630a8596a01b1c4480c5005a0d61eaa7f7c2371896000c1d147438e86193c9364fc98c6e43ca625c2f30472312a7e3c67713d53eee0c48eb28f9b14643e64f8f872e04842ec4e3781ea38da7c1c6a11e453e06011813a9eff03946e04f67a4aa09327abc13f09553d3634f8ffa9e9710dc21e80470c2e0ffa6fac24d1bea09127a2c5d90e913d0e2138bbe9e7f08446134f3ba35235946c681991b293cde2c78f4c8d3b1a7479b90030d42403279bc69f0d464012797c0bd0182273a2e7c2950b9e0a3a605c42b084a36da482c9052061183630686b897ef146c5fb48198766302a205c81908153c4e2728ab4805715a40154f0f85a22992786c54d0e813bbe2728aa49a671bd469988409dc341149b54ec7a6d629ba70dc3bd216d37d62e4861a9bdf15a49bd4c9186f627cc78040a39922028c016405f80be258a665c379199537ae21e84370b8e0ffa6dac5e90b8232126a4c9f306f63bda4f7c2d105b627ba6a2c62f1a0b024c2274cdb85b60b4456749f386ce0dc41b689f299a3210468288488c6b18d42cb4cbb85d60d6a648cc910059325e37a925095eb4b1457a8cdb1f8932462ec915c91930de410788c8988b198437845718cb6) (q (ReplayFast.packedGroup 6 0x1594377878909a615041d592790df24c2c4868895112e226444287790ef61cec39c86370da2180c1ca89eb13ca279c3958d0f17710e562b286ef0c4e1a1c5dc839513e9189e4fb820f1db22fec3b5825d02721ed2301c565077633ac0eb816910d516ce2b286ef24f227c45128a09261622643bd8a190d0e2ee223ac9c10192073c17387d108ea45c450d8cab142911d62a083ab2616225444284730e761ce485d86370da227e41cac20f1db2043c5fd876b04ba02943da42e79f7a27142a083ab05ce26c412d89bf26162254442873b217618dc76c89b285cf3ef44e28541075626fc9858895113622143d9873b0e7242ec31b86d1136611d41b989b5135a26ec06593b6839f03244e0803f039e49e44d881cf1a1226ec4e289af072a447a13ec64305ce447a0e7c9af075226ec2d989c5223e220c821903d04fa157c93e89b10eb21d5c4da86730dea0ee41159137058202e40e789ac8b6726ec221875d23464b742a785b31362180c27a803b0bee3fac20189be8c0726b40dd89bd197e26fa2d9c25305960e043438895113241643eb877b0196274c5dc803b24e232d408741cf872e073a2b0c1bb0f1d115612982cb0ac6304a1c0ccb7066f47dc3ab42e7981a222a13ec9ad135e06ec2b1864304a60b2c3cd911f1336220c4459043207a1f6c04087d906061d5c13e86f7012e042c05c8c210556018408a40c9937200fc4e08c6f0192270c1738381066e0ef44d84337866e19dc4dd438185ce0b4c33c82af066e0eec4a28d3d14050cde4978f50855f0d9c830889d100e22643ee88970fe21bec986837f06fa0abc76a83368193270c63789c1007e0b9c93c81c70ac226c434a85b301d619e41698381137607bc4da84551132110c98287b70abe03243bd86090c0644f420484788b671c244d882d30cf235322b0d27907763d4405c8455936226ec33c92a285cf45644e182e713720eac5fa8883207a0e0685689ba85cf27144dc8b031362096c4d688a91376158422190ad0cee48cc44a88971132227405c81c9103e1fc43bd8807002e11e44da83670df60cdc19c880907020df417382210bd626cc1e382bf0ee61f2c107908d0ed6025c31b8455115e189c2d98680960719e44d68b0313750c761b9831c98df26e463789c2997f14f44624c6f935e0b6432086a9137530e6169907a983b19e4581c4431605304e34380cb20b1223e1d3836d111d30061c88ed8977315642218cd491bb19fc57c474b8e96070432d872f244a48b43708ed90722237430786ba9607032c919488fa0be22720ecc9b50e0626fa0b6c6f9137d00fe4e0803f02da076444789b892a3150c25c488f8fa2223c12d937f0a6219cc49747d19f7a2712302c5630df60d9c5e687570172225c44e82c30fe2201c1108605066907664dc81d9138200fc0b687d1135a043c0528e61119726d43f489be911f26ec44789b48fa33ef44e285410ac6377468883ab136226cc4da88cb06e60bac67b873882db270401f87d1137205b44d7488f8abe37720b6c16d111e2544509d30b01e1254644a889d110a201c88f925f05ae25420b6c75d111e05b2505c6e10bbd27a6971925e93b70944879488f9372223c4d745f78bee46aa49fd3d7220e1aea447d279127e27142a0864326ca220c4d69043207a223c671822b136924fe2a3893f13b60ed43a690c70dce1b8432485df13c7183c35c49db936626ae5eb89be927f0ea493c875d138a150488f89ad1a0e34444da8de3136523162408cbe8fa31f444ed89e91c2a282a3e8c7d11189242e15387fc8fa326c43e889ae918b270401f88c51a12278c4f88e15143123164d689b10b4e26ea447c3a928651f462a088c48d4330743ab403f807e2702102c2eb064500fe01f82051385173e16c89ae840b08144dd440b85b20b6c49f4205999a26ba0b6c9cd160500fe4e1803f02d907664d889bb1a7a24ea0b6c695180227ac1698c3880f70884922403f9386223c794840b00f6076412d83b70e5e18447e4803f0aca1f4201fc40b00f6076430884170a8e096c01f864f0d1e4dfc0b887091a923c9c8468205176a105201fc3b717d600fc0b641d984b6151c7e485cf0aca07641de86ef11ee075c3508bb10e7e4f9a350cfc916720edc3a88beb2136083c10886f1015e023c89645cf876e173c78f8ee90e7e1a847928f230e222ee479347d196c20ef406d88f70fa21d0c3668eca82db0edc3a88beb21361f4411f8243041e2ed49b883b913e605b48758e8f1dea3b6c4228f268e2f3c9c7958f2d0e2e3cc22e7c25b17d6426c1078c13142501ee205927900f6173a102ce931e223c8c262820480f703ac20b8bdb021a043c438899d0b56284438481711e4e364c6a48e931e22083ca1e807a8b9f102c2a389ab09ea096c2e78c6f17b6242c21c49ab98de2f6c21e890b821e4d442d5824d18fa28441bd47d184b62fac84d8045047e45d415f42b984b608b415c93750b5519861db86610b8a1d422e7c3b7245623a42e7440b84ce242c4db8ee9128203ac3048f1f135617cc2f885d70bde17b476f8f111e4e3c8c71a8065044e2ef43e888af0df2102a772cfcd1fee109c6e349ab876e186c837866111d5242e1db825b121626dc78286091e3e2ce430d85f113552ce61db8b38935726ac7884bcb864a04325cdc4890a012ce633082128bef0ba42fb4a138a62) (ReplayFast.packedGroup 6 0x5360a68a388fb729d43ed8a8505c2331c9b689c090d30eb44858b0890ab19643eb47db8fb621546ab948290ab3a6c3ed822b272e215445a86732256427242ac7db272e20f23acc0970eb22fca41ec22b1d36234451c47dba72e1f523ebc747162d124e1dd8ceb0926074a3eace9b14c6293c55b87bb85964ed23acc04d08d5124e0b484928d4f029c087464d89c24a120b1c0d902c62cfa2eec4e313f50cc627c8c8c84f718745424145957a293c0a282d91d362aa4856889d100e092e1b883c6828b0b6474d833904f6051406c8b3f04960cc40b1c16302be124e3a3810488770ed491e433185b228145108cc72735092e59f814710aa153c06c8e9b264e288450b90ad112e22744198807078e287406c93270f75051658182d91d36051456f90ad113a201c65383c6828b2c0c13d83390a9a0b6474d83b915be42b444e8807078e0d743c78ad1049642c48578767076a0514863883d21f9092e581827b13aa0ce456f8677215a2264436889d100e1e3c56888950fae0ed439787670496354c4ed427b84f63a6c66c82d9078e1ff481e85dd207a0b6419890ad170509ee74d89c104f64c9c675816501a210ec1ba8906887741c42a79327017210ec249864d25ca2d1a249c899113a1f74403878f09262cb2326c36d164510ee16c83c70ffa1f6c21d8493168d09ee4e08b0306722b3433c82530eb22b4449787d510d2092e1ba83b50a9a0b643b390c70c6e1934353827b214a1804100824a8eb32b3474d892f0ffa1d6250ec76710763d2450e4b4d89f23c62592c4e1178127a616c89e89647453c5964b1788d611b41fa844d00592c0e19c8b1705b23a6c55b8b23076a15343b390c70e9a4ed432685b506ba336411c8b0313052c8e55b82d9162629d258bc8af14c52c0e2f7824c95d3072c82187fd28a11eee1b689fc8db3094c8338c0704f517768568b4286370b1c12e864282ab0ce437b8155007e1a6c0758a7514c63fb45588ae914720c6c5548cb7112e1de4419855f150a1bec66c8709156e3c9c26c848109ae4e1c0f7872b098e1b643dd85dd24410c6e67582eb06ea0c6c11984b295d32e145544827a53a209c5dc415585ee05545ac83a7150a298c17086fb054e1ff41e38aa908861a1c65b855f112e22643f8877b066a0a8423e4a1b8a96285636890cc82ab0ce437b8155007d27ee37c928b261505561bb836d156e1be498588970ef20554558854b219a1b4439387290c02134c270824d036e2a4c118804b23d11bde01f86f713f628543978a85143629d41da8cd91472070459f83bd156e051c7c482df12260e8c130829894372a1453a8cd906f2286c55b4ae781a6043250dc6fb175e225c419856302b24e6498a82df11222ac250ac2f716b2282654282e1141228e459f8c63156d28261709399156d27ee01f833913f61bda501c37704564d3c122861523fe087a4fdc44525a228e42b189fb14ea206c29ecab10a7a2adc4628443155127ee55b836d088a28e437c8303112e1de4611934f1526180499946f794c61bdc52789f799b24da458449f58d0e30424f8c6470361277e1d3836d16121ff481e8cb7054e2e0a4cdc0d1120f190c0d748c386ee230a37bc03f1336293c16582530dee29d451c82eb06ea059499383bb06aa02e464b8aa88def0b2c4834115837640f40408baf0dee04524cdc8af149d241e5898ab6915f1154554482b85a61d944ef4723a0e24c9c2a790d486732a7c19c8765007e20ac39188af175a2b9c2a08445103a2eac5c48b23120e2082457c8af103a2ba42a0909f125e220a457c66d164622bc2a0909f110640f48568fa105b22c5a457cb2505b21aa45d14723957a0ce43b288af0a8218f484f8883207a42b45a182d311161c8c7d048af91922d3a415c33910562af2313c3790c4d20ae55f85410c7a0eac68d86771551189e313812d21c5180e9cc837d27350ce601f860310560ce455e47d985c20d7c9cc4339915e1f6451c87d119b22a1437d8baf112e1fc455486772546072419c880904422f4453a482b90562af2457cabd115e266a4f2c0b92541266e3b388c9159a1a545a18677254602e49938b350e124a42464c695111522be5318c1d1551180e01f88af1192180c3ec8a38925f40f48568ade885f10bc5424603838e1f4430148c9957a1d9c77982d9149d22be3b38ef3115e2d3434a8707174122be16988ae885f1fa421748af8d2a480c5a148a9846208cc18d482b9056293c99c8aa8911719e41698fa486370ddc1db820f05d62f0c18d86e1025a087240ecb3f01b2057c0b190548fa308ac85e8c9f06ee1f423eccb3f077a03640af816322111f4606b80d3171600b23dbc831260d189e12d86268f6b032c40e479b900e1e3e1b688d88eb30db49864643825a04cc01646279192415a301ca39156e352c54245b3825a00b22d1c3630a25145e79789eb017e2722261c55b0df24c54861929289371b5c1d7832a88ff156428b4475898611fa0e7c219005903262d1930a807f03244e0803f039e26e423a85b301e215049858895110a447c85d8cd326ca1b4431b89af093626ca2d9c475137a10440784475938a34248ac41cf839e26e21cac25305964c42173c3e11fad073e4e080c9039e0b9c7de84750b6615041d5839522e228542218cb70d0e48cc44a80b9110a3d4439d90bb072218dc76c89fa872b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec1d58e4d19e2318452f86d10c6e0cc4a00856c918b1c243cc8f268f471e8c4d881eb0ad20c2452f853722020ea451f891d08751e8e4d881eb1189057e0af87c08bab13c41c0c4dd137d0a561b88a0082bf15a40af87670702240c0fdc7090d2a07ec125c6950e124fe4387902683f71be481386870cf22aaa0afc3811206057c2aa85d511920ecc3d1865b1fda0a540fd809f0496433436889d513b629fc5b88a8093b70d9c7bc49d589ba139455747a38e1215a43b1915513aa2a0c53f84dd0f4527561b386fb06f23f0a464ca47149a290c3f6c5390e9f137443c45d58aaa40cc5418a7d08c34c2c26e8539109d057e1c0837902be04321c0c5690baa0e043b3883b08c2076c8c693fb02da270c33c87528cf71be423844618baa15a41c0876710760ed4230874f0c6e239c33d88c8870317541c08fed0fda43c44de89bf0aa23cea3f6c381123a17521c0c7ed21e215541c0889b104622d64df89b909ba14e42b647ed8baa196498f85550cf626bc4dd82cb04a640cc343905913aa26d233dc55503d619ec29b8a4b0e973854552467b83d6385c85383a90d0e29222eac5d50cf6076c2aa89c507561fb233dc5d50cf602a43a589c5138615549728895110a318431b91148e9717540f58555216622d4560467b91ce19ec96988e703d61d2a2eac5690ec617544ed915521e226fc4efd30b0aaa3a424edc3b30cba51a495986bb04be47ca2eac5d521e226e44e289af019226fa2eac9db0596294c2ea89ae93b74b4c3a581eb135e05b41299033136a26ec92889d58172124a3a5c55507961ff481e8cb70e9519ee4e289af137619ec4e148e78596239a1f7c0d51a721d1c1f7499b8aa239c24bdc169239d247632d80a9222909e61d482cb04f123264dd897b13851fb64e193b11371057e06880d50c86043c3a3815f035d1f063e087ed12ad23163b58a66916b0b4c62f48ad8f1632c243bc6fd1a5521d629d8a788f831fb43e080f090af2104418d03d18a91fde26e80f08fdb07b4078854d8fda4aaa21dc54d0cca10ea184c3b50dd20c2441d47eda52a21023e0c4dd12c20be43d1c68722c91dae29d83d48e9726ec8598aac8cf719ec3d147298e065092341c821148513be30f87f6899713bc2b943018dae1ca443a887710622214265426f85c20eb43ff826f0fda0c02340c8570fb61d1a137c7fd0ffe0204442826e8cfb19f434186808e4b05849ae46f78a7a3712067c387019d05de00a801102ed172e6d98efd031e39ca29ecc0b1dc909ee03390f90199055672e8e45031635920a6cdc727b6107c6df41458026356a013c145076e1cbc0a6827b0382055412d802701b20ef463888ad057e339411685aa857322d441a929c83f702946164155828a053413d81550e9614f40aac145029a09ec0aa81790ece1f0432d9115014a083c3b58fed219a07ec5fd427b9472055415c8179290609ea15cc14d028a0ae42a5c72f002e3d7c06b8870857305540bc948313aa28e20a6c1450a9605540bc86f70d262a1415c9483029a29d215cc57104b60edc01380d9077a1a2c15f82b91672172a37bc54b02aa05e49cb86f706f61d9c542872529063242392c14504b6009c85890ab24291bde0a283b7002e034c06b8871142216ac79f802c8a9705142a5865b02aa0edc53a8ab70ab6138c37c872504ae1b449898ab08a971d9c29ecabd1192298a0aac14525de055219cc391072e0ddc1a84155828a00fc0aa881d1472051419c854b02aa00fc40e92d11fda158c29e8a9e852b0a4c14a82190722097414c81d703a6148c06a86431f1d152e0a2803f0672055414b82010d262d6440e86f70a960ce40a290cd0da2231456b8adf15a2157c3f548c5950a29d42b18339028a433436887eb874e1bec18087eb0ead1bde0a2803f02aa207419c869316b20a5c1008a3914ea0e9c2b18a8515621bec17086db123a1d5a349c01701ae440c4388a1087bf059c1ef415582aa2a7a1efc1610b550ce60a294450671092e14c851b0a32075c0ea838f01aa34e43498120828b0f7c0a286f7076a092c92487c18da21c9655b86f909c64c2c1b8928a87bf293c37b83b507be2704481824b028a49243688659263e2ac45428cd9156e50bc98543df918a4b44a418a39156e158c37b83b50496051432c931f1562492436886f909b24c2c1ef88970a5a1de40a387290e4a0d7430087c1035d23164cd86f71382240c217482da4921b8437386590c921b9435a860f1e190f7e26c84812616231444a8441105a0f7c9f9499b8dee05141da824b24921b84373899b150a27dc51c8a630c9218124eaca630b4e2aa24cdc6f714722adc985889d100e419c6f18a628497092c52748b58ab630223eac687104d092e45a824b06e2355c3ea4903a64e05946758375133520f637c89028497092c0bc88b4849700fc12594831749092e01f824b2906298c1b8883c849700fc9b482cb0752092a497c3ad04a627d237bca4f14ea1bdc4ef86f713a921562a58854896f50c405a8647096d241e0699346915f0e1c5f347db85e204bc97046f78dee1f6c46187db028a28e445789068def29d437b892f13ab2d645048a62925f27dc37bca750dee1f6c0a289079406298a37bc7db02f20514483816520e21bdc32c87cd009a0ddc83a824f086613f237bc6f705962c4c5c84907915e28e245ac6f7153d) (ReplayFast.packedGroup 6 0x9b6015805b10820de4374813705f622441c7936e82072c7c0818b2084d70bac4234115949a0c54521405b80b6292c29b91691499016e060805b16064fdc06083a90bc6449c37a8b4680b70ea402d84e50229016e1d4805b022b449c5a4405b89fe0ea42ab832905ee00ac0bc853711f621cc4998459061a210442180b906ba016c40f85b519a22c6c53e9169022a09ac1369343171113fe27f8ab328a21ff481e8c55155d13fe29b84e507a70ea42ab856f10e624cc22c830d10920b6405c835d028e201c8c59463150d0ca69f183d514a603041e9875f27c61fcc2ab856f108622141d8873b2872210482181bb10e624cc85c902f04da02e40a380810f5a0ca427f47f38aae15bc42488071082410c1d48933205e02e40a387ad28c62a223b4c7f315591d7e9f183d51e250f4e51e83d314691b962728a4a8a4314ec52944ff8daa2a02278c8310ff90c560ac87910a120c320e2c2eb245e190c0abc1c50fe903066ab802b1ec60e02015c02b05ee030418a856902ae152c3b18c791855055e8a18157137d0c5617b80c1005615a418a838118f23f247af431580560bdc060856918f20e047af8c77062a14843b14315805615a43b48315126a46346364381a28603c218ac769126a13fa0abc1db00560ecc17b80c104b6055c2b48381256619740788d0d062a1d8c278431584b6197481c83b3249224d42908315063213fc8b1438183b600ac1d982f70182096c2b4843b0ebe0e040788c7909e3450c63b90f287030bdc060802b03b6098612d80a181524232015c02b0142076c1c040a18056055c130402b805613c41c0402b8dca15a4015830909e2155c1c1856f108240f405046e582ae13c44d6402b89e200ac0ab82f70182274437285570ade2104969845919a20d7458d89b48dcb14ec29b8a1e805700ac17b87af018113c627887fb00560bdc06085690dca2e4418492d320ed2e4629b861d1693378c54046e58c3a155c575910b1c2e02e433992d307521b9432c8a43058608e47864b47930628b23fdc157168e15a41848b230ff52d1e58187fb8aaa1fec70b444d9a962a02130c1db05be15542b781db108240f44d680a1860626fa04ac26101a61134050809495bf043408780d70e8d1b3e55d8c03151108be02b8c51044508b6126824f045a000c10a824d005a192c467822f23e2213424586ce941f15d434749cda29a4e9a494c5b70449212e31e9318905b36e45078c2f180a3062309d0e51d9d183616182bf0bda21320abc1571e51145e2b484ff231a4082162c60d0bb6184c162415782ae070417b80c10ad2145c8c08f5f109603640ed882c90970bdc06081c10a2e15a48c08f5f02ae076c086882d816626e44e68dec8a2f450c28b47c99d6613147ef415782ae15a418487628f6303642da87628f5f0ed441647ad86e6462a3c9c6110c2e165a0abc56909fe055a28bcb9105ee0304078851701b216d456f8b468b6b0ed432c92490dce1b8432486e505861ad42f985b48a2f212c6f744df84b60ecc3e444cb82be214406044c98a2e498a1c1c53b13890aae3d68c02853f33ec6c140c1942e2414060815f135a0a7c4e282ab0ad245a418482df8a7226e2155d1690a6e26f214fc3ab0a7606ec2a884dd1a0220bc85c802112661b44421835d05960a7c1c182df178626ba060c929120a285c0af84df03b615445d08ba3029e2d2437f85090a761ec43d790430fba20cc3fe88410992419c529865d041e3b6488a81ff04a2025c4b582d1099602f40608793203e0aaa5d1cba10aa242cc51e4ba189be076c1da92490dd22e5c0a78b490a122fa25cbcb0322d124a64828a1702be212c49489ad13860b4c26e8021138924a64948b490a762b0449cc7df155924a659189391092201c51d89291479212e2b4876710952e460ed89be909720ec4254b8994fe3bbc99f4b718c3210f2570c5a71555275e31481b493a3271c4eb83d313a124ae4958a3294431a1c33c8ae0920b285c0af8a21120a28da5a3c3d5157524160f28539120a2a9a510ca2115392b562d38a989443288450b8ad503ca155c55d83ab1bee44945534ad58ad203c418492ef03ca2dc45a385a715a92e167b386b896e314dc2d38aa4969f032c5244b478aae24cc2b780cb1092201c59cd06714912c8e29d8a3c962f1a642f686ba960714dc51a4adf8a762aea56bce2714652b562728b9695a31dac5604acd8a6e2aca510c15f146d28761d58e02933f15544cf4a1794122952484c909105d28260af8a170ed6057c5048a1783ca28a2504ca670ad2282484c8309140928268b48a60940b14dc52f4a038ad210ea3c8c1590f212806427830293ef14e48b449f58152199488a49d985b2276248eca3f05b22992464c3b51a81008629d802090ef035408647d399064f4a2c6c7d30b191f0603492e8809f0c8402784ad280d04e609c91fa83d31d1c0874101996e1f02060c1e9018204023e0ce2b15551d3e2a98ad482bf057c3a78a548f470d9c43b474f82be1f043a78a6f0f461a1c5368a7309ba1be429c87528f4729bc9778a410d0e0b2c12990330e4629a23a7c15f14de26cc0f5906a866302a432e940b03fd057e3e0815f06621e8c84c890314ae1d3c53047a38662076c4d843318f46240c52b8a5d0aa615a495b889b10460cc45338309263a297a198d2b71136208c44a88850aa6)) (q (ReplayFast.packedGroup 6 0x12aa162c2c509e21612255c0c1095507f627c81fc89570be44ef44a997ae2562230cbd714dd10164b483dd92aa33344b043d38bf63b3a150c2f912d2258426e916a84a73a847c984bf1f1905de75e8fff097e3fa2060c0c102ee2a0c2228a4d154e094c53040c181821544150815f08c2291c1558a5a8543154459f814709ba4c2c296884e82ef05dc02d82a109522982150cb3f14e6051c0fdc36305c221ea0bbc0c100b61c0c410889711321fc43bd81fb02be0b841af833502ee28fc1d3939b05460a84524902b148d05de410889d100e0c9c0bb853913bd07ee3818b3f028e20243f68a6c818303040b1815f118607ec1e9891911aa0f745c043d38182230c0fd816302be0c561e9930a83f7058c0fd8a6702be016c57e831483f710140fd8a83095340cc52641fb83f6058c0af84a9074e0db43dd8a42895312a406041fb82c615a43b381fa880b1014060816314ae2984254c4dd13b621dc368885524920e1c679440582c6057c530891d16250c5655d8a53062a2a221eeccb707a7333c44a43ad83da2f5a1c1c9890d0e19dc4c6412da2862592060c12d155e016c53880c117ad0c269858a6083b325544b08e1512ad06fe1bb849e825b04b40788537025a030402d8bd7148222ec4ac412d825a06fc52f8a4b01821d2a0dfc12d0182111454087e9155d04b66ab8537018215540df8a61149a385455340c181820c2406081ed07ba2592060c1d9025a4fec55780c115490c56165835f2735030626e8555209a15b452f8841088a40f406041d9825a4fec6ab81d9264e02e418a8a9d14c239645534315a0e2153c0dfc4d5037d076609693fb1aae13942aa887914fe413452b4177875a296c53e82cb06be0f1a096c05b02ee14dc525812d0a6e29c429b8aa50a6e0c5454081d9155d0c562859327088a02e44778a0483b31434170835f125e3e245028147167d05de0bb81d9061307b44b141d982ee076407842c583da25620ecc4d50aaa06fe42b856c82ef06fc0b1815f02ee07641628aa51496094e343825305961c8a162c2c504a60b2c15587230d0e2a9a162ca53170e2922155c2cb162507665338a5f082229820dfc16300b605dc8388ceb02ca148c29281bf0cb234949f98747009a0bc4090837720ea188c12741bf8aaa020444d88231c7e41d20bbc1630aaa043405c8177037e292c1658a5e837f06fc1658a490dca389a0dfcdbb256e295a0bbc55502be05dc0df8a431a8e29fa0dfc3a706be242c1e3417782be0e9c52b835f1a6a0f1a083c8e712390206080906514b9016e0408539020e016c0ed89b880b7016c083808102ee07ac1c1417782ee15a41844177820e016c040853703d626f2083c05b0102041c096c1ed05f1041e02d80810a720bdc083812d02be4f62096cf1b0ad614e49ec8b3f028e14b2083c2f7025a057c02d8107010104b602d808102c6041e29b853b0ad2079451e830914690206083808117b2016a083c1070102076c4cd89bf10ae22d2083c2f70102132c02d85692906036408384930e121ec40bb84a9058a140c503812d2041041e17b8081099615a402d948301b22cfc04a81bf02d6029c08341bf8102016c2b4876702ee0c240f589af1376271420289c282ef1c2428b812d83d60762040c2f70102057c6ab82aa8103016c04082f7025a4fb456b8a08825b06fc0bb82ab15be04b498b41bf86f20aac0bb8095037e0bac1dc922f0c862b7c392816111fe12aca0a41bf82ee016c1558569062a2b7c384812d03861ebc086810f035e1d8c5c2811f0e32159c30c860f08c613f425485490bb615d40df4329a15a28ca18ac5690ece310a0bbc3790556116415581770266043c57380b482ef06bc08781772862436c05a42ab80b60bdc9e5815f1ec6016c07885510fee45740f6895a84f3309441040c190422a02040c1e500b70bdc02d815f04f2020459180c084f3030429c827901020bdc02d815f0ad20c24518408185ee016c48284dd055614ec04082f700b6282429090670ffa410c8928aac85570bdc02d89050aa215bc424880714122bac0658b3881030bdc0158279263e18dc40d86e9076a016c50481bb026e2414155825320ce0b2c1d486d90ffa0204100915085570aac521427985ee016c482815f172e0bdc02d8a0904f214dc52590670ffa410c8928aa484f30bdc02d890513aa28242a8856f1092201c83382f700b627545048b4f15d509b68338c0704f108b605e920c836727548b485090a6e1e44540411582b2256a060c2f700b645a4482405b822a016c0608a27075206cc59183d5147906ce015881b224e28b208ac26d022a11640154115845a04543b583a9224e2a2208ac26d022a00ac0d9805a845b0454015805b045a14841ea8a52845b20ec98f881b0d5e181452141b388b20de439783b510764c7c44886af0d66194c384838f120e08b208ac02b00b609b42ab81370ad20de4614845925a6045418a83291986134c0d981471bee40ba194c3290ffa410c3674329a8a22b0218ac849062a201c0a3945103662b04269853b07a504562ab8329205e051c0d984d3022911661bc82eb045642f491793a3005a034c5f74329a0864b4c3908a52862b2104821902e84db09b402d831520861ff406e83290a42161417c4329908220ba18ac02b06f204dc8178147035d0c3631b8001041109b613692ab01e1) (q (ReplayFast.packedGroup 6 0x155c22541b39c32296a082c081020a06cc29d8723036614e40408021020a1c84518875f213106ce0408105036637ec1308a5c836706cc04081050aaa1c6c4cb41b3810237ec3908a98820b030412d881d020a424447e8b22820b030440e810480430084040824b15a229dc06081b3154212fc50b8e25155512fe060854b150e352c55c41b3876602a4332893521361e44566879b1556137485f40218102092c0d980210aae265c421888519f214e43b440218366020412580c1004229e425f8a170fbe29ba25fc5570a761dfc0e680b904b629bc8188849100e328c298836714d102861d5853b0aae36b46ff8d02804306cc040824b0142285c3cd82d30fbe2ab426e802084c322e455640a18102030412d80a10ad506ce040824b04c206cc81f8a1683670204125855704c2265c420903d0a722bec05c80c1002e06cc95b8a688367030429c8afb0172005c04085690ece20ec0d9914884c303041308a6d097e285c3ef8a98897f03042a58a7d1a962a72130c3b70152199484d8a170fbe4454537424b81821b7451d8a2b04961e6c3c8855104c22c8c50e8a3c84c3092c3c882d30f36154406089f51462265c4248807079a0d9c5e888a91459092e060824b147a0eac130899f1461092e060825b11fa4244082cdfb1465020604081e50e4a4f6451d85550a7203042b48a33215a4a8444a889b0172207c442882319f215b451e83b7020a025c9a186370ece4e849fb40818e4a030440e86dd0aaa092c5558a651542110c04086871cb214e444b8899017241343f8877b264e11e45438ab9097e12f4404424b81822074392824b0dca1c6467c46e58182207436e874b0101092e060881d0ad21b943b387f504962a9c4f293268feb14e42aa8e630182207438d47d7a5422972392c56908a21b9439a87650e4a079451d8a33215a225444287d70d2a222c51447d7875614ec39d8637018202a490f90bb05891c96228872484f31c0c13c43d989b20f620e2c375038908be01a822e8a9315243eb4155991e0552326c5590c991fce1b688688fdb156c89747db8d36250211bc23718950d2e1d0834a89cb14e427247b18ab63d2229ec4d30a7916160f0858489bf029426f42df83b60b7a3d7c1c314211eb650b8b2c89970bdc265479b85ee24123c8c2f71411076e0bc81da8e871cbc3a1434b872e0d2a0dec2cb03791dae1658c3e84ef1cc413b47258dca030436e881d075e14ec36b87390e331c6444146e5818215a437282c50e4a214c550881d14b61d7e715874b818220744478a5a8e4b030439081e5147a2074391ca67158215a44154721a88e030238dc8410e3340f404042c58dba0b12372c0c105ee1b749ec8a0303ca28f236ec81d02bd1b3e21b899d087d1a2647280048ca7100c4924625889206da2b9d30b149914b62ab84dd1401142651089ca8a07043c08684f193ae06da224c10d0c52043a1d8c3b1223e4a4c5b342d594e20b5494944058df2137448643298c4a1a24224886683fb413c3fe41d9a17a2b7a0b0c1610fb503060ec80b90182016c0fe8329279610142ab81cd20861ff42788a470a722bea194c1fd03b20ca40f285570172073482188410ffa016c2818acb1d8d140e02d8572865314240fe80c11462076405c832909d728a472c8a328653030419481fd1462424402d8a2b03b202e406980d71466110c919867303f628b4611837700761274699874e83f707ec43c814709a627c49fb41fd83b202e4060805b03fa4f2c2758557039a410c3fe850309e30ea42c283c906da2562275c4eb0182289c0fe93cb0a5913ae06081fd27961b3a0fec1d903fa13ac2ab80b9039a410c3fe84f10ca628fc2d38a488ca7419c9b58a1689e3155c05c81cd20861ff402d84f10a074dac52044f18aae073482187fd00b64dac2ab81cd20861ff41d487b3113613c4828867315fd13ae28481fd8aaa03040f28a330a06079402d80c1058a15a436e81d901720e5451480d301ae2b7c1b6805b01820b1485e8a2d05c24adc37d81fb11aa225c44d8147147a1fc44118335263a088451a8647091204841c3838f072e0bd432f84ea83b304340fe80c12796016c20281d90ca62a647528a488ca743640f190430a721ff42b9d36b14d9076602d82f903b225f44b0895f159633447a08f1712b510164a98a27212222ea0fec0c1021a4f2c02d855503fa25545138a4114920e9c61a871b17c507f62aa8405018204349e5805b0a5a15cc16b8585100a1ecc41190d914de33a455686590ca607f44888a8c8ca72a9477788fa8ae7043406093cb00b612a4078452d8182254c45d858516062c8c4028659104607f42968572880b030408693cb080a1b3c32984050b0a1ff44029043207a208c817857328461b6626080f08d9f28ec5198ccd144d194e52880e7149118162d38a8c8bb72b5452d45b5942e169c537456f89da41322b5d15507aa2a8a285c50b142d159e5eb8a6a8a13030402d8509145514b62768a2e8a43345456045178d4a2a9a194c0c11476140c0608a2705b2016c51583a707961ff481e83288a172f5c530450997ae28da281c1e5018228ec02d82c50ad21b7451984ffa15a1e6c44e44f1a8c629a2272c5530ad912ae0a181c31b3d0b160f28a2a8183030416280f0875b0b841af8f88858b0b14255805b075a2902162c0c10956016c1628bd703da) (ReplayFast.packedGroup 6 0x226c082895e80b700940f6802112ca016c0af83150142016c0af802503da008406089650aa225ac1ec84dd06da258c50d89fa8143016c0af802503da00844b2895712d20b4c589405b804a00849e5402ba6460f42012c0c300b600ac012825b01420ef410180bb8766303c0b2837508ee0e848fc40a18142030c01580bb02021fa451640a18142030c015853b037902ee061805b005600942b48c7904c10286061805b0056040401281db014228f40ab8fed160608b2050c0c300b6009434d802b0202008414d8d4b0142114432e8d0d04c22a244ad893501761132050c0c30056040402d82f7014245a20edc0c30056040402d80250ad2076c51e81570876424419441db8186016c01580250ad204046a581db08761d946968a8883b7030c01581011a96076c4fb8a7c83b7030c01581010aa2016c01283b905d60dd40ab8d431b622a8a0abc72f0f5e055a061c1db0186092c53941db8186076c43a83d514f1076e06181fb12b2076c52082d709d5076e06181fb1366076c136802501e2194416f41fb818609b408081fb10ea45a20fdc0c30202030401284dd22d214d429b80a1219a29c40fd86d113b629a2136c26d018625647648a7684db030c53c80c312b229dc16d84eb018629dc060944714da14e48b340c3818617542ce423986ee100c7d742038e1232c408041fb876e4254a23865f0dbe19249bf41dfa07a42b455241c5a12e0faa0dec9090201031e12d83b91dda192412d83b91dda42dc11c8fef0cce0a42012c025018e15344d88101804203c2063c0c7004b00940af94531092201c86f40c7804a057c0638555074e26ec34388a6818f00940af80c380422f5c0784025804a28a401281c50042132c51580c30aaa00941d3836b213a1a1c51940c3804a071401089ac804b030c012879d14c1030e01282c5038900962d38025038a008426584ed03be29ba012c1c50042132c2d3810113762ab40fd85a70aae06ec32c92ef14de235c52483a706d6009484e81bd0ed6031c06186850cfe0b94101875904d904062d381c509aa288c08044ed8b4e135601089ba838b071451481c51256254a194c729145908b69fb915f1459071628580f1045a07120f1c7b311364c2a05dc557037614dc26a848103c6178c575910b102e1c0405d8328839f1ecc44d8a12838b03c417c916882af0ecc1ba8157038a0bac8fd922f039d13ae62f89b2898b0b4c4d444bf85ae0b6c564414182360502205c40b129e0b5c4f041df946644740ef434b92c2032c4ab42c986960b2222bc5f306ad112e37c93f887cb38e470984c51c5d0d7e71c8e31097a38ba0e9c40f1afe01ac0e9433d8a2a11e219bc66524390c260548665076e426a16fcd551455092e2a681eb0042092c01589b317ae092e12580210ad2520c0fd802102be036408589b30152016a162c0211361092e01088510496355c4d8424b804207ec97782ab135d07ee01081fb0056076c4d9802103b626aa0fdc0210ad2520c6ab802103b626c416f85d503b6266c2b68841207a413419b41e59442142456741b3804606ca0e6c25b0772005c47b80d301ae191c19e40258aae0092082c82309c900961b68024814314e48aa90d127f500960f293be8043028408280c10042009408780a9103a28c408680b903ca308c5e686fb14f9041605080c10042009408780a91532154c04f810d039a34c4074806b02090736087809f014a02a408686dd01aa0a641848a9b07b22a72082c61904925064a0b40a1849614e408680b901420414060856915f60f9416293eb10f1041617b80c10042043c052810d0172092c050809b01ae14e404f809715f628cc22181fb246628b4339869302c24fdc08240a18aaa14e427581e51266073426e90430f361ff49b580a0861313e44f8424b81820084012810f014a043404f829901aa1b742aa85690c32451c3398cc11082092c27291d7154e50641ec8aa48497134c4f889d4820b24cc51e8105145506ce1bc864321c504161b690bb0dae2224446877908ae1cb431b93ba804b030401292ef036628bc01d81051516454c29c907f14f506ce06092ef004a15a40d9940304961f4453e88531349092e51893d90bb506ce01281b30a7203043e884ed10f228b42968a828367009429c85550366092c51984ed0a5a07943cd859d014100960608569103a4bbc1af802514f629645468a8b0df61a1c29c93e10ea500962b4835f0042030436e92ef103a13b41848a5b153229f40128e2713b62a8c29a8a1486bf059446184fd20e90c2627680c1103a14e42aa856d108240f41848c55154d0c2629c84ed0e9e389c420903d06110b165168a2b04c30dd43ca424b8a7215ba0d9ca17145250040f2859c820b29645468a2f0076389454540a181820b1436e85b51455020634f8f9e8043008405081051476148405081051476008404080c1076e092c29c8aa10152199484d8a6515563b848924105820a0284060881d14ca02042b4876515561a543834105814202043908aa10182207453288bf155502860108081020a092c29d81b3014224e453340a1818202040108105049606cc050853b0aae0e9c33b909d06be454c54441b381020084082824b074e030413085390aae15a4a2281b284c3030412d88fd0a72155c54c825b11fa0e9c82086770172427400b835f14f902860508aac8497)))) (q (q (ReplayFast.packedGroup 6 0x2a2483a83770c49038653380e114bd056639a8017058a056436b836d05be1be42ad8b130822032499282cb146a28c42708a29145e2f6c5a642df8aba1b5c1b686f917ae4c2c9928895112e134c27088850ef200ec8988727021a18dc30086b5087a0b5603591d6858b0b1453c8a770df2156c985875d25ba225c4878a6f09a613dc4198a6b250629c2162c3a914561be498580c905aa226c53687b314de1154087810d14aa02e406b93b70d0229a2065c7c70b2a3c9a050cab30f462a1a00bc0170142032c1628abb058a0b7c77f888285bf008455b869b255e23c455742c586da0e9c34d86f90ab62c4c98583d9112a225c4428779058a008455a88f1157d0b1636b87370d461c9a065c02114ea005c06540a1802e02840e68021156e4c2c44a88850042293c0108abf054f42ec11bd2ef192507360108a748143005c05080cb94e61be42ad930b112a226444d88850ef61ecc0e68a79148228ac1d592ef03760b5453684f70a86167c2a085230e7229bc368844309721e3409a812f0196295404d810c8197156c9658687019611d20e6c5650b3e29e42088a708143005c0508a4d06da0e9c37c855b26160f6444a8885039a292c5138a530b3e126c36b85250a824c9439b8a4709c218dc61e8a44839b15942cf8a4a8143073497783a7054e02841628a3715762a7436b85410e72220c81e8baf20a238749fc867314c2096c1dc90d70582241c06b8237114a043a162c2a706da19c451b8aaf15761b546938a8306ee3eda050d2ef054e028427b930b112e1fc444a888525de0e9c16f8b9d058a2a249738a7c85bf28f49738a30858b043c1ef907481434c2c44a88850ab60f644968ab501422a6a153c36d255a207438482a7058a45e429a8a611506144c55d42c586da134c27b8aaf154e2a0c55d86d526ad0a9e1b6855b26160f6444a8885054e14d42a190bb15690a9e2ad86f910ca19d48bc840f09a613dc99288c70dae0f6c5cc41cd957205662ad83d911e22aca00bc2df054e00840e680270a8e0b1427b8a77074229cc0108a77004e0b1427b8bdf02f21be42ad930b11321dec1d780170e1229bc5158a6d14d219dc22192a106ce0564301882708f209e42378dce875f4c2c44c877b0ab629545378a2b0f6a29b21d0c865255a207433a840f0e120c241d78b5686131be498588970ef20e845c68a6a858b29cc01080270a8e0f4453b855b058a0c245378a711456158453642c580424c2c44c886d0ef6156c0138a5514de28ac3da8d9b14da0b1453543d190ca4ab440e8675081e1c241728b5716e60ebe0de8b2a85cb1a5437c930b112e20cc3bc82e5074219dc7f9840316a206f459343a196be2d4c1b38b2485cb2dac5b78b6309ae2d6a00bc021004e13dc00b42c589f62f7a0e6c2c50042009c17284f717be0e9c1b681cd157228dc2b183af0a2e2a9c54e88970cee4a843f8909d03921f4454193f910110be628887fc839b00841b6802705ca13dc5ef86f917ae2c4c98588970ef20be41698b2500761bbc2c0810d021e148c29480b9014a07343eb8a5a839b008401384f70a8e026c0e6812f0e1212e4368873f21fe1c9a17cc0212616226c3d9836d004e13dc51d8c7315562a1c17c8a65002f005c06b887103990be6965814720e90b9601083b7004e151c1728ab905f22a4427d8bdf0af6153c1d083af021a043c06b88e923d10ebe387905111321dec5538a610f6a2a721d0cadd15b60c5665992a085f30b9455c860905f20c5433b8aa6862b0db41d0905085f318241b68ae31dce4a2450642e580420db41db80270a8e1be42ad8bd726160f6444b877915662c9401d84fb17be043408788e90d9d0b1601080270a8e4ab440e867505f20c5455c82c5157218241b682e5215a0e8644b8779141a2aba18ac36d0df2156c589930b07b2225c3bc8ab3164a0b4c59d42f9804234bc01342e5970206f45a042c596f606f459e42a794820b7c1728021004e0b1415392ad24f20be418a42c58042009c2a384f70f1245e42c085230a4a0ca41628a4c86530fb461e873f09690b1698588970ef22f5c37c836d058a00ec5928ac885cb008416f80270a8e0b9493c8675255a0db418a86f926162c4c44b877906520b4c5928aec86532c645888b0b160a1f545794315963e2c040de8af085f3156c58983d9163a0b4c57742e5854e008401384f70a8e15ec291810d021e022c25b42c586da1be45eb83030076225c528877916490a9e1628ac50ab60a9a162c56305890b7e01080271f7a468c96e854f09ee0b7a0fcc65903f21f344808d2485bf2904162ca4b055f0f6452642a7958a0f6456140bb81761612150d0ad113a201c46c426f8dee14f4a078ee484db008442f424b80762f344b8422d8ec6378407f8fa88407008464c41fb8d961a3438241ed875e0f1c491850d04dd07ae115919883b70eac20893b506ce2d520dec2d3055d057e1b182a682030084080410590061232080cb831a7a2dfa061c02117a903062ad83d881771ff482190d88143150424d405b80424a02012c1e117ad008601281eb004226fc125802117b20092010c02503da008406089650ad2521402d825b077a02844ac80bb12b6208444d882312c20a8426e80ab09ca257a050c02503da0084050896b05f210144b240a1804a07b4010805b12c215a4a4280c112ca0a8462a84dd0ca2) (ReplayFast.packedGroup 6 0x36c069816b019e0a1c767843c850f3b3c35d84390ec6092e27a9240819f327c05780db26fe0ee401c822f0c92034ca1f825b1dda092c1bb908d00460a4c108813b003605ac115924f21de0a1c4168ced290a033c36186c919121402067c16f019d092e05780230036327c06d937f007208bc324822b04b6423414980d3049a05ae17980b904560ee412186b10c324e0442e9191249e43bc37a816f02d6517c707824a82d7008406e93d3049605ac4c984f7290a345c43f416b9f6e26442018fe6815f00e4149821126fe08bc32482f3193e08ac05782432322043c0b540af845602bc12642878076454c51740af804200e41498211077250fc12d937f045e192477687e5045a1a2c8468c9f1a8a08ac1bb803f0d761d8c46f93d3021e05ac8a680cf027603740578c8f0af215dc38e416b82d6424a117c65727190366010803f01b208bc0ee896e845f07741b5897312f2138c36b86f91cc9036601081e7007d02be5eb915312dd00e60108c9f26fe08ac14d8327015e0ecc1468287049209142fc8377007e0b9417380d9014a3d1c20b876121620cbc01c86f32052033a01cc22f2906160441b8e83031e36f46d080391bbd08be8d38f391e6a3b8c6ce8ed70b6e08ba173cc9f26fe02bc1d982870456092412282e506ee0d743008021007e025c05c82e712d60c6c56042e7804219cc1d28309007e025c36b82f5067a2a842a082e719a50cf6010803f017218f44af831b85b6079c3be430992b229b488c8a7685eb008401f83a50e6e0b9e44487790e5a138c06e42e5815e0a1c11582490c2a4dfc0578287193e19cc05c822b05ca45d402382490d6218649278d37151a4a8c54542e580424dfc0578287074a327c11580d90fa2029401f8249048a1ac430c835d249e0fec1728d37145d0b960ee88d0818f077451e40af993e022c9bf825b07720b9406382910426011432480af26ea026a063c6370cae000406342e5a6fe327c115825b07720b9406b88710b560bc41d190af21063432172cbb526e245d43a482112106170c12442df84b64e2484d42ab8026004426f80e8852f19dc37c82698ab21d6c44b889910661dec19e84c684bb170c841422d8e621ccc2cb415f841e0ecc846831b23f503f60108239039a0b7c16780fd045a18dc32d865d03da0e9c64986d70e7a220c81e927d02be2d0a116c23904d20a5c07e82e505be097400d8f45076e08b212ec021052e09a411c80fd05ca0b7c1678b59039a03ac0168069045a0edc89a9175212a1b4412e8291040244ac3f5425d847203ac140825f049203c430785a904b908b616786fb039a1d8c0f6822d0dae31948cb82ab1f4d0b96075938481fb0b7c14b826904b60ef433487e50e12016c07e82e726ea199c17242e7876e08b2172c25b26ea2fac1098649047a0b0207ec021077a0a5c13480db0532075c29282df00b61c2407580f10fca19a412d823916b23e1c07e825d1c0a33cc8ba838705ea197433186490c690b7e14b826905be42f433442df82ca0ddc16f84b306ae0bcc3828f530c1e451a16fc0eb01e20eec0b28377047207343e0918716260db407e8e00852f09a4075829706ee2e2c1159274859f008454242c58cba4d8a14bc29704d10aae07f8dde852f008410880eb25021c24116829724e909a60109327085e1c2402d942a84bb00842ad8ab107b229d211cc02101d6091c48d8bd503de04d49938709250208e476c865b0ec63ea407b8e4284730e4412e8d3a826b07bc09a825b04ba4e149e3802c83df0ecc1bc936717fa244c30782ef0ccd07b60108abe83b7008455e41018042040459a41bba30a37020b1c02114c505660108a63150a2afc2d18a74826b3b6467f908c80a7329413982751be1005e0108053156e014c09a92ad24f2005c5398a830fe6298209ac053002e29cc09a836d02b213dc27d8aaf1522058c55c87750f1d058e5488aaf23461d740fc8a9d127e0b9a0acd2dd154e0a8455c4135802e014c539836d07522aec51b85630dae06ec09a8a6102b22a0c3fc81ed04d21faa0acc377021a42f4115810f048a011404d413588aa2a9a029c0210182009c00b817901d61d8c0ac81c702c60db409a8445167e036402d8709085e390c6f08fc300a606ac0d390211d161384019807d0f0a1ee40f741638042009c5bb930b0822032444e8b6d16d2201c461816316b22c243d641598042009c0e6836d157e28e409a849b0ab60f646398c9315622a140b08ade826b00841558a628183025400b81351a5e49e415580c114bd04d604a92ad0e1249e4432801702b21a6c0ed81350a8e19d420782e4826b49e409a876111e9076e00b809502b24ab4384886509ee150c33a840f0611056693c92ad075234bc0ac8d090472076c20882cb165105661d48b5b02b22cba09ac3a9026a08e65988b5d02b30b2c34b4135958e0ec204ac01701c20b6458980e1002e0b641d48a2b0df2156c98593b5112e22641ae836710661f74534809514e2120426c87b1098e051c83a84fb14d6100c537409589ee416c0db8a6f0c8e09541678a6d012a2952070c017058a05641b6826701c228ec2ae8b1318e60f645598107150e13dc1bb822b269e06dc122813504fd03860708a3d0ab60f6496e84f7146903862ae836d162631cc1ec82cb01c20b7c27b84fb156a2a045528a8f0bee1d7411c42dfa5ba)) (q (ReplayFast.packedGroup 6 0x33c16990ad0abe22741ca8ef1100e09441bf83c7004a26dc430836b14d50d961b28a7a865716048ca857a85c347a412bc047021d033e93c825714be0b841579279065627b44f580cf13cd0cae530837102ba182452c42af8aca1bba12bc2af04ae1594220832b03ad110693c83bb088219dc15c8a56888349e417089b08657051c180c6f90f6220d485142e789021fb2170d2790d361a549568a5d0cee1c243cc9014855f49e45304257a4f2297204ac55b0df2138c1804025812a26bc1958025144e0b9c1d3836b04ae29441579279020e0f1c3fe903d215a2922157c25714a20cac04a89af074e25540f393771491095e12b832b05ce00945138565119a3e145298a470a8242ec2378882812b29341958025144e0b9c9568a4305c20bdc2b280951f12051c0eb83bd002e2c4ca02895484af0abc173825709a60cac0128a270aca167c27a8a4d135e29142ad8361012a1be452183bb03ae051c1808a530eba1104528425786560b9c0128a2704ae2944157898709ea26bc5268a45012a1106304815c855f292c526855b055e0caa12bc4d30656009451382e7088226bc95689871486292c52687030ab6095a220c2e7004a289c2b291a30afe150c525832b05ee1134526432b8656294c52482e7004a289c2b2844112aa49e451f8cb7112a225c442883308e6292c69786ef135e291452686f90c9a051c0a881d70776290a220ca4d004a289c1738565088250141de81d7028e2d8405c832b14a6292498586f90822225c44c8a4b10661dec37784688883293419592d314a60b9c0128a270aca4ed420883711496167c4d7432b94920cac52082e7004a289c2b281c10a8e1d74528847524f20ef45b0895503ae02e416d86a9116218dc220835488eb28fc1958a4105ce009451385650e5e0ed43ae8a51037a290c1dd8c0f004e30dc82543638daa14fc8a0432b949211d452982e7004a289c1b1895524f228fc2b28cb7112a2214239832a88eb009451382e70aca0f262a3857e86c729041738025144e1594524855f06c6079c4d792ad130e290c52583670df61d5c44a8897110a1de42398a530a8e0ed43a6857d0da24af21b1ca490abe009451382e706c6294c9698ddd14864ab44d7837107921ff4237d03d0ae50d8e1738a4906c629445208547076a1d3446490c70dce1b8452385df1a7a28fc32489e286c74ddc16d83a525a61aa42a386c08657292c2a1857e862b156c8918756812b009451382e706de0d8c4d792ad14850096526930b11361ecc012847b12a90096012846f135e0b9c04a8a510eba294c96983151496150c27b8017026e167c526852314924c2c25c88950da22214195913f0a8218dc523829f148a1384329431585ce009404a8a510eba294c2088a4c812b025452383151491025634d846f135e0b9c012854508ea291427d8b330a46149404a8a4b06521d8204aca4d2616225c419846f135e34fc3d88a43028e06d41ba8016804b11bc4d781c705ce12cc5208a4d012a00944aa44b388de26bc1738a4d0b0213dc5258f290966290c69f8833112e1a0a259c375188511ee86c8a4888f320d43d844779ff640a47ff447594922934067c6f9019d11be0ee8d55149909ae1b9826a83c7078ca20446988f62912226ca5308d229021edd2c710710a7e61e85250ddd064e459829f032635da14fc195226639120ccc3db053e06840cc8d6287b735f475481971c910f668708a0e8747291c31f8aa2867b29447118aa086732ecc6188bb702fa311a0a9c00900060e741c580010c6e0a440a9432f8a0e4b6a184ce6d1dd6063c6d542c79e4203e470542b19b96060c75c42338b9608cc6cc81911ae508ce0ca819b1cbd040608083da83df057c10781ef03ee027c16385b2845f08bc1b382ce845f0dc4119822f06da0cbc134c0fb048d08ce119836d039908ce19c835d056208cc19e8de307b2169c134423385d611dc838932709663d8c2a780b904660f6413483950f162f0c18442b185d60d741e19485264e12cc7b180b904420f64158826886730bac1ae80c3048e246c0b29071264e211c2a780b9026a058c143839505cd0bce1dc822b02ca4e3c19c82f326422c3432443878b8e173435d408787660e8c4678087014a0e1a222c41d1edd0e1e1c391d8885f02a4217846a88770eac97b442fa4625152202c0a90cba11aa1aac72f284e4c7c44340278e5e0ed460783bb0aca07042a382eb0b42166431686330e0a509c98f888706e60d52010c021004d00fe010803e87bf008421742478042091a1edc02113310f66010898a87ab00845d643d180422df21d8c021171d0ebe0108ab68743008451c433d804225da197c02113f90c6e01089c0861300844c042f580422c3a173c021149d0b960108a9285bf008454f428d80422ac2144c02112cd0a1e0108aa884d300844d1422f804225320b5c021174d036e63290b481b304dc37484b8819f19dc20184e104d100e621e824b0871006e00d80390ec23ca201cc03926fe006c16f80cf04ba0a4c12183b904560e1c06d40cf8072096c8468c9f019e084406c40dba0520d4a06cc10f269e03ec06c80db11bd036606c80dc819f00e49bf801b17260a4a057c1dd1475006e01c943f04b64dfc11583b9045e1924776801b05121ab4124401b877200e412d937f045e19243f2908d193e0a4c057801b0046) (q (ReplayFast.packedGroup 6 0x4d401d8a2f04a21d7454a856300f629ac1d3836d18b2427203dc0df026a28bc17280ab152e09442b1875d007601ec53d83670df63c9c3ab86a101b6225c1be83a90fe20cd4522822119dd01ee06f8135145e0b940558a9704a2158c3ae8a9500760dd46f18a5920a6386433c82d311320dfc1d487dd055a01ec52240df826a28bc17280ab152e09443ae8a95136e037c99487fc81bf04d451782e501562a5c128875d152a00ec1b884d114b2187453d80df06c9094609a803b04f209441d84279826a00ec5358bd71521094609a803b04a23c0451780ab152e20ec1ba8a8f136e20f45484251826a28bc01d836706da29ec5358de304f104d61728361255a29ec0558a970a8e0e5454886fd0aca15f4269825106ce0ec42ad8135264a0e949d7439585ca02ac54b825106c24ab453d836712ba15943ae84dd152a0ef416d8a9103ae4e6c0a3837d1f110d8617280ab152e09444ae89b720f20d843ae8a9505b64cec3f1436185ca159405583c9152d09460558a9705ca09446848a9484f3181452c40ab84f2257439a908115220d842ad8395015628bc5b28d4b14b2454c53d40ab81562a2c1ca807f1522156c1b0827912ba2a3469e8a5904b62f5c6ee8a6b10c229ea055c3ad152a0e54548836104f22574546892114b202ac2b343ad95220d8413c895d0e6a42049bb8a8c872b2a441b0827912ba009416b86f926690d8613c907905ca00ec2b2907114f61cd48408367026b41e4172803b0aca41c453d8821113a201c4ae8cf52736296416d82d7077a2d8454a8a4528ca04d40a383ad14d509e6172827914f62a442ad8361007633ac2b283bb24f23d440eb8a8d14b202e40b4839510d629121b0ca9106c226dc39a908119910d966f18a6a86c30b9413c8a7b255a28bc01d8a910df232cc5e6427985ca0f4401d8279136e34bc5478411152109e617283d1007649e452c832706ca1cd48408a9106c205449cd815d14d609e41658601044231f452243d185ca1cd4840916d145e49e452c83d1136e45143fe903d196e2a321e8c2e51a5e337c54743c783ba254a17acf5d05e90ec638492bf1e4d0bd6120843d05ea0d0c110814706ba4afc38483b1078e3ffa1d8c3d107610f1e120843d05ea0d0c110814706ba0f1c54884e304f227fa1e3c3430e120bd4120843d257e0f1c01d8f2687a309e41e843c78aca090421e82f5068608840a3835d0f124afc2858709078e3ffa285c0f109bf0de400b43c789b209e45bc42f5848205320f5c3b903d50b360e682cf124e0e82136cdcf01fe3e72080c51b14ed030e2a0884b24de33e2043c871010d026626f831b03da142c07581db0132040411780c30ca209b41bc82cf0df61c242a68f8684db016c061865104da0094075822f05ae0f1c3fe903d22561d5a061c2cd0472030c1d381cc818703ac1178287059e030c97842cd82c60a1c16680248203142c48d83de8133142c0ed81ed0132246c075850d020215c417a854d85ae0092286c50b01d62ed404c916f1236370204cc50b03b603ac04c854d01fa009416b850c8a9b03ac11782cf074e4bc4143410181d60a1c080891f0a7f0b440b140998132091c0e64099839a03ac11780fd06f2009405982d7013237e2285c53f03d9137e0f6853f02f2444c1ef42f5816637a426f850b05e9152e12382888a7f008414442b3872e0aca28ec51d007d14f6808853ba02a1a7c7ce4539849e4bcc122453788963c9a29ac6d70db62ad2296c1831ae514862c994788a3b04fc0ba451b8dae1b6c5d4451789f6140a289c6f916e914462a3802086d30da4352405380a63cf2286cb1301e1142e144809981320b7a284c5f121e913f62f2885a89db4f144b544eb8c1e4072272cfab1f5a10746d742778e9a431c13b8c4489bf026401244dd94b206f454a40c3851207340b182cf018603f43f9802489b71a6c061444d80421a6c3b28d57089907de1b981f689af3a9c6d7818b1f6105360a693db085610847f044d583ba28c2265c1dd146512de0ee81e4896712e48f588ea88f7146c90b420587660812239ce971b3205f472f436f86de3b4c2de8ecc86df17042df8f0a843307740ae8a3682730ecc10c81388497092c8774155991e0552173c1a11d2905560aa82e702fa065c74a42e79b2a06046bb416b8b1e105206cc70900b6409a060c51d2381028655c80eb05ce03ac1b780e10142076c2a384f701820364291859e81c303ac0b5836f01c10b9e1b789c282d72acc51d816b05ce15942398a9509f60caa239c55b08e60f5223cc47926150f5626c8481116d0b9e51d80eb05ce270a0b5c02102d610441ea40e183b611ec0e389c3156603849858897106634fc3d88a87028e0dd40da447b89a6076c2ae89c3156613ec24086f926162a5444b8833098e11ce2018aaa81432b040ed89c3002e02841ba932f08222aca050c8f101410dbe17381e31475049653b812515650b9e4b482e703b611cc1dd8ca106de051c2718475a61620d462d447392d2076c1738a8702a21be4559930b055e225c54a88330c9a2aaa1b7caab1566100c1578a9485cf136c20886f9062a0b9c0a38a870776328401083d4812b0dbc04a432f8dae0eac6518b95065e1ffa237c547122911a61398024889b1a5444581628883011c8e4425185ca094406781bd14f50946546807f05ca0eec7a880b9255a) (ReplayFast.packedGroup 6 0x9bc6e28fcb1d6601542c58417083a0fcc7ef40e1887206847dd409f80a208f4025407b803201ec0d3850280f7012c0108511003245e41db88a302e21bcc37482eb041e0c72028c04b0a22000c00c92190041012e001801904de012c4ce810c80971444001801904de198401083371f7a10dc30d804b00a200fc5e8801680a314440018019086e00ec010826f0c0245e419b817900a214742d7835d043101462888003003210dc010826f0cc23ef430d804b216a45e4922837302f210dc01d817109e6261200cc0190219012e2ff85f301c5006602580d301ae431401680190366005a00cc0190096035c0698d5700060cdc01687af00a20dec0b8828080e3139401d40518096035c069802d00e2014443883b704b6000c19b85110e5e233c15b807b089e1404299848b0f2631f203dc04b04b60edc32792c0803301c4028804b01ae21c4069825b1aae000c19b80210a220edc397807b027e0aac325802d0032506c299844f0c5623ac097829080f701c4028804b01ae034c001833700423ef4288872f09f6190c08782e9014a038c25586610b62186a038c0510096035c4388021076e096c6ab85110a4615dc863874d021e16ac14587af00e223dc15b807b0242027c0d68244813f3564122407b82e206ac1224071876e0e3c176827680a3012c06b80d30042355c00183371f7a14441db84f709ea17dc07186610c3616642f6844f26fe05c402885770e9a20ec25880e080a321c400185110e5e128c206843d10d5012e001833700423ef4288872f009613dc27a82e901c6198430d859900a2019c13d856501a20744087844f211616aa028c5110006038c3308021009613d47de861b0b320cdc397807110e201442b280d103ae043c227838f0b561034970405189ee014401f4071800600840258fbd066e13dc01f80d500a3087434a8f231d2607940a7870e8097000c19b80210a220edc397804b00e2014403d809f0ea21d3431b864f0aee0004227810f0a660a1447b86cd0919027e28880030096014403d80e900d6038c3308d31019a00847de8071028a0cdc04f81430de24cf436186c70c360d6c27d80e186f60a0204fc0e3013e13ec01f813d043a474c7938cbb01c223141698b06813f00ec9228bd122fe00fc10e8c491d2605f46c9405180a201ee04f810e80a3012c0388145019a03a4698805100d60efc03d8393040e2f4409e81f6840f0084288800301c6198430083371f7a1cbc3789237267a1b0c362844f0c360d5c29984fb06ba15dc103803e843b00fc34a82b0840f0864794407b8a22000c071866107260e3c19b80211f7a0edc13387510e9a081c2bb83bf021e1d0c145824506ee506c19183bf064e038c300835d06820ddc01f821d082e08a403d82ef056312dc15842ef86de3c9c72a8e45190a394a114c819043232c210ec0e30076186c1d885d7045101c6011801d01d1012e0018337004214441db872f0382159406880d5021e15fc2d580a511be012c038838f03a208743a8828b0e86046c1918281002e0dea140c1af007e27cc459421d8a220edc39f82910ba604bc896820f0de104be295844f02420c6491b40718382008447b811d1941012e1c890892115000e0018071095a012a001c10d0006012e0878511076e02a44744003804214448bc800300964c7c37489350c9e0aac88d8bc308b60bbc3c9404b8042000c08c851122f20edc02580a5025d0466278810e80970084288917900060edc087809f015200fc2bd81750a52012c09d8751003a0464145828501d223dc15b82448007000c087412f8422309c0a240038a22000c84a83b711d202940388021021a11ec259821d01361ebc097813106f508760868003076e01c484a80a50a22008423d84b30ea20a14474809f22f218dc00080e9003a087411ec137002d0876183813b11ee0dcc1df40718a220edc3a8863700021d3484a80210aee043c04f88e909421d0a001c511076e000c25692ef11d2043a001c5d10a220edc08780a9014a23a402583fb094e1ba436f801706f611c40a68071047a000c2d5806f087d000e3cb82f1067e000a038c3b704924d24038833b0439000e238814d049201bc140800311ed11c61db82430f26193c6d1443f815202aa137c26f087e00ea070c0e108e106360bf818d031235c225dcdcb1e46063c73f447f9dd236a4222c18f1cd508a600285bf04523db42228da484531e9411491391b6d10f624484ba81b700ec06d90e9189110e66e2818d1b0102460108090880714442a38090857f3d7476782be87c3100c01d43bd877a103a1e8c6b123ae05321e4c69b01321cd43b1805b80b61c2480d43bda3ae48d420a42758df20e92138c025189e09c46f982731c1109c613882751ea90ec67f38fd3083a37321d6c44b074b09b4793405380a600921cac73501310d861b893b8829b10f40a6803a84d30e1c1fe416597ae0732071c43915ea00ea048c09104d20a22048c3b50e5e0d841ca83750776303c993816501224f3415980e2872b1cd404c836589b60a221b0c289290a091a19ac3e100750c0e267850f09990b960b18287166e0092156c4f3007509e6240847e84a312845fb402b89c61be42ad802a84431be40784135a07a0c0c07840df97fe473460b40db9ade39dc2148e7a8157055401f407b9ada358c6b388451ae900ee17280ab152e))))) (q (q (q (ReplayFast.packedGroup 6 0xadc757425f8df2091e81190270473148485a4237a62e0de47dc8642841f4a9c8c98d7f2141080e7f38dcd056e3f4a0ffc3b923864cb48c841ef865e3722081c641020507b639f926a839b376c7f882b71fb906de2dd85c11f9d0686002943d008236da0b2c3730641058e1b392fa827304e42b28f85077633ac95681d70a0205a42a4415f98a6338405a415985da364a09cc56507763d440eb816907dd045e7998dd90336060c0c78fbf1d8a3a1c9a6813f06e6045a07dc33d004a19041d140d988e603640c7817b1b0903662968e4e81330ea401240938126364a048cfe3010a3ada03dc1dd1469016e2f88bca80570fe4087402181b2016c04c8091004a00840f7805b01b20bac01583a1050e520c07d85a706ba32540b1402181320084048802501b20ecc02d802b03da076c03d815f041e520c61381b681b3073401580d90636520c1b580fb80b600ac1d08287013200840f68091004a169c65182f902c503660e6809901f6058c143802103da02440128cb701b2225207dc05b013202443e8802480b7068402d40d9910a0a9a061c627002d01ee1438099004207b40488025012e02a406182de8057026401081ed00f6073400b802b063501ee14380991aae058c65b8895110a00840f683ab25260a3406c8091004a0ecc4bd8ceb06e6083c09c807a81b30a1c04c8d5702c632dc44a88850d0e11340ed802103da0eac0488025034203ec10781ff19261cec31b8ed904be03642fc869881f702646ab802103da0244012823702b102661448099048e05941d74099851203ec04c81cd045e0f2204cc28901f6024411c80248123099c04c82cf06ca073404883bf0512152c10180fb290a4c9c05c82f305c90efe1b281cd01320b3c20f845906ca073404c82cf083e240c1df83a0883f0d940e6809103da02641678267083e520c6ab828705ca058c05c8cb7092622549e182de883f107c6ab81631c2a0a1a20fc365039a026416783a1083e0b2c6f18162883f0d940e6809118b90efe0b18455050d0d961df841f06ca0e821dfc41f004207b417b8d5702c6005c14382cb063632dc1b583be834b01dc0d2441f85120b5c1e4cb13075d0d9617b83af002e230418d4099864e0f2404c81ed00420d921e4c41f03b60c9c1e4441f86ce0b6431f88d90ffa10ec283927e80571b5c01583ae87bf1b5c2ee43cd9ba20adc7f543ad87c23f821c0c6d706da21f41e6427b84f6043217dc6c327150b363ed89ef12d1086e17589830456086c9a591d3209102362d0808d18e105de0bb87c9098212f475741bf870e374a07bc0f71ac106a623286b304dd03f607e80eb003613ec0789485083d006e0d4801a8377078451d41a981fa03dc07f8d6101d603c40fd82e907c236fa0b3cfd51fd20adc6e7401b80360e02049cf1f065e3c1200dc22f09ee0ddc00d824d049e470c918802d8842108a00dc22f059a06a407e801b01d63dfa00dc61506ee13dc0df822b217a059c12292310376087c0168fbd193e024c00d808b219506ee0758045075906a6307837701d603f40dd83df037e260c11581a90f16091417d87d30a61081e505820687bf03ac9e9913b1b8106ee30a860f045a03ac5e8826102be08c40dd42cd87be0e041bb822b269e37d42f785ed093906ce126824f238606ca117c0fd01d6246c2a5822f1dee0ddc16680f08847363c6cb82b11b21107e2a58164875b4e9463d41fb83c228ca0f5c3e11e2106fe0f581bf03f6211a07ec0fd255a1c241d643df85b63c3a07ec53f01fa0f7c16d81da87bf4ab420f838081fb0f7c95680fd070303ac1c043df81fa0bcc1ef442188423c2415b8f1488430bb41978f0281fb107c16b80fd0049107e07f92ad083b1c242258dce883736a401d8f8a883336a41648f8c882f321c19d440980220ff2203c2e90219100e51881e112bd0fa637c80dc87cf363477c818b1d1d0f8e1f18ec1030637521f1cf27033a061c6c443c7914650a476843bf8756418a1dbc14d095a038a1d8c2ef072b0f8414b439395322aac4698aac872313b44b1438f946a07844b1436f8216028203ec41700f90d0620b83e8867f105c1f3433b882e102219bc417080d00ee213803a865f10a401d431d884a00ea18cc3e300750c1e273803a80eb01d401d42ef89c200ea176c42300750b26210803a857f107c01d42b7883a00ea158c41b00750aae20c803a851f10ac01d428b8c0e00ea142c399059109de87282be84bb0db41974027804e02420f7c37703dd057e1bc815e833310cc0cc418182f2060202ec05d09f9096e356825c847b468c010422988061d0210ed2dd0041081e2378090819f033c22641f79a120082099c403284d013e099804e83cb0fcc13741b782c60e842628286836748c407140e181c2135a0d3c4e9007503ce78f8e3301e6371a0d0c7670ec61a6c1ca40cb8196326a0ccc03f09ee441a03bc0770075064e01d84e126b1063661c89d882eb18a40ba41818382050e8bb83c6827b026c1614121836e05d401f4019803206340c940ab836202aa028c8e300a2113a085c6090075027e78f8f831dd101ee2d5828e80a3024c085404b94ca2b8451d4019833232740c0818b1ad5000e028807b0096123c001801904de0cdc0758267013e00fc07084d704860014090812f1b6e04f420b83f3126d04f65df8004825f062c7a18eac8243) (ReplayFast.packedGroup 6 0x2264419877b098e0c0c28a88da85fb06ec4b4412986ee00a411c84570c35002e5f2800b02510b4e1498024859f050c01f428987863eba123c55b206a1d5a060c75d01820872117c4fb045e26fa0f4c3bb19d632840b481e8845f13ec01f84f5045e1d74060c6590182475421986ba845f26f420889c4844f0b542848ece844701ac0714213821e315c13741db805246fa0d3c3e31e4d04be85686770d5504ae0718d290299049e2a28f58822700a430d410380ae492c322409d806a01f202ecf4d1f2500a601485c90b8e170c2e286150c2e001402e809d2386024410181c500e20bf482380f50d3e29dc099876081ef0efc78240f5859e372a056c30f1b4902762e48029048901762e3861700ba470c040409182063e2a040c3cd1fad017601486150c2e172400285c70b8a16b47eb8f7d28ae010410587bd20d2171480c85c32026172400281f10b1e16b482390170bca187c02e876d1c761afc192901b1fd61c346324079a8b2310203ac04107d5015613986d2807700d404e87aa8053091c12085c90b8e170c30a8617000a068401481c50f561ef483482130c2e18542e38241048e1724002803b00ea00a42e282030342170c0e287ab0f7a41a402a87c510220adc73c8499107e088c2288081045e01dc01f40559b6e3db47e2864515ee02b47e84029807601d42e48005048e171c2e28617094a00a46db8fd31cee3ab4089902d02fa04a407e80b0805300ec252840100ea172400285c30b8a185c2c780f700aa403c04880291cf90156120803b094a03dc02a80750b92171c0d08005048e171430b85ad0f561f141ac881101ea01e40bc808107d602c6247850081030204058828880ab015c02a8e9e81eb163c2d680fd00ee03d401f845107d60c9470884991c6d03de01d80750b92171c0d08005048e170c2e28dc91b9a35bc6c087ab05fe126408987c30f4204aa01dc5c90b8e068400282470482170c2e286150c2e164c2d6808f025e049c01d8dc91b8a1eac24887c510220fac22880810162076c144869f045e372c01f924f01ed00ee097808f00763dd47fc87ab0f7a41a43228ffb249e38c44558773064e17a48558ffe825f023c7e58fcf1b6e3db43d582730f7a1f1483483590c8a3f449278e2d0ee649842f481a71faa4434097408f811e3f2c6db82c91f89023e047803b056e3f7a047cdbf0556371203ac1ad0742023c03a42238b92001412385c70342185c2e181c50f561f1440885ad01620faa03ac5c9000a091c2e381a10c2e170c0e287ab0f7a41a403a803e838b0fbc7e74075848e09042e386150c2e084c30b86150b8e091c1208075061e1914167918f0536089c11185e9064e0b4c0b3408f874206b42e485c70342001412382410b86185430b846b038a477c04741c588a216b424781c5061e0c6c3e58645059e463c14d8af71fc63f1486087aa8637203c87683eb0f563f3a0e2c5ad1b6e0714109408f84820e846bc85c30b8e17240d08005048e185430b808f063637248028212863735e403b830f06360fbc15b8273177a411c7f2431b9d5a060c782430f9eda0adc7b742d38b26191485582cf859e3f42109cdb71b7e36940678af7015b0a6c8c7408f8b8e170c23581ad0c2e14148ea808f074217240d08005048e090430a85ad015a03ac217813f05ee082c61c87bd0f8a41a41ac80791b7e2bdc6d240ad8086091c2e18615015a04fc18782130599097e1b28f28848f09042e485c70b86171430a86170b5a00147c58f9b08363e4c7b48da90206129475080291cd606b412381831dd1091e2528ea11f2e3e2c0f889c3254e3e7435f85e91b6a119c31d858c805312640be80288433362c6bd817b1ad1049e6e6803b1ff903de03b8dc101ee36a2058c0810482172430a8617000a02c4133800d0f7a41a409383f3208e033a093cda9056e0fcc7c640cf819e36fc6d292111b95033e15b82cf0c8a3dba058c4510b8617142c780cf08a602c447580b3070a0e248578dfd05822f72058c45308a225fc05880b30791040e6d482b71f1902c619290e7016203ba067c3f307dd020630b85c70b8617142c783a3019e04cc1b981270102040c10c40818b86185430b858f0766084c8c7901701020862093c0cf0b8a170c0998126820711442c785930bb2040c38591ab0dfa059a0e6c4bb0d3e11fa067c3a30482170c30a86170b1e033c0e6821997960fba0e6c58f0b261c1400184510b8e114c3208639039a059c706943121d107362e285c90b8e073434f8219000a17a42c785ad03e200343de906908ce1db435f8ebb010a080a10cc58f235642bc1d741cd800a07c400687bd1ed216b42f4876d0d7e3e6a067c3a3048217242e385c30b8a185430b858f0b2616b43b08705039a190431c80cf000a3e9c7d48f6b03e2003435f85e915f1033e31e86150ec209041ae86170c021a7c16980cf04be091c28983a70df20c6c1b5821911a1091e3009047048d097e2c8858f0d22097c5a541cd87e607321f7cfe3056e37221e4cd5f056e381a1dfcd93056e3c421d7cda7056e3dc21d1c61501410e8630b858f23550dae00b8a2482071a6c08143659d7e060c6e8433d8d720b54071432189f6267421b431b95ca355c5a542f983ba28da179c099206d0b9626a864100490b7e7d58daf065e3eca167c2b71fc90a9e3f39440851b443c7ae8352850f)) (q (ReplayFast.packedGroup 6 0x4c1028f110092364c1df82ed1e0a3c7c12593d7095a2fe408985f3000a3c9413385d71dbe16fc67083270f49012621d93d701263c1425283be8027081401681ed002610ec9eb804901e20f6c21d93d7094a443427b4049840a01240164013840a00b40098049856a13cc04283e2802700fc102802d002649a40248043000a07c46bf80e30b8642d40ed8bf90226059c07a82670bae3cdc39f87450406309c2df86bf0a1a237427d4013807e0044102802d03da0844141801305be064406d401380fe07b420d843d007e060400993d709421372141c03f0302050c2548011002a092c071808524b6182c5d883bb050512a6670834304910846102803f005a07b40ed8bf9022617cc25284bb04223cdc0a187450952209405680910546386c27d44a9a7a6309c4b4867909f50ac60c88d6e840b0ac4359820501c5025606381dd012a28aa0b4c3bb02d21c4a102c1ed040a140431b8001087a106c03f850922350ac66bf802c840b1acc01681ed08764f5c071910d07d60756174810d044100b60ea81ed005a00fc15882050d66038c25491c3035a093227acbb5081d12a635981af09520dd4384844b07d512a635980e323861954384824907d608ec9e9944a805b00b4158c20503aa1acc20380e2805b08140ea86af08521acc158802d09ea13e407891c311420b0c6e084a889f30754359820505620ba401644f5860e00b2158c1d50d66081415844a992da245c4c742b182f2050c18380e28503063c0bd8d86840b18dc0ea8001085207b421e841b00fe444412593d70b9a209427a843b095a12849e980f10a6618ac33782050286075c15883bb27aa0a02102c12d040a12a2158cf6103ad075615881ed087a106c03f850503aa13e42e190b503b62fe408985f304ce3cdc6bc873f0e8a142c0b380f5015a080c38a8071048602445f0850d834248fc002450b8496446c4128c2724e913e628580e3007e10ec9eb43e592c20f8407841d5856207b40ea8e931e220efc6c98f0505da444478f8e5b02fa06621edc0e30b8642d4154c6f902cd075628281ed01e210f40ea82b105520eb618e84fd07590aa628281ed01e210f40ea82b10c6e18042e190b503b6044c2f983e5253e0aa415f84f909d20f6a285c0e322224f5c88d83390a13128400984dc8a0b13cc15884f501c50ac615892a701e223841f984f78df20faa183c2e908a909c637c9008820304040928e8083db07b428284f704e2170c85a81130be23cdc23d830507de1cfc935844f060e03c2138c1ed03ca09c2282c1ed0a0a1acc283c40704e114160f682b509e62f2c13841ed89ee4f5c217845908f607b227bc6b309ed0c1e37c8403060e0e3c19a8fda89fb042c17e44fb83ce255a27cc2db12ad13de276814c89eb095c88d44f38d660ad408942ab8d6642d2138c2ab04e113b647081e48287050c8ac4305860a3c72274c31d0cee0bf218ec1fb12c10afe5a2896885570afc7e682ab1fc10afe13882bf063a3f12273c34b12a510de21b808e89cb02641e544e19eba093226ed03b0a650da61b48960860f0bbc1838aae85630ad45e542719f963f7c1588ff6824f0a4c1384021824e008209cc1390041136e864802089af47b401041e983d20082190c321004108be117802081830304010419983320082267c9510041133628b80208497092c010429f853e0082262d1bb004111ee23d8020855f0abc010432b86560082260cca1004112de4878020807300e401044b391f200820dec1bd004112c659980208957398401044a791be0082251c8eb004112767c28020893334bc010449398ce0082248c6750041122e47a802088e72d8401044718f120082237c7ef004111ae842802088cf3ef4010445b9ea2008222cd19f0041115e956802088ab441401044538b060082227d179004111368d18020887f1bbc010443d8aee008221dc4f7004110e627a8020885f150c010442b89f60082214c75d0041109e2b28020884b160401044238afe0082210c57b0041106e2bc802087df151c01043d38a8a0082182cf1105563c120c6c18d13850af678e8f11057e3c7a15ac60b00063cda028c62b00a10a8616a810c848f1be41234253a612455c04e418d8d36094c34a818c84a70ad420d803f07a6043c054810d01721a6c6ab8adf137626fc2e7830505760af41ec843304a640a41504305807e043c05489bb0b9e19dc7cc42b587a600fc08780a9021a038c232869d056a0fbc56f82bb057a070c124824d060a01321f7c03f021e0f4c071846511261a721e9c10d05aa0f4c4dd89bf0cee35420c6c10f031a0fba20dc03f021e02a42e784070835107e1e18fac88373e34206c9bf07c226ea1f7c9491f310a860a38171023a0da41a989c706ba0a821ecc0210a8a17b41ec418d8d3600fc054818c87d73f546e7832f20110f9e1768dce87c7095c07141418a6610340a043cd8082483a1e4cbd318e90ece7ae80e28297052c12443af821a043c1d1c08b27e10e8658b86b6870b1aec35c810d021e0b5419e814d18ae13e4412436ba4a6043214cc89710660c0a10ac10d01aa03446ab83790c8606bc14c93a322c208521b2c25727f90d666c981851b5d0a168148284864b05440a78ad9078a2b4a18dc245049a012413f42758e1209d2187c6f9034d0b9e173819d18290b9e1f3818905cd0bfe2ae875b112e) (q (ReplayFast.packedGroup 6 0x38c038808102ce17140ed86b30dd603d40d681c50d7a08fc056832d044a16e41e18f04809f10ac13e807f08764f243c591ab0ce203c419f86f902ce48c47a7890120da17440d7804f0dd60b1448981470d8a0e2c1ba8427041205aa1bac479071d0cfe078843b279222b213ec42b08760f4c214821583f2108a0f4c26701d62a9c13e81e9261622744038d57042a0a545848a5c842b085400b427d884e258454c80251aae08f452e8aad04fa025c0874207840e136a184c4870d86133a0e6c17502f607346c041599e22056478f42c79d323a32158c427086907360e68eae8043129c255802082d30eec0b481d6850f3ab41438d8084f339dc6b782b71cf109a629a8a710daa29e2118cdaf1f5a0bb47d9417582ea39ea0d1c3f70a421be416f4057832a015a0bac1751cf1021602383fd0b2626541fc8085021a01fc0338bcf08c610f4023826903450216042858f01b108361f992a707d507c62ad93230e5507361768eb48373109c21141b7858e02820d6c1c501c6001404881a101ea07c40db82730bc213bc8cd86bd0d7e218c10187770b8a0834376416b8d120092092c2f9137d036612b83fc802704340718385249e004c35a409d8856043c053843b07fa24049fe81ad03560dd463282ff089603ac1488ec31d0a40946eb902d1ec900f601a8004807339ec0c78f1e805f10e4215813f085610e4017809d0072036408680b9031a04946d48bc7000a07346b7805702d61a7c2dd803d04e60b5421982410f5636fc6db8da50f7a1f142f583cd00ca44f44088497066e0cec19f844304f10496215818d0872049206cc18d027e03646d4816b024b04946b7416b8d46371a06cc24300af36bc1588d92807310ac04e818d0872015c09f80390486065201cc42b0872015c8ff813f021a027406c803901c50366215818d087201ac16a869d01b2000c0b5821e80af10ac04e818d00ae0c2423f41018202391c0c78e8c820305f40c18e5680af0c24215809d031a00bc21c80570372028206cc6710201015e092818f021a03ac35180d9000a073478f803504820b5402b80591db906e608680eb000a073401a82d500b239e204ec42b021e0434045829d085a10cc35a803926b6007c2fc837b04620aec0dc80e8806b00d43d587bf01390a7630c86b50542038a0cac0d91cde066c72d40d9831e065477b403980724bbc026402f861207bc08780d9005e1d8408bcddb1d12063c79a40d98856043411980d906f60d0c30c801f0d6a0b54071803901520132017c439085603ac001810f03de0a74184823301b20dec1a183bf005e0114451801f1aae1a5416481171ae6040c73443bf821a07bc184842b0872043c14e808b000602d406082c91cf90c262158439027d0a766d58eeb03060c2414e8ea283df10ac0f742c9824a0b1e16c8024853b010c6f241ef845e06320e2c29d03de0714163910707a64ff40238d2505920efc21142c99b9207bc7f182c91ff10efe14e81ef038a0b1c88383d327fa011c236852f1b9234841c38fe31c163c8407c83e4858f372414e81ef038a34841f382c91a463fe41ed9013087a0efc16343db87ce0f6c6e482c91ff203c41f081ef038a0a743118e7d08763c840c7894a87cf07bc7f143db853a01540f781c51a42348c1c38048878301241b243bf808e47249fe825108c50e1e21e8365021e095c250846323910a760f78dc920060bb47f141ef87e60a740f79002853b0a741f99002853b37247e7828f1ff20bfc256900f254e0a7217fc40f05fe46aa1a2c43b08d6103c17fc58f08110b7e804829187ce3fa2145c43d00910a2602482838a020152125c0af0319068e2c78113023105d61768d6e82333fac6e882ed2015015602a810c81c340046e882c91fd501860e1848908c50156212810f080e053402a869b0d6201846e2824b0506113c412808b01d63e4c78e8ff91ff603847ba87e104e60f0c00282431f610386075823f1a620014a1e829b05b90186087824b04ae101c0a691c90152209420c8061000a038416484691b9103862348fe280c3092c0878283080e10640a6844f0486046402e82c9083e3c4202ecdbf1b26018420640558496043c203814d104a411c08985f301c2090c02e81750832001402a82c900ca369202ec24b021e101c0a681130be6411c41280eb1ff63e4c6e28ff91eea001402e82730fc105d60758419000a01541648dcb1b4a068c6e4405581d63f8c6df8fe500aa3dba070c10f023206340ba80e0850710bc1e983f88497141c02d808e8423031c36a807a8373109c124824f0372437200cc8a3003107d62f8811283db1354057863d018d056e1c5839d179e0a44a1840db82a2053c5164049884a10e4024406185f20f8426540499e5210bc211854f084a10ec024840709a6036c20689bb137e3e4468982890df24c2c1e183c11fea225444b8709101a0d140fa88330ef20c9c7588f73098e1cac03091ad090a120c14587cb0f9e19f43d382ff02b5036e212843b0092132c212843b0092101c06d4181870e0fea06dcf291fd60f8417c4049884e1094211842f0a0100b6087810d0116000c05a9431081e0f8a009c02d1afe004c01681ed040a446c07181db17f2044c2f982671e6e1cfc1018091019e1f2c876850d048601c41b8803f07860122067c0ad01ea033c3228db6802700b46bf81ed005a) (ReplayFast.packedGroup 6 0x2740e084e91a9d027602980f10df210ac00980f30226166c0fa80290472411c03f843b02f2059c0cc8fd9079e02744b4853d203610f4104405381e610ac00981130be607d40148239208e04a421d80d901220a1c0b380ad01ea19ec199805305b2030c37c8b00809f004c21d842b01e600a409b823903ea04a4027413781b2024a079c42b002605841b780f302c204dc215801309fa03c422b86f90e120b7a079c13708560ba422a840701e504de215813682c310ac0b092a703aa40220b0c16101e209c40b0842b1e3e11bc07941619fc210ac21d817901d63e546e380e3021e01649188083000a00ec0e240f388760e3c078801309fa0eb48e182e9068a35fc0d78eb51b8e3ddc0798fcd0632220208ac11512a504e6213886e809f013c078409381ee07d4049413782d60562093c2571a71028e7ae814c813b0274793408fa51e19dc33c8a5c80a71be4387404786f210ec83940438146011c06980f10146332402184670131011e0298047155a10445534047808e2a92029c0a308ce07dc2658371013223cc55340478092011c553841100a6028c069808f1549034e0f38960811f014c55380a30996109c21f86f91aae101c069820506e2057430086b5011e0b7a069c053008e2a9c05184cb084e11c427186f90ab60dc40f49325004a0f7c3688405015229bc25789308147004c4dd40538852004c0298a1900862e7a029c3ab00262a9c66489ba808f10a4556404399920eac556401980321ac4024800323c2006435880130bda081c10e802f0a01006600191e107de17b40898019008610ac21c802f007e04cc11484db062e0dcc370843d021e043404580b502be005419c91728087010c00191e1003217b4089868f0d2a18c40238bdb23d1011e12b802900060ffc98f837b0a62034c9ee40438bda000c089810f06d604341908047016900662f681130006478400c81330452136c374862f00860914029810f1eba3d2a029c3b500060fbc21e810f021a2fb41d14043876a04cc001830b075d00662f68113099a00fc00191e107de00bc22780430b9208fc10f831b0031010e00191e10bda044c0178121000647842f68113099a028c02980431f0202d2051c4cd13e6479c122408398ae10e4412406d816a50c487c40318a0200bc036804707fe114c22e80b7006205c41b9824d045609ea018c42702722fb408681d1183e0e340188083064501b62c7821717e209241b9806d02e2355c86e408f800e3d4a00dc013007e08bc24e40138026028c09b8013024e006c0c98619011e068c38484e106ba058437c826c8327004c0c9835d0c32138404741938326068e0098619011e0ddc2704193824e006c0f080130c32023c27083790326049c00d81e111e5064e1be83a7102a29a20b0d08f11e504de22b812704ea006a04ec09d1c19049e09380f08037006c093c01308560dac0868619011e08dc16a86b51eba052a07cc41112e9006e07c808f0802006a07cc0130c3210ac137842f07da12444af895301f2150400980c909360094665895881f325ac00980a3885212da047c01308562dc2009c01301461094093808f029a1acc24990ef01f1049e1f991c30026028c13784ed0926103c6bf85cd0cba00440d89303026e087c12440f98d120b4a062d0071fce0bb46e640a38026031402a808f029a03e402393fd093203c409380a302ee17f41af40a38e1203f40b0813706ee417427881b501460d3c18d4127818a053421281db01f2015404780f1008e4ff405c81930e1203f40b0813706ee417489b81b50146179c18d40fd86121c7a07cc08f08820532062c0c500aa50a420740c5818a464c1f9920a818b015427a409d81f2373a00dc55b07aa258a009c013003609f4093401b802610ac21d801b01e202740d180e2813b03c437c81ae8037004c078801b0df210ac1f98179033210ec04e870908ae0c74201838f07c20cd47e2409d8856059a00dc16b00260274214801a813b0274009842b087603149eb8d5d09ae006a062c013085610ec1e98215024d027621580f6809f04b479380fd058d005e38485f50e0a0ee40034013885610ec0098017085207e411e40178856101c0878013014e10ac21d801706ca0ff4290809d05bd005e00b842b0876004c198810d021e022c101809101c602740b385ef0e121c14193845703b2168435e86991a62020406280f5015a24a40e24017809e004e215843b0056004c02d8017035a080a00bc017085610ec015801300b60204368842b087600ac009810d021e022c359907d279e02d20d6c42b087600ac009810d021e101c0d68429010106b62e2808b085610ec33886eb236a0de42d080811a0a106c21e86b3225a0e2c1ce8ed927e1027621584070876013c04e82031fce37341b282ed200d027621d842b080e1c5400b81ad24620d9404e8230835b0de4038412781ba1be400d80dd085610ec0d78127074a1c2422b81ac835f10ac1a2820c824f006c06e842b087606b406e804f085610ec1e9842708ae108c384816705be48c49fe86b3008e07141498127004a0f8465c89a10daa269a0d6c31d071e156c1f083d4803710ac21d816b07d206b406e842b03d6006c99a8aac835b037478883e1134210444d3416b88560d141f98092809f10ec13e867106f210ec13e93c90f1610ac8d584510d36013c08789010122)))) (q (q (ReplayFast.packedGroup 6 0x240758036806b399c0c78ede801b0024075807d0f0643b47508ead1d3e00d4129800d02063adc228826723c23ae2020c041009a00e40a6404d80a601040c680498c320022020c0330092066c0208e92809300cc7538041821a043c3148194806700cc016818303123bda016c039005900de9258620806700dca1e803301ea002421c80390306014c9268e5a807307bc0044037801200dc0f7802d80a600b400440378306062c78e817d030600ac72d800908720164075807d0f0643b4029813f00120bdc18b8313000a4d4c10585c10b7e401c2198fd2805736fc0048053021a3c44087802b03de00b65b8818c8057060c0c78eaf0c5239e2005c08302990026203800900a6002c0c6802b022600b415a81c5006e031407b40378012002c04880370006355c0834037801600243b08080805b043c02a800b0056411c01b8039005a01fc05383d3022617cc2cd80290012016c02980050a7206840678279238a1f2c10190ed0b7e1eac1058001038a0bdc22f8140807300240484037801200dc048402d8056014c005818d0012090c07b802d021900de091802b00a6002c0c680370486015a01bc005014e02a402a800b0056411c1e981130be6002402d8053004a09cc00080371fa2339c7e7845f0a662e6c09e808e806f0014228802b0016044c2f990470012170401b8075101641a4067403780aa014c058402b8012038a005c00901c6014c141848f0072002c35986b10d3600240758f111f8a3e347f18fe5021e01040028243047e04346df8071015a00dc0158946808300247e285b91f1a014c075804100f20b7422882a5054600fc7178f6f048200b6038802b830a0644143862904f1002e04080098012002c026802b005a1d84024404d801243bc005805b00aa013420d820500fe095c015810f021a1ad41fd84a11a8a056c299404d801243bc005893f037e060435c842f0212092415d81b90289002602d825700fe101c0058053021e0434054882500c2063435a808508c6070c004809b00d2001c1268249009a0dcc2258f5305bd0216005810f104a014c030818d0d6a043412b805509422e6c06c809b1d390186087805b00fe101c005815904ae01540298061197a118c042941b03990186086805323660464004405b80aa014c14582828017016c0298061007e171c076805506ca183c116816909420a2c3118161021e002c61d846282c3171c0b0400b8b8e03b402a83650c1e08b4250828b00a6018401f83f502d212b4247862301d6043c23183990716342c5e2800b1902090c18f827e82c3043c0548dd280c304341e0805504ae47242e380ed06ca183c116828b0c46043c1c380610e8e0466033833881db0d9402a81130516128403f8119095a03b426b84a307160e1a076c76101d9046618682b481eb090c0a640ed80a60a22070c0e101ea180408c81611ba20cbc7eb92a720361c44076901882c303d4300811901c217ec6e8832f1fae406c8068153809e1dba07acdd101c23afc80580f50c463a0c1f98feb02a6406c0b085f30f0e3df20b0c03b106d054e1f98feb007608e207ac3f30101038607083f32002402c1478dd08033006412d40c5815e0b9400181ec80c71be40f8405d809e050a01dc03902c203c201cc01305060154200803b01c61284145803900c62eec5e4805d0009018e200803b00260a0c1db80c50402092412780391b8e1c448fa82908073100401d80130506015407184af02ea12841db80c5091e0a2c07582ed1a3e347402e80050072002a02ed0ef08c6043a01dc0130506015421780eb080200a40b4809100ba01640a986b3021e071407a816b007e00ec20282510aea3314053806281eb043c086816900ba0adc7828401002618a41438183081901760b4840101d6004c141809100ba03d4024816b88021a6c35886b30976015c0e282430482001405682730f3d03d602e8bc902d236dc200809100260a0c02a80290c1e08b4217848f051600fc228840502a61acc08781c504a215d49c180a70b7201e4031c4eb0dc6087c002405d880205a4048801300c600fc202804307c2277416589ed1aae0172031c16902a6100404880eb0d361ac4359810d021e03d40e28629050e0d640318243048200141cd80ac82d300a40b4825707f505a6009828300aa00a4307822d0516043c65e81c100860f840928c6882c30f840214131875604c451b415380260a22064c21d019104c637c84c3078a05fc66e40c9947a004c0648a35082204942088013278a0dc44e940c982a605841d580c9199228da064c371085e015423d82f90bba05743688601097212d409883ed14620324012810f0b560434035814c82c30154009803f07da131421281a9053d054e00989ad14560db436b85dd146d026604c8467211d04de6e78dc5097a36fa094c42702d10406080821881e70d5c8c888af0509032e0a180ca813b014c009809c8013070c004874702a5030e15681a48127089c0a64053809e137c281404f802610ec215804f0356014c0878085012606cc0fa8091078601c2029c04f085603c402986f90186115c3848d7f05bd030e078843b0856013c02980c3028e0dd2061cd7f02b1014e21580130052013c0d5843b00a648c429c409d85fa0e3c180831c80a7004c21581f504720aa4078404f8856004c0798239208e013c02980f10df2) (q (ReplayFast.packedGroup 6 0x41a18009004607bc2658125087201ec01b8147001a0c04057400d8012030400640238062008c01cc0150006014c35a869d0495000601c8003007a28b400a800300a600e40c6800106e2132c00482f90ab2138c0b8860102a21bf4759843900f61edc843403d80a606340ee801480730124000c10d01ae043c004805300721ad435c8001007e07bc0d4400188520024086810f011600540018001087209bc064803105f20fc40a78094800318dc000800b021e238c08680150006014c1098211087a106c0b882f91d9e166c9e483c9050214cc192848d0236394201cc00300a605c400a818d05f21c2422580db1d79003600a80030019002e087800b01c5005600a8d92805b4f2438b4015802a008e086899d0009006600484390772170c029937d05820e5c131835b0cd617bc3828747162a3d5a00ac0150032043c086808b005a0024011814d04de01ac62b83f10295008e00a8019021e0434045802d0006020c11180e301d2434c01183b906b60e5c3094023821a043c01680830446038c8698536802b043c01680150146020c1d940158032014c00a818d004609041734015805a0024359801508490066087810d0116000c02980cd02e208ac029810d00ce000c016803102de047c087808b019a05c41dc88e30c6e000400c83d300720b041cf8533087a00f404f86b9014100f60168023006100e608780830542038c35683d88033043c0188083021a022c00180cd006e0a8400c80e2806f000c02981710772228c85b806c806311ec212810d021e022c00180cd00ce18a4004805323d205c42328c570772048426782f50e7e1d841e890b70d66024a016c10f021a00b478e8d930062062c0cb8e930c52396a018c10d017200b40018053031a00c4064403580862aaa016c009005a10b4002402d821a043c0458023001200bc00180e304460a841de90d301d21a7479389830cf5008e004801588620012006c1dd146a04c40634003801a122c01187610006355c34a81b7011e0052011c00d096600243538129091600e42698d57055e10a4011802d006a4b4c1b88025006e34ac24087ed151100de3dd8a5e806b1be4011402da5de0032011c00d091610a425980090d4e04a401c84d3055e112c1b88abb06c62aba00ac00d0d4e04a4384844b1f45003600a83ef0012003420d810d021e00b40948257014a008c33686190679008e006810f005a04a4022810d004618a4004802f02ca0034004802f005a005428f81c1055e355c1f7841b021e0434068802303a218a40948045014a00d4607825700a600fc9e483111d9e08cc07192f90dd616841d080fa806b0e2413293d1011a4972016c015001a106c086810f004618a40e880d501a2002428f8053007e355c0e0815f02e60474016802f010e00d434a8709022e112c29d80a0806b1adc31883a0805b47f4867402380a6003400a841b04be00fa006c05300120abc213803500460cac006810f01563d7409f8c4d005a4912011c023006b002467582e1025100b6004805306f618640878c7d021a322c92c4023884e0cac00482af00a6338405b812100a6314c670800906f60bd430c810f18fa02d200ac44f0012008c01780350012008c02982af037200540948709005a10a41bd89f30ce2112c1348fc0805b113c00480150252008c01780510e12014c157813f037200fc3b08003005a0dec4f982c9089639d2011c1b9006e008c00a810f016a000c3b0803d006e0054011810f016a06e400482af0082315c11a86b301c63d7400f4041884e3434600908a807b00dc00a8023021e02d402890891db100de01b8009006a00f422a8127053900f6029803d19c234e4086403d806e002401a812904ae0a7201bc035006e043468285991d9e001201bc00903720abc21381c10ec21cbc09985330dc2123201ac035021a0354435403580a206e400482af084e070401a84290d6612540868ecf07c634e201ac66d0e5e0414299402d8382109c397853300a60024157813f023e0402015c69521620ee4306400d886e002415784b304ae37aa002c00d005600b40028034805700140a6802d000a00346e2802b1b02061c6c9402b800a10dc2e38053005605c46708453089d00ae015800d000a0bd46d280650bd600241938347026e105a01acdc51b5e067c6c9403389c63ffa018c16d1799001601c800d000a3604018841d1b5e002421c80531b2605ec6b78373027d00c61ae83590071001600280390892015a002c00d005600c408780090c32090c1208da500a606340048433034200140328db71b5204343148d6f00661f2c57b8f5b05361a546e540338b82203c8768073068100c6004843900a6038c018810e801b00ac0048053008200b40268439021e003401980e30063020c01840338482090c087810d0c5200d42f581f300ce025c05c80590012014c075943d00fa00dc3c18781064e41a489e817315ee0cec19b81110ab21dc42238259011220a423e86730206111471a400d809a0104019802b00b2002401e843304860014a1e8241001900f6019802d009a3a4c0c78e4b1d42043c020802b00b20024075812b005e3adc189803c809b00b4019804d1d660674749404d808205340158009009a015421783d31e96043a02ac053089e05c2026c2f5064e0d1c02682432879013607580371eea0d347bd403780b2) (ReplayFast.packedGroup 6 0xae00089528053001c3b0401b800612c200cc003087d005e3978c6a802b0dcc10d4013809e113a003c0010006004c00b801903ce00fc24e84d30036005400380dd007600040a18475003b051c15840198006007400b843f003201dc6c940198002001c06e801300322f5c4d940198002000c00e843f000e03740098019002a005c1b982eb03fe27144d883ab05a2091a00ec0030026007401f801b0016127200ec007003a19c41348f24803b00541b99246803307ac02140158006005c00a80070032006c21f81e715122a041b893c48033005400989b5002e01dc0f38d92802f000400a895b000200640098143002e001c06e8cd7127500660018001000e0eec0eb814701ba00140018001000e03741dd81d7028e11c421f84d3007611d200bc001000e25aa00ac001064e001c00a801703ce169406e4017802a0c9c37d801311961c241364015800600041b38327000e004c00a803f0036127426986fb01ba232c01d870902864c2c0f888970c0220cc1818147060e0b7a00ac001000e03740a886fd0006000400380dd002a1084271800508724c2c01d8298802b10bc002401183ba1872003c44d000700040018013084e001c02780f112a628ec51986f905b619dc85484771626042c26c8a2b272628d2003c0010006004c0038695084e039402780f10a9e149428c8523002225a41c1905111321dec00a831d06960ec495d8e411c7a257c3b084d90652258a00ac001000e4114008c0010006004c0038695084e03940088015017a19e40f08e1e802b0784008800701ce2972008c0010006004c21382fd000e0afc0e78e20800f0004001801301e2001c00889691a9600543fe9451004a454c4ad4015800204d2008c00100220b6c00380e701e2352c0018a7f03fa149c1e584e5074e098453740118006004c5558001000e2164078400783c20004001842700260bf402780f1000e0da40a390750229001e00081c90172000c213831d00260bf4078809d008e25643ec84ff12b6327c0124003800203c42138003000e00440218019017e007400a930b11361ecc0a180011a96037c4a240158002007400380110086006405f8017000603c4213814f03ba1bfc3d9889b002a05c438483610df23aaa00ec001000e007400c40158a9e44dc88b801480230004014870901e21be40088f268053006400880290046005c00380030a9e2ebc44d87b30396051c11580f280530004003801d81e2109c0f184c88033001c01191890002001c07884270286305a00bc0010172001c078801124190056000822b0772109c24f8353139a0d22003c001000603c421386f902863c9c38480150032001c00e80991992091c16889c8800f000438484271ea6005c00386cb04560d444e68c9f078e03ba00cc001002a03c437c842702863c9c38490290002050c00c8813135900760008427226e370c4e682b2803312fc9bf8cda800700042138143000610f479440158002109c4a940038002006421381430006109400e80150852186401485fb005900a60008015084e1094214801d0286000c1ae8ecf1b82007e0008390802b000400e8f5d084e050c001802b0be2267401484151b8201bc9a6812d02aa007c00a402b8002109c22c801d0286000c017802b082a3b3c037934d0156055484a89c3081650a41798c7b129500ae000802f003a109c0a1802a805f00042138425028603c42c380310f9a00ba018c001003a109c0a180030ba200c41bd82fb027e1bc499e90b1082a3b3c03782e302aa0052018c42706e60c5c0b88155119500be01f84e31e3900ae2fd8716803b0004213814301e200748a58170803b0004213814319fa03c200cc00100061404213814301e2109400c8305057a3f6488393fd0b8e124c45182ab0195006617f81e48023000421381428007000c008843d08720382008c0110032000c137801d07da00fc0008221034d008e0008220803b0004078830f000205348d582e901e2109c00e90f709920bbc657401d800205341748f5d084e005410781431195004600c85230e12053486985fb003a00443c58023099d0066000800301e2109c00c899d0196000400c8427274a453438480fd00470dcc09d4019800218041ae80f10a32148c00c852123a612d401190b507da057401f40238002006421380430c324a9c0a184250d620f5a00cc001000603c40118019007e05dc28c852303ea162401584b48033000400c80f08057149461e85870849008e3078619235605da00fc02b0585006637c8032800700042138171068e000c07840158002270c21380e50d2a252426482cd1c51003600086d88017013c28040098002258a002c00108f2258a001c1431961000600082a100090006086810f0116000c00080e900d60012000c10f021a000c004805301ae00041dc800d002a18a4451816f05e20a3400580290c2208ac9bf8dc3048a0e24426827f10ba0c7a00ac00d000204341598dc2801b000408680d7021e002400a801904564dfc6e18263001a08ec0a5801f0b8619ac23291e8801b0034000805304560ee46e1839706b60e2400a810d01ae002460d818d02aa47a420984a308b100661b98000802b0034000810d01ae043c00a800b0046002430c82410031008e000800906e600ba005c00b007100561dc841521a609dc1cb88bc801b00540018053021e))) (q (ReplayFast.packedGroup 5 0xc0138665186d009694a87a88037204c0284015802a09aa006c01b001a00c4026401b801a00ec0e3805b00b2009402591db22a600e2006c02f1376010c01a8011007a0eac1e588010ef231fc552873500ca006c023810b14de0e0412e836d0dae0034393402f806a00bc028403d955a00f401a805300860112017c371002200ba029c025154e010c6aa8d4b14fe26ec0ab8460808b011452e403d807a010e0e3805e807b014c3fe903d208600f41d4856302c64cac71080430eae414453f81470172448452e406982163c7a02ec01100b900160618004800f001c823406799520012032c005000e0e4a000c00122b1018600389c280bf07ec002405d800e3c3c002404b800e012a02dc005000e06ea02cc0bb0009000e001835480af001c001832a80ab000465640538b0a0012028c00101e101360738004809344a40024045a2b60012021cd19000901068bb8004807b0b5c002403b817e001201cc007150d00de0038ab2806703fc002403183c20012015c1e70009007e0038a3a80230b6c002400f8006108a002c001001e001c0008005002200fc4b4801f0872042c0158964805f0774153402d800e40a2015c37102b9007e0018470801f258c008848f001d00460038003009e0caa007c00700020044002803f06e225a4167889f12a61874268895b12ae001c0008005007e0dc44b484d10ac6257c8a98de3004a02cc09f805f05b209545748de71866052400740118022000c00083bb03ae051c23c89648023001c000800512d2257c008847313ca2582008c007000225a44ad81bd12ad00260038238800b000c24e8011000a007c00080f1001200bc003800112d2034c33b82b908f200744ad401f800e000400284d312d210e40158965072a034a002c00112ca007c008812d0562051c002401f800e0004008843912ca007c0a9802d0776074c07182391961007e003800112d2007c84a802505b200ac4098964805700044b28439009e252c1f080070002134c14b8968803f001c000804f09a625a400f843912ca00ac1ca894a8057000401583ab19922592015c00112d5007e000804f12760dc400f40118002013c49d8007000200ac4b481dd07ba000401581dd00220dc40188961000e000403f89690cee410478384e7074e256c6348f5f12b100c6000804f12ca00c40198025087200dc49e80f906e225e447685dc806f0004027896500622f5c6a5920d1aaa250c4a28de3099100ce003800113d225a2018c00100b900be000804f12750086001849c8017002c39782b1004200bc003816703ea0faa017c007047244340714021800607041fa84a104120082016c0010259) (q (ReplayFast.packedGroup 3 0x3400f4009801a00243aa88990fba007c002800d135a003400883cb06fe019c1b3936b09ca423c5158a2d02ae28a40248a32801347443fe400780ae0014003804f00c2042c0348f950066371a003c005009e01840858007000a003403089cf002204ba003c005009e00fc1e9800f0052001c00480610216134c02880630df2002c80a86770529001600280190029001600b837100a200ac0128005028e006c09c805c803700ac409401586e200ac00a803700ce077c3fe4015802e014400a86f9003a0c5200bc00d02f2007c020801100350056225870900563c9a001c1c1076a1cbc1f783bb0562005c00a845b00aa) (ReplayFast.packedGroup 2 0x57009e0004002803e8003000400280070042002438483bb005a0f4c0098051087201844dd800f098219dc0148147068e0c040018fb506da27e2004c023000200141e9801300c200447ce4001804600140048057009e0002004c00d0012002c33b8a328017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35044 : (runProg 6 (evenMask 217) (s35044,get4 s35044 0) p35044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h32 h40 h60 h63 h64 h68 h78 h80 h84 h88 h96 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R (R (R Z7802 u40 40) u64 64) u104 104),(R u1 Z3 1)⟩,⟨Z883,Z4993,Z883,Z883⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨Z2628,(R (R Z6984 u40 40) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R Z166 u20 20),Z3868,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1127,(R (R Z5131 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u45 Z2084 45),Z6366,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2803,(R (R Z7269 u40 40) u104 104),Z2803,Z2803⟩⟩,⟨⟨(R Z377 u40 40),(R Z4223 u103 103),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1329,(R Z5448 u107 107),Z1329,Z1329⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z6572 u40 40) u104 104),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨(R u63 Z3016 63),(R (R Z7443 u64 64) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z569,Z4808,Z569,Z569⟩,⟨(R u29 Z1477 29),(R (R Z5681 u103 103) u107 107),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z6771 u40 40) u68 68) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3351,(R Z7636 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,(R Z7832 u64 64),(R u65 Z27 65)⟩,⟨Z936,(R Z5042 u107 107),Z936,Z936⟩,⟨Z1827,Z6142,Z1827,Z1827⟩,⟨(R u49 Z2687 49),(R (R Z7087 u40 40) u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z277,(R (R Z3978 u14 14) u78 78),Z277,Z277⟩,⟨Z1154,(R (R Z5161 u14 14) u78 78),Z1154,Z1154⟩,⟨Z2164,(R (R Z6418 u40 40) u104 104),Z2164,Z2164⟩,⟨Z2847,(R (R (R Z7335 u40 40) u88 88) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z455,Z4408,Z455,Z455⟩,⟨Z1357,(R Z5497 u107 107),Z1357,Z1357⟩,⟨(R u109 Z2317 109),(R (R Z6610 u40 40) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3068 60),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z585,(R Z4876 u103 103),Z585,Z585⟩,⟨(R u93 Z1498 93),(R Z5828 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3417,(R (R Z7681 u64 64) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1024 84),(R (R Z5089 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1871,Z6218,Z1871,Z1871⟩,⟨Z2750,(R Z7169 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z310,(R (R Z4136 u14 14) u78 78),Z310,Z310⟩,⟨(R Z1196 u88 88),(R (R Z5188 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,(R Z6488 u88 88),Z2199,Z2199⟩,⟨(R Z2916 u61 61),Z7381,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z509,Z4737,Z509,Z509⟩,⟨Z1393,(R (R Z5560 u103 103) u107 107),Z1393,Z1393⟩,⟨(R u45 Z2337 45),Z6662,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3197,(R (R (R Z7504 u40 40) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4916 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u32 Z1620 32),(R Z5988 u68 68),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u49 Z2532 49),(R Z6849 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,Z7730,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5109 u14 14) u78 78) u107 107),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,(R (R Z6304 u80 80) u88 88),Z1967,Z1967⟩,⟨Z2778,(R Z7200 u80 80),Z2778,Z2778⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4163 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1255 29),(R Z5288 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u60 Z2250 60),Z6534,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2979,(R Z7419 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z541,(R (R (R Z4760 u14 14) u78 78) u103 103),Z541,Z541⟩,⟨Z1416,Z5610,Z1416,Z1416⟩,⟨(R u45 Z2397 45),(R (R (R Z6740 u40 40) u68 68) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z7544 u40 40) u104 104),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u32 Z785 32),Z4962,(R u32 Z785 32),(R u32 Z785 32)⟩,⟨Z1723,Z6046,Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R (R Z6883 u64 64) u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3545,(R (R Z7770 u40 40) u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R (R Z7806 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R Z906 u20 20),Z5019,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1789,Z6102,Z1789,Z1789⟩,⟨(R u60 Z2645 60),Z7004,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z218,Z3876,Z218,Z218⟩,⟨Z1139,(R (R Z5136 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u109 Z2116 109),(R (R Z6372 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,(R Z7286 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4314,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1337,(R Z5465 u103 103),Z1337,Z1337⟩,⟨(R u45 Z2298 45),Z6588,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),(R Z7447 u80 80),(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z573,(R Z4818 u103 103),Z573,Z573⟩,⟨(R u93 Z1486 93),Z5698,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2494 49),(R Z6777 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3359,(R (R Z7642 u64 64) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z960 u20 20),(R (R Z5059 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,Z6162,Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z7114 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z289,(R (R Z4049 u14 14) u78 78),Z289,Z289⟩,⟨Z1167,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1167,Z1167⟩,⟨Z2174,Z6442,Z2174,Z2174⟩,⟨(R (R Z2864 u40 40) u64 64),Z7346,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z483,Z4476,Z483,Z483⟩,⟨Z1363,Z5514,Z1363,Z1363⟩,⟨(R u109 Z2321 109),(R (R Z6618 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R (R Z7467 u40 40) u64 64) u80 80) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z595,Z4887,Z595,Z595⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5848,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z6821 u40 40) u68 68) u88 88) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,(R (R Z7687 u64 64) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R (R Z5094 u14 14) u78 78) u103 103),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1894,Z6238,Z1894,Z1894⟩,⟨Z2763,Z7177,Z2763,Z2763⟩⟩,⟨⟨Z319,(R (R Z4149 u14 14) u78 78),Z319,Z319⟩,⟨Z1200,Z5218,Z1200,Z1200⟩,⟨Z2211,Z6500,Z2211,Z2211⟩,⟨(R u113 Z2933 113),Z7395,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z513,Z4742,Z513,Z513⟩,⟨Z1400,(R Z5573 u107 107),Z1400,Z1400⟩,⟨(R u109 Z2360 109),Z6680,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3205,Z7516,Z3205,Z3205⟩⟩,⟨⟨Z729,Z4923,Z729,Z729⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R (R Z5998 u40 40) u68 68) u104 104),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u113 Z2552 113),(R (R (R Z6858 u40 40) u68 68) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,Z7735,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,(R (R Z5115 u14 14) u78 78),Z1096,Z1096⟩,⟨(R Z1972 u104 104),(R (R (R Z6318 u40 40) u80 80) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2782,Z7222,Z2782,Z2782⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4168 u14 14) u78 78) u107 107),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1278,Z5305,Z1278,Z1278⟩,⟨Z2257,Z6544,Z2257,Z2257⟩,⟨Z2991,(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z550,(R (R Z4764 u14 14) u78 78),Z550,Z550⟩,⟨(R u60 Z1423 60),Z5620,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2435,(R (R Z6752 u68 68) u88 88),Z2435,Z2435⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R (R Z7570 u40 40) u88 88) u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z795,Z4970,Z795,Z795⟩,⟨Z1736,Z6060,Z1736,Z1736⟩,⟨(R u49 Z2590 49),(R (R Z6934 u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3555,(R (R Z7774 u40 40) u104 104),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z7810 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u84 Z921 84),Z5025,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1814 u103 103),(R Z6122 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u84 Z2664 84),(R (R Z7045 u40 40) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5151 u14 14) u78 78) u107 107),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2150,Z6388,Z2150,Z2150⟩,⟨(R Z2835 u127 127),(R Z7298 u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z406,Z4354,Z406,Z406⟩,⟨Z1346,Z5477,Z1346,Z1346⟩,⟨(R u45 Z2303 45),Z6596,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3054 60),(R (R (R Z7453 u40 40) u80 80) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z577,(R Z4830 u103 103),Z577,Z577⟩,⟨(R u93 Z1490 93),(R Z5802 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R (R Z6784 u68 68) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R (R Z7659 u64 64) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z970 84),(R (R Z5064 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1852,(R Z6174 u80 80),Z1852,Z1852⟩,⟨(R u113 Z2720 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z296,(R Z4099 u107 107),Z296,Z296⟩,⟨(R Z1173 u31 31),(R (R Z5173 u14 14) u78 78),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2178,(R Z6452 u88 88),Z2178,Z2178⟩,⟨Z2871,(R Z7369 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z495,(R (R Z4628 u103 103) u107 107),Z495,Z495⟩,⟨Z1375,Z5519,Z1375,Z1375⟩,⟨(R u109 Z2326 109),(R (R (R Z6626 u40 40) u64 64) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7476 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z4907 u14 14) u78 78),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1509 29),(R Z5958 u68 68),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R Z6832 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R (R Z7705 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,⟨Z1042,(R (R Z5098 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1924,Z6258,Z1924,Z1924⟩,⟨Z2770,Z7185,Z2770,Z2770⟩⟩,⟨⟨Z328,(R (R Z4154 u14 14) u78 78),Z328,Z328⟩,⟨(R u32 Z1209 32),Z5242,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2215,Z6512,Z2215,Z2215⟩,⟨Z2946,(R Z7406 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z522,Z4749,Z522,Z522⟩,⟨Z1407,Z5588,Z1407,Z1407⟩,⟨(R u45 Z2383 45),Z6696,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,(R (R Z7523 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z767,Z4930,Z767,Z767⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6018 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R (R (R (R Z6862 u40 40) u64 64) u68 68) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R (R Z7744 u40 40) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,(R (R Z5120 u14 14) u78 78),Z1107,Z1107⟩,⟨(R Z1976 u104 104),(R Z6334 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2786,Z7241,Z2786,Z2786⟩⟩,⟨⟨Z356,(R (R Z4174 u14 14) u78 78),Z356,Z356⟩,⟨(R u93 Z1292 93),(R Z5425 u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2261 60),Z6556,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z2996 u124 124),(R (R Z7432 u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z561 u107 107),Z4774,(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R u60 (R u32 Z1432 32) 60),(R Z5638 u107 107),(R u60 (R u32 Z1432 32) 60),(R u60 (R u32 Z1432 32) 60)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6757 u68 68),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3320,Z7601,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4977,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,(R (R Z6070 u40 40) u104 104),Z1753,Z1753⟩,⟨(R u113 Z2604 113),Z6948,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,(R Z7790 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R (R (R Z7816 u40 40) u64 64) u104 104),(R u65 Z23 65)⟩,⟨Z926,(R Z5034 u103 103),Z926,Z926⟩,⟨Z1820,Z6132,Z1820,Z1820⟩,⟨(R u84 Z2673 84),(R (R Z7070 u80 80) u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z263,Z3884,Z263,Z263⟩,⟨(R Z1147 u88 88),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,(R Z6402 u88 88),Z2156,Z2156⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7305 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4384,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R Z5484 u103 103),Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R (R Z6602 u40 40) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3061 60),(R Z7459 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z581,Z4844,Z581,Z581⟩,⟨(R u93 Z1494 93),(R Z5821 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),(R (R Z6788 u68 68) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3395,(R (R (R Z7663 u40 40) u88 88) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R (R Z5068 u14 14) u78 78),Z980,Z980⟩,⟨(R (R Z1867 u68 68) u104 104),Z6196,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2737,(R (R Z7150 u40 40) u104 104),Z2737,Z2737⟩⟩,⟨⟨Z300,(R (R Z4124 u14 14) u78 78),Z300,Z300⟩,⟨Z1192,(R (R (R Z5179 u14 14) u78 78) u107 107),Z1192,Z1192⟩,⟨Z2185,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2185,Z2185⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7373 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z505,(R Z4688 u107 107),Z505,Z505⟩,⟨(R Z1385 u31 31),(R Z5543 u103 103),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 Z2331 45),Z6648,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7487 u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4912 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1590 93),(R Z5974 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z6841 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3471,(R (R Z7710 u40 40) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1056 29),(R (R Z5105 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1950 u40 40),Z6284,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2774,(R Z7191 u80 80),Z2774,Z2774⟩⟩,⟨⟨Z334,(R (R (R Z4158 u14 14) u78 78) u103 103),Z334,Z334⟩,⟨(R u32 Z1216 32),Z5256,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u60 Z2245 60),Z6526,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2960 60),(R (R Z7411 u80 80) u88 88),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z531,(R (R Z4755 u14 14) u78 78),Z531,Z531⟩,⟨Z1411,Z5593,Z1411,Z1411⟩,⟨(R u45 Z2393 45),(R Z6708 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7540 u40 40) u104 104),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4952,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6030,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z6874 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3531,Z7748,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3860,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1116,(R (R Z5125 u14 14) u78 78),Z1116,Z1116⟩,⟨(R Z1998 u40 40),(R (R Z6348 u64 64) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2796 63),(R (R Z7257 u40 40) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z364,(R (R Z4183 u14 14) u78 78),Z364,Z364⟩,⟨Z1316,(R Z5437 u107 107),Z1316,Z1316⟩,⟨Z2283,Z6564,Z2283,Z2283⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7437 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z565,Z4782,Z565,Z565⟩,⟨(R u84 Z1453 84),Z5665,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2473,(R Z6766 u68 68),Z2473,Z2473⟩,⟨Z3333,(R (R Z7608 u40 40) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4984,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,Z6082,Z1760,Z1760⟩,⟨(R u113 Z2614 113),(R Z6971 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3596,(R (R Z7798 u40 40) u104 104),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R (R Z7803 u40 40) u104 104),(R u1 Z4 1)⟩,⟨Z900,(R Z4994 u103 103),Z900,Z900⟩,⟨Z1770,Z6094,Z1770,Z1770⟩,⟨(R u60 Z2633 60),Z6987,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z167 u20 20),Z3873,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1128,(R (R (R Z5132 u14 14) u78 78) u107 107),Z1128,Z1128⟩,⟨(R u45 Z2095 45),Z6368,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u63 Z2804 63),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4232 u107 107),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1330,Z5449,Z1330,Z1330⟩,⟨(R (R Z2293 u107 107) u124 124),Z6574,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R u63 Z3018 63),(R Z7444 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z570,Z4809,Z570,Z570⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5682 u103 103),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6772 u68 68),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3352,(R Z7638 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R Z7839 u64 64),(R u65 Z28 65)⟩,⟨(R Z957 u20 20),(R Z5043 u107 107),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1828,Z6146,Z1828,Z1828⟩,⟨(R u49 Z2688 49),(R (R Z7099 u40 40) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z283,(R (R Z3980 u14 14) u78 78),Z283,Z283⟩,⟨Z1155,(R (R Z5163 u14 14) u78 78),Z1155,Z1155⟩,⟨Z2165,(R (R Z6420 u40 40) u104 104),Z2165,Z2165⟩,⟨Z2853,(R Z7338 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z459,Z4444,Z459,Z459⟩,⟨Z1358,Z5499,Z1358,Z1358⟩,⟨(R u109 Z2318 109),(R (R Z6612 u40 40) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3072 60),(R (R (R Z7464 u40 40) u80 80) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z588,(R Z4878 u103 103),Z588,Z588⟩,⟨(R u93 Z1499 93),(R Z5830 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),(R Z6809 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3422,(R Z7683 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1030 84),(R (R Z5090 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1873 45),Z6228,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,(R Z7172 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z314,(R (R Z4138 u14 14) u78 78),Z314,Z314⟩,⟨(R Z1197 u88 88),Z5215,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2204,Z6494,Z2204,Z2204⟩,⟨(R u113 Z2921 113),Z7386,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4738,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1394,(R Z5561 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2356 109),Z6666,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3198,(R Z7509 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4917 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u32 Z1623 32),(R Z5990 u68 68),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2549 113),(R Z6850 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,(R Z7732 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1968,(R Z6306 u80 80),Z1968,Z1968⟩,⟨Z2779,(R (R Z7201 u64 64) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4164 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1260 29),(R Z5292 u107 107),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u60 Z2252 60),Z6536,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z2982,(R (R Z7422 u64 64) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z543,(R (R Z4761 u14 14) u78 78),Z543,Z543⟩,⟨(R u60 Z1417 60),Z5613,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6748 u68 68),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z7545 u40 40) u64 64) u104 104),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z786,Z4964,Z786,Z786⟩,⟨Z1727,Z6050,Z1727,Z1727⟩,⟨(R u49 Z2587 49),(R Z6886 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3546,(R (R Z7771 u40 40) u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R (R (R Z7807 u40 40) u64 64) u104 104),(R u1 Z9 1)⟩,⟨(R Z907 u20 20),(R Z5021 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1791,Z6106,Z1791,Z1791⟩,⟨(R Z2651 u20 20),(R (R Z7011 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R (R Z5148 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u109 Z2128 109),Z6378,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2817,(R Z7292 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4319,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1342,Z5469,Z1342,Z1342⟩,⟨(R u45 Z2299 45),Z6590,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3049 u107 107) u124 124),(R Z7450 u80 80),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨Z574,Z4821,Z574,Z574⟩,⟨(R u93 Z1487 93),(R Z5764 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2497 49),(R (R (R Z6781 u68 68) u80 80) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3363,(R (R (R Z7644 u40 40) u88 88) u104 104),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z967 84),(R (R Z5060 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1838,(R Z6166 u64 64),Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,(R (R Z4050 u14 14) u78 78),Z292,Z292⟩,⟨(R Z1169 u31 31),(R (R (R Z5168 u14 14) u78 78) u103 103),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2175,Z6444,Z2175,Z2175⟩,⟨(R (R Z2865 u40 40) u64 64),Z7351,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4492 u107 107),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1368,(R Z5515 u107 107),Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R (R Z6620 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7468 u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z601,Z4899,Z601,Z601⟩,⟨(R u32 (R u29 Z1504 29) 32),(R Z5853 u107 107),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u113 Z2521 113),(R (R Z6824 u68 68) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3437,(R (R Z7689 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R Z5095 u14 14) u78 78),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u109 Z1905 109),Z6242,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,(R (R Z7180 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z320,(R (R Z4150 u14 14) u78 78),Z320,Z320⟩,⟨(R u32 Z1203 32),(R Z5227 u103 103),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2212,(R (R Z6502 u40 40) u104 104),Z2212,Z2212⟩,⟨(R u113 Z2934 113),(R (R Z7399 u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z515,(R Z4743 u103 103),Z515,Z515⟩,⟨Z1401,(R Z5575 u107 107),Z1401,Z1401⟩,⟨(R u109 Z2361 109),Z6690,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3206,Z7517,Z3206,Z3206⟩⟩,⟨⟨(R Z747 u31 31),Z4927,(R Z747 u31 31),(R Z747 u31 31)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R (R Z6000 u40 40) u68 68) u104 104),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u113 Z2553 113),(R (R (R Z6859 u40 40) u68 68) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R (R Z7741 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1098,(R (R Z5117 u14 14) u78 78),Z1098,Z1098⟩,⟨(R Z1973 u104 104),(R (R (R Z6320 u40 40) u80 80) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2783,(R (R (R Z7230 u40 40) u88 88) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z353,(R (R Z4170 u14 14) u78 78),Z353,Z353⟩,⟨(R u93 Z1281 93),Z5418,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u60 Z2258 60),Z6546,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z2993 u124 124),(R (R Z7429 u80 80) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z555,(R (R Z4766 u14 14) u78 78),Z555,Z555⟩,⟨(R u32 Z1425 32),(R Z5628 u103 103),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2448,(R Z6753 u68 68),Z2448,Z2448⟩,⟨Z3317,(R (R Z7577 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u32 Z796 32),(R Z4971 u103 103),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z1737,Z6062,Z1737,Z1737⟩,⟨(R u49 Z2591 49),(R Z6935 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3563,(R (R (R Z7775 u40 40) u64 64) u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R (R Z7811 u40 40) u64 64) u104 104),(R u65 Z20 65)⟩,⟨(R u84 Z922 84),Z5027,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1815 u107 107),Z6126,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2666,(R (R Z7060 u40 40) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),(R (R Z5152 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2151,Z6394,Z2151,Z2151⟩,⟨(R Z2836 u103 103),(R (R (R Z7299 u40 40) u80 80) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4374,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5479,Z1347,Z1347⟩,⟨(R u45 Z2305 45),(R Z6597 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 Z3055 60),(R Z7454 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z578,Z4831,Z578,Z578⟩,⟨(R u93 Z1491 93),Z5807,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),(R (R (R (R Z6785 u40 40) u68 68) u80 80) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R (R (R Z7660 u40 40) u88 88) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z971 84),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1858,Z6178,Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R (R Z7146 u40 40) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4100 u107 107),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1186,(R (R Z5174 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2182,(R Z6456 u88 88),Z2182,Z2182⟩,⟨Z2877,(R (R Z7370 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z499,(R Z4634 u103 103),Z499,Z499⟩,⟨Z1380,(R Z5526 u107 107),Z1380,Z1380⟩,⟨(R u109 Z2328 109),(R (R (R Z6628 u40 40) u64 64) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7479 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4908 u14 14) u78 78),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 Z1531 93),(R Z5962 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R Z6834 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,(R (R Z7706 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R (R Z5100 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R (R Z6262 u40 40) u104 104),Z1943,Z1943⟩,⟨Z2771,(R Z7188 u80 80),Z2771,Z2771⟩⟩,⟨⟨Z329,(R (R Z4155 u14 14) u78 78),Z329,Z329⟩,⟨(R u32 Z1210 32),Z5251,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2242,Z6518,Z2242,Z2242⟩,⟨(R u60 Z2949 60),(R Z7408 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z524,(R (R Z4751 u14 14) u78 78),Z524,Z524⟩,⟨Z1408,(R Z5590 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2384 45),(R Z6698 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7531 u40 40) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4931 u107 107),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6020 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z6863 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R (R Z7745 u40 40) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3854,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1108,(R (R (R Z5121 u14 14) u78 78) u107 107),Z1108,Z1108⟩,⟨Z1989,(R Z6338 u80 80),Z1989,Z1989⟩,⟨Z2787,Z7243,Z2787,Z2787⟩⟩,⟨⟨Z358,(R (R Z4175 u14 14) u78 78),Z358,Z358⟩,⟨(R u93 Z1293 93),Z5427,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u60 Z2262 60),Z6558,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z2998 u124 124),(R (R (R Z7433 u64 64) u80 80) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z562 u107 107),Z4775,(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u84 Z1441 84),(R Z5639 u107 107),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2460 u40 40) u64 64),(R Z6759 u68 68),(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩,⟨Z3321,(R Z7604 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4979,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R (R Z6072 u40 40) u104 104),Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z6950,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3578,Z7792,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R (R (R Z7817 u40 40) u64 64) u104 104),(R u65 Z24 65)⟩,⟨Z927,(R Z5036 u107 107),Z927,Z927⟩,⟨Z1821,Z6134,Z1821,Z1821⟩,⟨(R Z2675 u124 124),(R (R (R Z7074 u40 40) u80 80) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z266,Z3885,Z266,Z266⟩,⟨Z1148,(R (R Z5158 u14 14) u78 78),Z1148,Z1148⟩,⟨Z2157,Z6408,Z2157,Z2157⟩,⟨Z2840,(R (R Z7312 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),(R Z4390 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,Z5489,Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R (R Z6604 u40 40) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3062 60),(R (R Z7460 u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z582,(R Z4860 u103 103),Z582,Z582⟩,⟨(R u93 Z1495 93),(R (R Z5823 u103 103) u107 107),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),(R (R Z6791 u68 68) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3397,(R (R (R Z7664 u40 40) u88 88) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,(R (R Z5069 u14 14) u78 78),Z988,Z988⟩,⟨(R Z1868 u68 68),Z6198,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2738,(R (R (R Z7151 u40 40) u64 64) u104 104),Z2738,Z2738⟩⟩,⟨⟨Z302,(R (R Z4130 u14 14) u78 78),Z302,Z302⟩,⟨Z1193,(R (R (R Z5181 u14 14) u78 78) u107 107),Z1193,Z1193⟩,⟨Z2187,(R Z6470 u88 88),Z2187,Z2187⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7374 u40 40) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4733 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1388,Z5544,Z1388,Z1388⟩,⟨(R u45 Z2332 45),(R Z6650 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7493 u40 40) u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4913 u14 14) u78 78) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),(R Z5976 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z6842 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3473,(R (R (R Z7711 u40 40) u64 64) u104 104),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,(R Z6294 u80 80),Z1956,Z1956⟩,⟨Z2775,(R (R (R Z7194 u40 40) u80 80) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z340,(R (R (R Z4159 u14 14) u78 78) u103 103),Z340,Z340⟩,⟨(R u32 Z1221 32),(R Z5279 u107 107),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2246,Z6528,Z2246,Z2246⟩,⟨(R u60 Z2962 60),(R Z7412 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z533,(R (R Z4756 u14 14) u78 78),Z533,Z533⟩,⟨Z1412,Z5594,Z1412,Z1412⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6710 u64 64),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R (R Z7541 u40 40) u104 104),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z776,Z4957,Z776,Z776⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6034,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z6877 u64 64) u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3536,Z7752,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z163,Z3861,Z163,Z163⟩,⟨Z1117,(R (R Z5128 u14 14) u78 78),Z1117,Z1117⟩,⟨(R Z1999 u40 40),Z6350,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2797,(R (R Z7266 u40 40) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z365,(R (R Z4184 u14 14) u78 78),Z365,Z365⟩,⟨Z1321,Z5438,Z1321,Z1321⟩,⟨Z2286,(R Z6566 u64 64),Z2286,Z2286⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7438 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z566,Z4799,Z566,Z566⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5666 u107 107),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6767 u68 68) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3335,(R (R Z7610 u40 40) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4985 u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z6086,Z1761,Z1761⟩,⟨(R u113 Z2615 113),(R Z6973 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3613,(R (R Z7799 u40 40) u104 104),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R (R Z7804 u40 40) u104 104),(R u1 Z6 1)⟩,⟨Z901,Z4997,Z901,Z901⟩,⟨Z1782,Z6096,Z1782,Z1782⟩,⟨(R u60 Z2639 60),Z6990,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1131,(R (R Z5133 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u45 Z2096 45),(R (R Z6369 u40 40) u104 104),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u63 Z2805 63),Z7281,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4238,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1335,Z5450,Z1335,Z1335⟩,⟨(R Z2294 u124 124),Z6578,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z7445 u40 40) u80 80) u104 104),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z571,Z4811,Z571,Z571⟩,⟨(R u93 Z1484 93),(R Z5693 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),(R Z6774 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,(R Z7640 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,Z7840,(R u65 Z29 65)⟩,⟨(R Z958 u20 20),(R Z5045 u107 107),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1832,Z6154,Z1832,Z1832⟩,⟨(R u49 Z2693 49),(R Z7106 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z285,Z3990,Z285,Z285⟩,⟨Z1158,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1158,Z1158⟩,⟨Z2166,Z6426,Z2166,Z2166⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7342 u64 64) u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z475,(R Z4446 u107 107),Z475,Z475⟩,⟨Z1359,Z5501,Z1359,Z1359⟩,⟨(R u109 Z2319 109),(R (R Z6614 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7465 u40 40) u80 80) u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z590,(R Z4879 u103 103),Z590,Z590⟩,⟨Z1500,(R Z5838 u107 107),Z1500,Z1500⟩,⟨(R u113 Z2517 113),(R (R (R Z6810 u40 40) u68 68) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3424,(R (R Z7684 u64 64) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z5092 u14 14) u78 78),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R u45 Z1879 45),(R Z6232 u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2757,(R Z7173 u80 80),Z2757,Z2757⟩⟩,⟨⟨Z315,(R (R Z4142 u14 14) u78 78),Z315,Z315⟩,⟨(R Z1198 u88 88),(R Z5216 u107 107),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,Z6496,Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z7388,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4739,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1395,(R Z5562 u103 103),Z1395,Z1395⟩,⟨(R u109 Z2357 109),(R Z6672 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3199,(R (R Z7511 u64 64) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4919 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5994 u68 68),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2550 113),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,(R (R Z7733 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1091,(R (R Z5111 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1969,(R Z6310 u80 80),Z1969,Z1969⟩,⟨Z2780,(R (R Z7207 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4166 u14 14) u78 78) u107 107),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1261 29),(R Z5301 u107 107),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u60 Z2254 60),(R (R Z6538 u40 40) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2989,(R (R Z7423 u80 80) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z544,(R (R (R Z4762 u14 14) u78 78) u107 107),Z544,Z544⟩,⟨(R u32 Z1419 32),Z5615,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u109 Z2412 109),(R (R Z6749 u68 68) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3314 u96 96) u127 127),Z7555,(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨(R u32 Z787 32),Z4967,(R u32 Z787 32),(R u32 Z787 32)⟩,⟨Z1734,(R Z6054 u88 88),Z1734,Z1734⟩,⟨(R u49 Z2588 49),(R (R Z6893 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3547,(R (R Z7772 u40 40) u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R (R Z7808 u40 40) u104 104),(R u1 Z11 1)⟩,⟨Z908,(R Z5023 u107 107),Z908,Z908⟩,⟨(R (R Z1812 u103 103) u107 107),Z6114,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨Z2660,(R (R Z7014 u40 40) u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1141,Z1141⟩,⟨(R Z2133 u107 107),Z6382,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2820,(R (R Z7295 u80 80) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z4330,(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1344,(R Z5475 u107 107),Z1344,Z1344⟩,⟨(R u45 Z2301 45),Z6592,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7451 u80 80),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z575,Z4822,Z575,Z575⟩,⟨(R u93 Z1488 93),Z5772,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),(R (R Z6782 u68 68) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3368,(R (R (R Z7652 u40 40) u88 88) u104 104),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z968 84),(R (R Z5061 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1846,Z6170,Z1846,Z1846⟩,⟨(R u113 Z2714 113),(R (R Z7129 u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4052 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1170 u31 31),(R (R (R Z5170 u14 14) u78 78) u103 103),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2176,(R Z6446 u64 64),Z2176,Z2176⟩,⟨Z2867,(R (R Z7354 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z488,(R Z4558 u103 103),Z488,Z488⟩,⟨Z1369,Z5516,Z1369,Z1369⟩,⟨(R u109 Z2324 109),(R (R Z6622 u40 40) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7471 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z607,(R (R Z4904 u14 14) u78 78),Z607,Z607⟩,⟨(R u29 Z1505 29),Z5864,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2522,(R (R (R Z6828 u64 64) u68 68) u88 88),Z2522,Z2522⟩,⟨Z3460,(R (R Z7697 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R (R Z5096 u14 14) u78 78) u107 107),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R u109 Z1906 109),Z6254,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z7181,Z2768,Z2768⟩⟩,⟨⟨Z321,(R (R Z4151 u14 14) u78 78),Z321,Z321⟩,⟨Z1204,Z5230,Z1204,Z1204⟩,⟨Z2213,(R (R Z6504 u40 40) u104 104),Z2213,Z2213⟩,⟨(R u113 Z2939 113),(R Z7401 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z518,Z4746,Z518,Z518⟩,⟨Z1404,Z5577,Z1404,Z1404⟩,⟨(R u109 Z2363 109),Z6692,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3207,Z7519,Z3207,Z3207⟩⟩,⟨⟨(R Z748 u31 31),Z4928,(R Z748 u31 31),(R Z748 u31 31)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6002 u68 68),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u113 Z2554 113),(R (R (R Z6860 u40 40) u68 68) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R (R Z7742 u40 40) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1099,(R (R Z5118 u14 14) u78 78),Z1099,Z1099⟩,⟨(R Z1974 u104 104),(R Z6322 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2784,(R Z7233 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z354,(R (R Z4171 u14 14) u78 78),Z354,Z354⟩,⟨(R u93 Z1286 93),Z5421,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2259 60),Z6552,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z2994 u124 124),(R (R Z7430 u80 80) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z559,Z4770,Z559,Z559⟩,⟨(R u60 (R u32 Z1426 32) 60),Z5633,(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6755 u68 68),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3318,(R (R Z7589 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u32 Z797 32),(R Z4973 u107 107),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1749,Z6064,Z1749,Z1749⟩,⟨(R u113 Z2602 113),(R (R (R Z6938 u40 40) u80 80) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3564,Z7776,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z7813 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u84 Z923 84),(R (R Z5030 u103 103) u107 107),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6128,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u84 Z2667 84),(R Z7068 u80 80),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨(R Z1145 u88 88),(R (R Z5153 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2152,(R Z6398 u64 64),Z2152,Z2152⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7300 u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4375,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,(R (R Z5482 u103 103) u107 107),Z1348,Z1348⟩,⟨(R u45 Z2306 45),(R Z6598 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3056 60),(R Z7455 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z579,Z4836,Z579,Z579⟩,⟨(R u93 Z1492 93),Z5809,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),(R (R Z6786 u68 68) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z972 84),(R (R Z5066 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1865 u104 104),(R Z6186 u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2731,(R (R Z7148 u40 40) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4122 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1190,(R (R Z5176 u14 14) u78 78),Z1190,Z1190⟩,⟨Z2183,(R Z6458 u88 88),Z2183,Z2183⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7371 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z500,(R Z4651 u107 107),Z500,Z500⟩,⟨(R Z1382 u31 31),Z5527,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2329,Z6640,Z2329,Z2329⟩,⟨Z3158,(R (R Z7482 u64 64) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z4909 u14 14) u78 78),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1533 93),(R Z5966 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2526 49),(R Z6839 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3467,(R (R Z7708 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1050 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1947 u40 40),(R (R Z6264 u40 40) u104 104),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2772,(R Z7189 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z331,(R (R Z4156 u14 14) u78 78),Z331,Z331⟩,⟨Z1211,(R Z5252 u107 107),Z1211,Z1211⟩,⟨Z2243,Z6520,Z2243,Z2243⟩,⟨(R u60 Z2958 60),(R Z7409 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z525,(R (R Z4753 u14 14) u78 78),Z525,Z525⟩,⟨Z1409,Z5591,Z1409,Z1409⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6702,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7534,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4932,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6026 u64 64) u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6867 u68 68),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3527,(R (R Z7746 u40 40) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z150,Z3858,Z150,Z150⟩,⟨Z1111,(R (R Z5122 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1994,(R Z6340 u80 80),Z1994,Z1994⟩,⟨(R u63 Z2789 63),Z7246,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z359,(R (R Z4176 u14 14) u78 78),Z359,Z359⟩,⟨(R u93 Z1299 93),Z5434,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2279,Z6560,Z2279,Z2279⟩,⟨Z2999,(R Z7435 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z563 u107 107),Z4777,(R Z563 u107 107),(R Z563 u107 107)⟩,⟨Z1442,(R Z5641 u107 107),Z1442,Z1442⟩,⟨(R (R Z2461 u40 40) u64 64),(R Z6762 u68 68),(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩,⟨Z3325,(R (R Z7605 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4981,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z6074,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R (R Z6951 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3589,(R Z7796 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7829 u64 64),(R u65 Z25 65)⟩,⟨Z928,Z5037,Z928,Z928⟩,⟨Z1822,(R (R Z6138 u40 40) u104 104),Z1822,Z1822⟩,⟨Z2681,(R Z7077 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1149,(R (R (R Z5159 u14 14) u78 78) u107 107),Z1149,Z1149⟩,⟨Z2159,Z6410,Z2159,Z2159⟩,⟨Z2841,Z7323,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z4404,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5490,Z1355,Z1355⟩,⟨(R u109 Z2315 109),(R (R Z6606 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3066 60),(R (R (R Z7461 u40 40) u80 80) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z583,Z4872,Z583,Z583⟩,⟨(R u93 Z1496 93),(R (R Z5824 u103 103) u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3399,(R (R (R Z7665 u40 40) u88 88) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),(R (R Z5071 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z6202 u40 40) u104 104),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2748,Z7154,Z2748,Z2748⟩⟩,⟨⟨Z308,(R (R Z4132 u14 14) u78 78),Z308,Z308⟩,⟨Z1194,(R (R Z5183 u14 14) u78 78),Z1194,Z1194⟩,⟨Z2197,(R Z6478 u88 88),Z2197,Z2197⟩,⟨Z2893,(R (R Z7375 u40 40) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z507 u78 78),Z4734,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1389,(R Z5545 u107 107),Z1389,Z1389⟩,⟨(R u45 Z2334 45),(R Z6652 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3183 u61 61),(R Z7501 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4914 u14 14) u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z5982 u68 68) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R (R Z6847 u64 64) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,Z7716,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3803,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,(R Z6298 u80 80),Z1957,Z1957⟩,⟨Z2776,(R Z7195 u80 80),Z2776,Z2776⟩⟩,⟨⟨Z343,(R (R (R Z4160 u14 14) u78 78) u103 103),Z343,Z343⟩,⟨(R Z1224 u20 20),(R (R Z5286 u103 103) u107 107),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u60 Z2248 60),(R Z6530 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2965,(R Z7414 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z536,(R (R Z4758 u14 14) u78 78),Z536,Z536⟩,⟨Z1413,Z5596,Z1413,Z1413⟩,⟨(R u45 Z2395 45),(R Z6712 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3304,(R (R Z7542 u40 40) u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u32 Z783 32),(R Z4960 u107 107),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6038,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z6880 u64 64) u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3540,(R Z7762 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1119,(R (R Z5129 u14 14) u78 78),Z1119,Z1119⟩,⟨(R Z2001 u40 40),Z6358,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2801 63),(R (R Z7267 u40 40) u104 104),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z367,Z4206,Z367,Z367⟩,⟨Z1322,Z5441,Z1322,Z1322⟩,⟨(R (R Z2289 u107 107) u124 124),(R Z6568 u64 64),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R u60 Z3009 60),(R Z7439 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z567,Z4800,Z567,Z567⟩,⟨(R u29 Z1469 29),Z5667,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2484 u80 80),(R Z6768 u68 68),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3337,(R (R (R Z7611 u40 40) u64 64) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4986,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,Z6088,Z1762,Z1762⟩,⟨(R u113 Z2616 113),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,(R (R Z7800 u40 40) u104 104),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R (R Z7805 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R Z904 u20 20),(R Z5015 u107 107),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1788,(R Z6098 u64 64),Z1788,Z1788⟩,⟨(R u60 Z2642 60),(R (R Z7001 u40 40) u104 104),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1138,(R (R Z5134 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u109 Z2115 109),(R (R Z6370 u40 40) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 Z2807 63),Z7283,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4239,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1336,Z5452,Z1336,Z1336⟩,⟨(R u45 Z2297 45),Z6586,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7446 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z572,Z4814,Z572,Z572⟩,⟨(R u93 Z1485 93),(R Z5694 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),(R Z6776 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3357,(R Z7641 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7851 u64 64),(R u65 Z30 65)⟩,⟨(R Z959 u20 20),(R (R Z5058 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,Z6156,Z1833,Z1833⟩,⟨(R Z2705 u61 61),(R (R (R Z7110 u40 40) u88 88) u104 104),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z286,Z4034,Z286,Z286⟩,⟨Z1161,(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),Z1161,Z1161⟩,⟨Z2170,Z6434,Z2170,Z2170⟩,⟨(R Z2862 u64 64),(R (R Z7345 u40 40) u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4448 u107 107),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1360,Z5511,Z1360,Z1360⟩,⟨(R u109 Z2320 109),(R (R Z6616 u40 40) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7466 u40 40) u80 80) u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z594,(R Z4881 u103 103),Z594,Z594⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5843,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u113 Z2518 113),(R Z6814 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,(R (R Z7686 u64 64) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5093 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u45 Z1886 45),(R Z6234 u80 80),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2762,(R Z7176 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z317,(R (R Z4144 u14 14) u78 78),Z317,Z317⟩,⟨(R Z1199 u88 88),Z5217,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2210,Z6498,Z2210,Z2210⟩,⟨(R u113 Z2928 113),(R Z7394 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4741,Z512,Z512⟩,⟨Z1396,(R Z5572 u107 107),Z1396,Z1396⟩,⟨(R u109 Z2358 109),Z6676,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3202,(R (R Z7514 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z724,Z4922,Z724,Z724⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R (R Z5997 u40 40) u68 68) u104 104),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u113 Z2551 113),(R (R (R Z6857 u40 40) u68 68) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,Z7734,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z5113 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1971 u104 104),(R Z6314 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2781,(R (R Z7219 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4167 u14 14) u78 78) u107 107),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1267 29),Z5303,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u60 Z2256 60),(R (R Z6540 u40 40) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z2990,(R (R Z7425 u80 80) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z546,(R (R Z4763 u14 14) u78 78),Z546,Z546⟩,⟨(R u60 (R u32 Z1420 32) 60),Z5618,(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,⟨(R (R (R Z2433 u103 103) u107 107) u127 127),(R Z6751 u68 68),(R (R (R Z2433 u103 103) u107 107) u127 127),(R (R (R Z2433 u103 103) u107 107) u127 127)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),(R Z7563 u64 64),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u32 Z794 32),Z4969,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨Z1735,Z6058,Z1735,Z1735⟩,⟨(R u49 Z2589 49),(R Z6902 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3550,(R (R Z7773 u40 40) u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R (R Z7809 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u84 Z920 84),Z5024,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1813 u103 103) u107 107),Z6118,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u84 Z2661 84),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1142 u88 88),(R (R Z5150 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2136,Z6386,Z2136,Z2136⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7296 u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4338 u103 103),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1345,Z5476,Z1345,Z1345⟩,⟨(R u45 Z2302 45),Z6594,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3051 u107 107) u127 127),(R (R Z7452 u64 64) u80 80),(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨Z576,Z4824,Z576,Z576⟩,⟨(R u93 Z1489 93),(R Z5774 u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R (R Z6783 u68 68) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3370,(R Z7655 u88 88),Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u84 Z969 84),(R (R Z5063 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1847,Z6172,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R (R Z7137 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4070,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1172 u31 31),(R (R (R Z5172 u14 14) u78 78) u107 107),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2177,(R Z6448 u64 64),Z2177,Z2177⟩,⟨Z2868,(R (R Z7362 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z489,(R Z4566 u107 107),Z489,Z489⟩,⟨Z1370,Z5517,Z1370,Z1370⟩,⟨(R u109 Z2325 109),(R (R Z6624 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7473 u64 64) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4906 u14 14) u78 78),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1507 29),(R Z5954 u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z6831 u40 40) u68 68) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,(R Z7704 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3769,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R Z5097 u14 14) u78 78),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R Z1920 u103 103),Z6256,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z7183,Z2769,Z2769⟩⟩,⟨⟨Z323,(R (R Z4152 u14 14) u78 78),Z323,Z323⟩,⟨Z1205,Z5231,Z1205,Z1205⟩,⟨Z2214,Z6508,Z2214,Z2214⟩,⟨Z2942,(R (R (R Z7403 u40 40) u80 80) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z519,Z4747,Z519,Z519⟩,⟨Z1406,Z5579,Z1406,Z1406⟩,⟨Z2382,Z6694,Z2382,Z2382⟩,⟨Z3208,Z7520,Z3208,Z3208⟩⟩,⟨⟨(R Z750 u31 31),(R Z4929 u103 103),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6014 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R (R (R Z6861 u40 40) u68 68) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,(R (R Z7743 u40 40) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1102,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1102,Z1102⟩,⟨Z1975,(R Z6326 u80 80),Z1975,Z1975⟩,⟨Z2785,(R (R Z7240 u40 40) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z355,(R (R Z4172 u14 14) u78 78),Z355,Z355⟩,⟨(R u93 Z1287 93),Z5424,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2260,Z6554,Z2260,Z2260⟩,⟨(R Z2995 u124 124),(R (R Z7431 u80 80) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z560 u107 107),Z4771,(R Z560 u107 107),(R Z560 u107 107)⟩,⟨(R u60 Z1429 60),Z5634,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2458 u64 64),(R (R (R Z6756 u40 40) u68 68) u104 104),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3319,(R (R Z7597 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z799 u14 14),Z4975,(R Z799 u14 14),(R Z799 u14 14)⟩,⟨Z1751,Z6066,Z1751,Z1751⟩,⟨(R u113 Z2603 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3572,Z7780,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R (R (R Z7814 u40 40) u64 64) u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z924 84),(R Z5031 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨(R u84 Z2670 84),(R Z7069 u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1146,(R (R Z5155 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2154,(R Z6400 u64 64),Z2154,Z2154⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7302 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4382,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R Z5483 u103 103),Z1349,Z1349⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6600 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u60 Z3060 60),(R Z7457 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z580,Z4839,Z580,Z580⟩,⟨(R u93 Z1493 93),(R (R Z5817 u103 103) u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R (R Z6787 u68 68) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,(R (R (R Z7662 u40 40) u88 88) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R (R Z5067 u14 14) u78 78) u107 107),Z979,Z979⟩,⟨(R (R Z1866 u68 68) u104 104),Z6194,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2734,(R (R Z7149 u40 40) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4123 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1191,(R (R (R Z5178 u14 14) u78 78) u107 107),Z1191,Z1191⟩,⟨Z2184,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2184,Z2184⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7372 u40 40) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z501,(R Z4680 u107 107),Z501,Z501⟩,⟨(R Z1383 u31 31),Z5528,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2330 45),Z6646,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7485 u64 64) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R Z4911 u14 14) u78 78),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5970 u68 68) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2527 49),(R (R (R Z6840 u40 40) u68 68) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3469,(R (R Z7709 u40 40) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1051 29),(R (R Z5103 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1948 u40 40),Z6270,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2773,(R (R Z7190 u80 80) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z332,(R (R (R Z4157 u14 14) u78 78) u103 103),Z332,Z332⟩,⟨(R u32 Z1215 32),Z5253,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2244,Z6524,Z2244,Z2244⟩,⟨(R u60 Z2959 60),(R (R Z7410 u64 64) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z530,(R (R Z4754 u14 14) u78 78),Z530,Z530⟩,⟨Z1410,(R Z5592 u107 107),Z1410,Z1410⟩,⟨(R u45 Z2386 45),Z6704,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7539 u40 40) u104 104),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4935,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6028 u64 64) u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R Z6872 u68 68),Z2575,Z2575⟩,⟨Z3528,(R (R (R Z7747 u40 40) u64 64) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z159,Z3859,Z159,Z159⟩,⟨Z1114,(R (R Z5123 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1996,(R (R Z6346 u64 64) u80 80),Z1996,Z1996⟩,⟨(R u63 Z2795 63),(R (R Z7249 u40 40) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z361,(R (R Z4182 u14 14) u78 78),Z361,Z361⟩,⟨Z1307,Z5436,Z1307,Z1307⟩,⟨Z2281,Z6562,Z2281,Z2281⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7436 u40 40) u80 80) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z564 u107 107),Z4779,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u84 Z1447 84),Z5645,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2467,(R (R Z6764 u68 68) u80 80),Z2467,Z2467⟩,⟨Z3328,(R (R Z7606 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4983 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1759,Z6078,Z1759,Z1759⟩,⟨(R u113 Z2613 113),Z6956,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R (R Z7797 u40 40) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,Z7830,(R u65 Z26 65)⟩,⟨Z934,Z5040,Z934,Z934⟩,⟨Z1826,(R (R Z6140 u40 40) u104 104),Z1826,Z1826⟩,⟨(R u49 Z2682 49),(R Z7078 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,(R (R Z3977 u14 14) u78 78),Z276,Z276⟩,⟨Z1151,(R (R Z5160 u14 14) u78 78),Z1151,Z1151⟩,⟨Z2160,Z6414,Z2160,Z2160⟩,⟨Z2844,(R (R Z7324 u40 40) u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z447 65),Z4406,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5495 u107 107),Z1356,Z1356⟩,⟨(R u109 Z2316 109),(R (R Z6608 u40 40) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3067 60),(R (R (R Z7462 u40 40) u80 80) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z584,Z4874,Z584,Z584⟩,⟨(R u93 Z1497 93),(R (R Z5826 u103 103) u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6798 u40 40) u68 68) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3413,(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1019 84),(R (R Z5088 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z6204 u40 40) u104 104),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2749,Z7156,Z2749,Z2749⟩⟩,⟨⟨Z309,(R (R Z4134 u14 14) u78 78),Z309,Z309⟩,⟨(R Z1195 u88 88),(R (R Z5185 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,(R Z6480 u88 88),Z2198,Z2198⟩,⟨(R u49 Z2895 49),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z508 u78 78),Z4736,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1392,Z5547,Z1392,Z1392⟩,⟨(R u45 Z2335 45),Z6658,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,(R Z7503 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4915 u14 14) u78 78) u107 107),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5986 u68 68),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2531 49),(R (R (R Z6848 u40 40) u68 68) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,Z7723,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,(R (R Z6302 u80 80) u88 88),Z1960,Z1960⟩,⟨Z2777,(R Z7197 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z347,(R (R Z4162 u14 14) u78 78),Z347,Z347⟩,⟨Z1254,(R Z5287 u103 103),Z1254,Z1254⟩,⟨Z2249,(R Z6532 u64 64),Z2249,Z2249⟩,⟨Z2978,(R (R (R Z7415 u40 40) u80 80) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z539,(R (R Z4759 u14 14) u78 78),Z539,Z539⟩,⟨(R u32 Z1414 32),(R Z5609 u103 103),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R (R Z6723 u40 40) u68 68) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7543 u40 40) u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z784,Z4961,Z784,Z784⟩,⟨Z1712,(R Z6042 u80 80),Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R (R Z6882 u64 64) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3543,(R (R Z7769 u40 40) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3866,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1121,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1121,Z1121⟩,⟨Z2003,Z6362,Z2003,Z2003⟩,⟨(R u63 Z2802 63),(R (R Z7268 u40 40) u104 104),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z370,(R Z4222 u103 103),Z370,Z370⟩,⟨Z1327,Z5445,Z1327,Z1327⟩,⟨(R (R Z2291 u107 107) u124 124),(R (R Z6570 u40 40) u104 104),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3015,(R Z7442 u80 80),Z3015,Z3015⟩⟩,⟨⟨Z568,Z4804,Z568,Z568⟩,⟨(R u29 Z1470 29),Z5675,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6770 u68 68),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3339,(R Z7629 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4992,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z6090,Z1763,Z1763⟩,⟨(R u113 Z2617 113),(R Z6979 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,(R (R Z7801 u40 40) u104 104),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35044 ok35044)
