import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s13731 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 127556637229126) (lf 90117) (lf 90117)) (lf 64325255864341) (lf 16040935654) (lf 5234917420)) (node (node (lf 9597722763) (lf 7674737348549831868472) (lf 9597722763) (lf 9597722763)) (lf 57729796874249) (lf 3309863) (lf 7516815432)) (node (lf 47830836387863) (lf 119311441748167) (lf 95668450885678) (lf 972886380290555912)) (node (lf 1384489) (lf 1153045214430691536) (lf 963853890657894424) (lf 8707800029585975410702))) (node (node (node (lf 4630683653) (lf 2097368) (lf 4630683653) (lf 4630683653)) (lf 3825655861) (lf 134706416615636) (lf 639020)) (node (node (lf 43432789811215) (lf 1098992666072973380) (lf 43432789811215) (lf 43432789811215)) (lf 100949364644900102929465358) (lf 3260741) (lf 16509747227)) (node (lf 31337759301653) (lf 123159866687640) (lf 14362894422) (lf 1153049057083326472)) (node (lf 7046766601) (lf 7047258181) (lf 7516717084) (lf 7674737328758622568468))) (node (node (node (lf 2617434119) (lf 972886382169604132) (lf 2617434119) (lf 2617434119)) (lf 4228243487) (lf 3195139) (lf 954858786031042606)) (node (node (lf 1140973577) (lf 1044953874094161990) (lf 1140973577) (lf 1140973577)) (lf 53331750395921) (lf 3375457) (lf 90169080578056)) (node (lf 1279072873654468628) (lf 6241755165) (lf 783705504831881232) (lf 135249326424076)) (node (lf 7315234829) (lf 7449927751) (lf 86864908615710) (lf 101166076067876))) (node (node (node (lf 79791760605869319544422404) (lf 7674737338654227218470) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 98531217821732469624815622) (lf 3391773) (lf 12214435894)) (node (node (lf 1220629) (lf 1108004269548552272) (lf 1220629) (lf 1220629)) (lf 64327135158341) (lf 3449251) (lf 1153011673687425032)) (node (lf 88255274414894044227608610) (lf 1585320401457348688) (lf 9664299024) (lf 9530015758)) (node (lf 7583686697) (lf 108807456308923179341512744) (lf 92366493286440) (lf 135251071254566)))) (node (node (node (node (lf 1204357) (lf 17181491270) (lf 1204357) (lf 1204357)) (lf 31339772698647) (lf 16040902830) (lf 100060658843692)) (node (node (lf 24740957921293) (lf 8707800052675719594040) (lf 24740957921293) (lf 24740957921293)) (lf 42336231399437) (lf 3244337) (lf 7516831820)) (node (lf 47832447049751) (lf 118211661586583) (lf 1597492) (lf 1153030365385375752)) (node (lf 2751782921) (lf 1925349) (lf 10603446300) (lf 9076870019049658892302))) (node (node (node (lf 11074084997) (lf 17181769832) (lf 11074084997) (lf 11074084997)) (lf 4362543157) (lf 135805928259766) (lf 15033172012)) (node (node (lf 81605370723237347941498886) (lf 134154915053636) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62127843434573) (lf 3211591) (lf 78074452492296)) (node (lf 84122774184073) (lf 1827037) (lf 79169937702928) (lf 9003083039456151584776)) (node (lf 128105521160359) (lf 7852564549) (lf 116553870311452) (lf 10066886678))) (node (node (node (lf 11208302727) (lf 1062968270321975332) (lf 11208302727) (lf 11208302727)) (lf 1630403) (lf 3482023) (lf 963870381587218484)) (node (node (lf 5435957257) (lf 140751985492038) (lf 5435957257) (lf 5435957257)) (lf 62128917192721) (lf 3539297) (lf 114358336749576)) (node (lf 10551960965571011592206) (lf 1826911) (lf 9664102416) (lf 8707691942095406694412)) (node (lf 7449468943) (lf 16040927463) (lf 783713200876404766) (lf 127554355527716))) (node (node (node (lf 84122371432581) (lf 9076689888258703278118) (lf 84122371432581) (lf 84122371432581)) (lf 126457193447558) (lf 3408159) (lf 589888)) (node (node (lf 46732801155093) (lf 1062977069904658536) (lf 46732801155093) (lf 46732801155093)) (lf 119311307530389) (lf 3383707) (lf 8781397851398063046664)) (node (lf 92370051022980) (lf 193520556802128) (lf 123154966773776) (lf 127552879132686)) (node (lf 3020234769) (lf 15638249640) (lf 783718701655769128) (lf 129754720993336)))) (node (node (node (node (lf 7158066364012550996100) (lf 130855843250256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 34638307581975) (lf 7584211025) (lf 116553870213164)) (node (node (lf 79174300680324) (lf 1044943972181000260) (lf 79174300680324) (lf 79174300680324)) (lf 51132458639373) (lf 3350935) (lf 14227767374)) (node (lf 118208171548823) (lf 9076798002144061472918) (lf 1597504) (lf 8781587002582412951560)) (node (lf 57727112241161) (lf 1990887) (lf 360476) (lf 91269397528596))) (node (node (node (lf 1105927) (lf 135255903092846) (lf 1105927) (lf 1105927)) (lf 12416630952) (lf 7986913385) (lf 7896026214343152943150)) (node (node (lf 96216999387271) (lf 140753326932036) (lf 96216999387271) (lf 96216999387271)) (lf 44535523123217) (lf 3457357) (lf 9002650693891923230728)) (node (lf 119309428007061) (lf 1827019) (lf 6420223621556246741008) (lf 90169349013516)) (node (lf 128104447385737) (lf 16443580645) (lf 639004) (lf 129752439291926))) (node (node (node (lf 13355835527) (lf 7674674288259443916838) (lf 13355835527) (lf 13355835527)) (lf 42336097181701) (lf 3293449) (lf 524340)) (node (node (lf 114908697043081) (lf 9003074066341757288518) (lf 114908697043081) (lf 114908697043081)) (lf 15034097808) (lf 3309929) (lf 135249057988616)) (node (lf 122056462221454) (lf 6376054863) (lf 1008885487811166224) (lf 9076734909961325903884)) (node (lf 15973343374) (lf 16577847527) (lf 10603724830) (lf 101166210285606))) (node (node (node (lf 684626317392527492) (lf 8781587019075087368230) (lf 684626317392527492) (lf 684626317392527492)) (lf 57729259987013) (lf 3195173) (lf 7516831808)) (node (node (lf 117108257235091) (lf 1099009165458571374) (lf 117108257235091) (lf 117108257235091)) (lf 1098999269854716114) (lf 1597468) (lf 891787497708224520)) (node (lf 1368103) (lf 123709890961617) (lf 10200776728) (lf 17181032462)) (node (lf 4362412049) (lf 16040943819) (lf 92366493450280) (lf 1769540)))) (node (node (node (node (lf 4630585349) (lf 15839461484) (lf 4630585349) (lf 4630585349)) (lf 1107986675685179542) (lf 7986913395) (lf 589868)) (node (node (lf 9463480452) (lf 118761215098948) (lf 9463480452) (lf 9463480452)) (lf 61028331806791) (lf 3522881) (lf 14362214486)) (node (lf 118209782210711) (lf 123709622509721) (lf 117660831105102) (lf 1062968268442927112)) (node (lf 31338833158153) (lf 1925315) (lf 426012) (lf 135249863294996))) (node (node (node (lf 4764803079) (lf 8707691955289546227748) (lf 4764803079) (lf 4764803079)) (lf 4362592311) (lf 140753864851676) (lf 11677466670)) (node (node (lf 783713206245908618) (lf 8707800060372300988486) (lf 783713206245908618) (lf 783713206245908618)) (lf 53331750395977) (lf 3391835) (lf 7674512142180183867400)) (node (lf 972878684850667668) (lf 6510321741) (lf 79169132527632) (lf 114358605185036)) (node (lf 1044936279962468488) (lf 1892455) (lf 6420223629252828135454) (lf 8707800033984021921814))) (node (node (node (lf 40133852274697) (lf 118758396428326) (lf 40133852274697) (lf 40133852274697)) (lf 1630279) (lf 3244303) (lf 639028)) (node (node (lf 114358941221000) (lf 1044953874765250640) (lf 114358941221000) (lf 114358941221000)) (lf 14295916691) (lf 3285391) (lf 972867688592605192)) (node (lf 303139) (lf 15101321375) (lf 79172353982480) (lf 8781325797102559870990)) (node (lf 3154485265) (lf 15503777959) (lf 10604118046) (lf 14496874534))) (node (node (node (lf 756688309946753156) (lf 1153056755678101542) (lf 756688309946753156) (lf 756688309946753156)) (lf 57729259986953) (lf 3326245) (lf 14362001472)) (node (node (lf 954846693886673028) (lf 1153052362329145452) (lf 954846693886673028) (lf 954846693886673028)) (lf 47834326425623) (lf 95668450738220) (lf 1062924286098440200)) (node (lf 100617059377319) (lf 9445746397716005191888) (lf 95667712540696) (lf 1153012773601722382)) (node (lf 11216124825265393434640) (lf 15906717924) (lf 95662746484780) (lf 16509747268))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 129755660517446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 64324987297813) (lf 131407344877742) (lf 116553870114860)) (node (node (lf 13624254603) (lf 8707755016679445807160) (lf 13624254603) (lf 13624254603)) (lf 5302231115) (lf 3326247) (lf 622664)) (node (lf 47832447000599) (lf 122610110881991) (lf 95668451278894) (lf 8560181037701221892104)) (node (lf 2751782949) (lf 843843) (lf 123155503644696) (lf 8781587005880947834894))) (node (node (node (lf 4630814725) (lf 129757942218856) (lf 4630814725) (lf 4630814725)) (lf 4362543159) (lf 7986667575) (lf 116555749425196)) (node (node (lf 43433863553039) (lf 1107999865461932100) (lf 43433863553039) (lf 43433863553039)) (lf 1712209) (lf 3293509) (lf 16509788278)) (node (lf 31337759301641) (lf 123159866671256) (lf 15033983072) (lf 8781713103371979554824)) (node (lf 92919941079177) (lf 7047258149) (lf 524316) (lf 8707754996888236507156))) (node (node (node (lf 4765048839) (lf 8707755005684329529380) (lf 4765048839) (lf 4765048839)) (lf 175926223028280) (lf 3219847) (lf 116559910174766)) (node (node (lf 5435957263) (lf 1062968272603676742) (lf 5435957263) (lf 5435957263)) (lf 62128917192777) (lf 3408225) (lf 91268592222216)) (node (lf 1279072873654468620) (lf 15101305045) (lf 783705505100316688) (lf 17181016076)) (node (lf 1433647) (lf 7449927719) (lf 86865713922078) (lf 11006410788))) (node (node (node (lf 84122371432583) (lf 972886382303821862) (lf 84122371432583) (lf 84122371432583)) (lf 127008023044231) (lf 3440925) (lf 963870381587415094)) (node (node (lf 29139004465171) (lf 8781713142954398154832) (lf 29139004465171) (lf 29139004465171)) (lf 64327135043605) (lf 3187075) (lf 7674593206973476683784)) (node (lf 88255274378863047984037892) (lf 193520556818524) (lf 9664315408) (lf 108861181181966)) (node (lf 4362461201) (lf 15638249700) (lf 11274649640) (lf 17181229094)))) (node (node (node (node (lf 1138823) (lf 14497218640) (lf 1138823) (lf 1138823)) (lf 65424767508519) (lf 62129856946281) (lf 963870381587218476)) (node (node (lf 42333143965709) (lf 8781587028970692018232) (lf 42333143965709) (lf 42333143965709)) (lf 59928820162629) (lf 3424565) (lf 639052)) (node (lf 87421443301523) (lf 8191327264458147414166) (lf 13087719478) (lf 972891877848776712)) (node (lf 7046766631) (lf 1990885) (lf 92363808899100) (lf 1153052356020912142))) (node (node (node (lf 10000375941) (lf 134156257230956) (lf 10000375941) (lf 10000375941)) (lf 3825639449) (lf 135805928128694) (lf 917548)) (node (node (lf 87420906365067) (lf 17181638724) (lf 87420906365067) (lf 87420906365067)) (lf 44535523155985) (lf 3293511) (lf 6051171642093026263048)) (node (lf 101715094462601) (lf 1810643) (lf 9663905808) (lf 1153052355618258952)) (node (lf 128104447402121) (lf 7852564517) (lf 117653516156956) (lf 108861718052886))) (node (node (node (lf 13355786375) (lf 1071975469576732708) (lf 13355786375) (lf 13355786375)) (lf 1663171) (lf 3547567) (lf 12214255668)) (node (node (lf 79724190736521) (lf 8707908146763358076998) (lf 79724190736521) (lf 79724190736521)) (lf 1835217) (lf 3162467) (lf 14496628744)) (node (lf 10551960982613777399830) (lf 6510338135) (lf 819734301850910736) (lf 1062926485121695756)) (node (lf 131403384938639) (lf 16577798375) (lf 783713204097630238) (lf 129753378816036))) (node (node (node (lf 92918464454789) (lf 1153030367398641702) (lf 92918464454789) (lf 92918464454789)) (lf 1035945575395639430) (lf 3440927) (lf 5235114048)) (node (node (lf 29139004465157) (lf 1071984269159415912) (lf 29139004465157) (lf 29139004465157)) (lf 134705007239381) (lf 13087408144) (lf 9002758780282980319240)) (node (lf 1026913085091496068) (lf 123710025179345) (lf 9664593936) (lf 129751902421006)) (node (lf 4362444817) (lf 15638233256) (lf 92363808997416) (lf 135252279214136)))) (node (node (node (node (lf 872488965) (lf 135253889826896) (lf 872488965) (lf 872488965)) (lf 65424633159703) (lf 7584194665) (lf 123151745286188)) (node (node (lf 79174300680324) (lf 1062958370958917700) (lf 79174300680324) (lf 79174300680324)) (lf 59928551661581) (lf 3375425) (lf 14362001486)) (node (lf 100615582834823) (lf 9076798001593970114710) (lf 13086867528) (lf 9002947931467330224136)) (node (lf 3825541157) (lf 1892547) (lf 95661806960668) (lf 108861583835156))) (node (node (node (lf 1006706695) (lf 17181818990) (lf 1006706695) (lf 1006706695)) (lf 12416630936) (lf 7852597305) (lf 100067235512366)) (node (node (lf 96217938927759) (lf 140753461166148) (lf 96217938927759) (lf 96217938927759)) (lf 62128917192783) (lf 3457359) (lf 6051198663690790535176)) (node (lf 119309428007049) (lf 1728715) (lf 756683906530738192) (lf 91268860657676)) (node (lf 128105521160329) (lf 15638241445) (lf 14227767324) (lf 135249997512726))) (node (node (node (lf 13355901063) (lf 8707691956389057855526) (lf 13355901063) (lf 13355901063)) (lf 97926681079912863791333380) (lf 3326217) (lf 589876)) (node (node (lf 79724123619464) (lf 1153051260267364422) (lf 79724123619464) (lf 79724123619464)) (lf 15034097808) (lf 3342697) (lf 17180983304)) (node (lf 14899470486) (lf 6376054815) (lf 79172353916944) (lf 1108004264985149452)) (node (lf 130853629116558) (lf 16040911047) (lf 86866653708318) (lf 11140628518))) (node (node (node (lf 756683911430455428) (lf 9002947947960004640806) (lf 756683911430455428) (lf 756683911430455428)) (lf 40136939708425) (lf 3227941) (lf 639040)) (node (node (lf 117108257235077) (lf 1108016364713328750) (lf 117108257235077) (lf 117108257235077)) (lf 990910679573217428) (lf 107212987547678) (lf 936823494653018120)) (node (lf 88858040197222780681601030) (lf 141302345474265) (lf 756688305114120216) (lf 8781388847497343172622)) (node (lf 7583834153) (lf 62129722712141) (lf 11274813480) (lf 15570108484)))) (node (node (node (node (lf 2483134469) (lf 15973679214) (lf 2483134469) (lf 2483134469)) (lf 135252212498582) (lf 16577896691) (lf 5235114028)) (node (node (lf 9664831620) (lf 1044949469739221060) (lf 9664831620) (lf 9664831620)) (lf 44535523106831) (lf 3547567) (lf 15033303136)) (node (lf 7896026202252887867526) (lf 123709622493337) (lf 13087146062) (lf 1071975467697684488)) (node (lf 57728185999397) (lf 1925283) (lf 963870381587218460) (lf 8707601874500905631764))) (node (node (node (lf 1543626759) (lf 1153022670682914852) (lf 1543626759) (lf 1543626759)) (lf 4362592303) (lf 2105568) (lf 95665028399150)) (node (node (lf 783713206245908614) (lf 8781587036667273412678) (lf 783713206245908614) (lf 783713206245908614)) (lf 62127843418185) (lf 3440987) (lf 8707529810309797806088)) (node (lf 972878684850667656) (lf 6510321693) (lf 79172353753104) (lf 14496661516)) (node (lf 3020251173) (lf 7449944167) (lf 756691604051656734) (lf 9002947939163911618582))) (node (node (node (lf 40134926082057) (lf 1062940778772856870) (lf 40134926082057) (lf 40134926082057)) (lf 47834058006599) (lf 3326223) (lf 917556)) (node (node (lf 1543675923) (lf 1062968273274765392) (lf 1543675923) (lf 1543675923)) (lf 14430134419) (lf 3342703) (lf 8707601867903835865096)) (node (lf 319523) (lf 14967038111) (lf 9664266256) (lf 90169483231246)) (node (lf 7583686701) (lf 1908841) (lf 783718697226567720) (lf 127554489745446))) (node (node (node (lf 1138699) (lf 936849882932084792) (lf 1138699) (lf 1138699)) (lf 57729796874309) (lf 3162407) (lf 15033172032)) (node (node (lf 116558232961156) (lf 1153056760509939822) (lf 116558232961156) (lf 116558232961156)) (lf 52232641372183) (lf 10939269164) (lf 1098953083654275080)) (node (lf 100617059360903) (lf 1013431976714764496) (lf 10201071640) (lf 8707691943194918322190)) (node (lf 3691421747) (lf 62129856700463) (lf 954858784151683116) (lf 2097220))))) (node (node (node (node (node (lf 1106053) (lf 134153707094086) (lf 1106053) (lf 1106053)) (lf 11363716797751741530132) (lf 131407344877742) (lf 117653515960364)) (node (node (lf 13624270987) (lf 9076689898154307928120) (lf 13624270987) (lf 13624270987)) (lf 5302214667) (lf 3178801) (lf 7516831816)) (node (lf 30238650327059) (lf 135804250415303) (lf 13087653934) (lf 8707754990291166740488)) (node (lf 22542605918217) (lf 106994141370981130044981282) (lf 10201464856) (lf 1044953870336065550))) (node (node (node (lf 9463472261) (lf 130857453863016) (lf 9463472261) (lf 9463472261)) (lf 3825655833) (lf 135805189939383) (lf 14227767340)) (node (node (lf 43433863667727) (lf 127557845188676) (lf 43433863667727) (lf 43433863667727)) (lf 44535523156041) (lf 3342661) (lf 7674476113383164837896)) (node (lf 31337759285257) (lf 778333) (lf 917571) (lf 9003074032256896827400)) (node (lf 128104447402149) (lf 7315693637) (lf 589852) (lf 8707800032884510294036))) (node (node (node (lf 9597689991) (lf 8781541981979301953572) (lf 9597689991) (lf 9597689991)) (lf 565315) (lf 3326211) (lf 117659421818926)) (node (node (lf 1140957193) (lf 1071975471858434118) (lf 1140957193) (lf 1140957193)) (lf 53331750363153) (lf 3490145) (lf 9127362568)) (node (lf 10478164980977407000588) (lf 1843421) (lf 783705505234534416) (lf 6789140486433576091660)) (node (lf 3154436111) (lf 7986798631) (lf 86866519228446) (lf 114360215797796))) (node (node (node (lf 92918464454791) (lf 8707755006783841157158) (lf 92918464454791) (lf 92918464454791)) (lf 126458200121538) (lf 3522845) (lf 117659958689846)) (node (node (lf 29139004497941) (lf 9003074071839315427408) (lf 29139004497941) (lf 29139004497941)) (lf 12544308438262509879316) (lf 3219847) (lf 972868788104249352)) (node (lf 88255274414891845003001860) (lf 1585320401457348688) (lf 116557896908816) (lf 114358739402766)) (node (lf 7583834159) (lf 128108541542568) (lf 783718698434543656) (lf 108863999754296)))) (node (node (node (node (lf 1204359) (lf 127557308317776) (lf 1204359) (lf 1204359)) (lf 65424767508503) (lf 7584211053) (lf 12214255660)) (node (node (lf 42334217707533) (lf 936857579513495620) (lf 42334217707533) (lf 42334217707533)) (lf 44535388872717) (lf 3522869) (lf 14362001484)) (node (lf 87421443301511) (lf 9076798002144061571222) (lf 10939662400) (lf 8560226073697495678984)) (node (lf 31338833174537) (lf 1876163) (lf 4295327772) (lf 7674521155976508391444))) (node (node (node (lf 11074117765) (lf 135255768875116) (lf 11074117765) (lf 11074117765)) (lf 4362543129) (lf 1112522164304265398) (lf 95661807009838)) (node (node (lf 96216999387275) (lf 1062977062656868420) (lf 96216999387275) (lf 96216999387275)) (lf 53331750412361) (lf 3342663) (lf 6124958618387998687240)) (node (lf 119307280507017) (lf 1810635) (lf 711647911062257680) (lf 78074720927756)) (node (lf 101716168319113) (lf 6778560549) (lf 7516815388) (lf 114359276273686))) (node (node (node (lf 10134610055) (lf 1153056755543883812) (lf 10134610055) (lf 10134610055)) (lf 1728707) (lf 3178761) (lf 5100798004)) (node (node (lf 114908697059469) (lf 1153049061244076102) (lf 114908697059469) (lf 114908697059469)) (lf 15034097808) (lf 3178857) (lf 127552476479496)) (node (lf 10551960982613777399822) (lf 6510338127) (lf 819734302119346192) (lf 7674737324360576057356)) (node (lf 11745411214) (lf 15638257863) (lf 86865713987614) (lf 135250937036836))) (node (node (node (lf 92919001325701) (lf 972891879862042662) (lf 92919001325701) (lf 92919001325701)) (lf 1035945575395639430) (lf 3473695) (lf 7516815424)) (node (node (lf 46732801187861) (lf 1099005866923688040) (lf 46732801187861) (lf 46732801187861)) (lf 121510599237781) (lf 107212584845336) (lf 1153012773199069192)) (node (lf 1026913085091496068) (lf 141302345490649) (lf 83565836730392) (lf 130851414065166)) (node (lf 7583834157) (lf 7449976939) (lf 100066832859176) (lf 13288128580)))) (node (node (node (node (lf 1409359877) (lf 17181573200) (lf 1409359877) (lf 1409359877)) (lf 101167352037526) (lf 7584194641) (lf 7516717100)) (node (node (lf 79174300680324) (lf 1098987168514752580) (lf 79174300680324) (lf 79174300680324)) (lf 100344237589254090412032012) (lf 3408193) (lf 917582)) (node (lf 118209782161559) (lf 123709622509781) (lf 1597512) (lf 9076734907762302648328)) (node (lf 2751766537) (lf 1892515) (lf 95665028186140) (lf 114359142055956))) (node (node (node (lf 1543577607) (lf 135256305746036) (lf 1543577607) (lf 1543577607)) (lf 516147) (lf 17248985325) (lf 954858784151830574)) (node (node (lf 711647915559436422) (lf 972891882009526342) (lf 711647915559436422) (lf 711647915559436422)) (lf 53331750412305) (lf 3539285) (lf 6124985639985762959368)) (node (lf 828746454143238280) (lf 122060556353738) (lf 92368640737296) (lf 9395798028)) (node (lf 828755251310133384) (lf 15906676901) (lf 14362001436) (lf 7674593214670058078230))) (node (node (node (lf 13356032135) (lf 1153022670817132582) (lf 13356032135) (lf 13356032135)) (lf 97926681115941660810297348) (lf 3457291) (lf 622644)) (node (node (lf 114358941237388) (lf 9076870049835984470086) (lf 114358941237388) (lf 114358941237388)) (lf 5839167571) (lf 3195245) (lf 6125057697579801018376)) (node (lf 14899470478) (lf 6375989279) (lf 9664200720) (lf 81373390077966)) (node (lf 3154485289) (lf 16040911015) (lf 10603823134) (lf 108862791794726))) (node (node (node (lf 756688309476966532) (lf 1071975469710950438) (lf 756688309476966532) (lf 756688309476966532)) (lf 57729796874311) (lf 3260709) (lf 116555749425216)) (node (node (lf 954846693886673028) (lf 1153051262549065832) (lf 954846693886673028) (lf 954846693886673028)) (lf 1098999269653364884) (lf 13087522846) (lf 118756383162376)) (node (lf 88859811084653856798556166) (lf 141302345474257) (lf 963853888912719896) (lf 7674593210272011567118)) (node (lf 7583637521) (lf 62129722466349) (lf 95661001654316) (lf 15838576708)))) (node (node (node (node (lf 4630618117) (lf 16376332404) (lf 4630618117) (lf 4630618117)) (lf 1515577) (lf 16577880275) (lf 622636)) (node (node (lf 25839664226315) (lf 1062963868517138500) (lf 25839664226315) (lf 25839664226315)) (lf 61028197556295) (lf 3178821) (lf 1769499)) (node (lf 1253401) (lf 123159866687700) (lf 1597518) (lf 140751984984072)) (node (lf 57727112224777) (lf 1990851) (lf 12214255644) (lf 7674593213570546450452))) (node (node (node (lf 2617368583) (lf 1062939679261229092) (lf 2617368583) (lf 2617368583)) (lf 4362592287) (lf 3162371) (lf 11677564974)) (node (node (lf 1187857) (lf 9002947965552190685254) (lf 1187857) (lf 1187857)) (lf 44535388905489) (lf 3473755) (lf 8781316786604770230280)) (node (lf 237595) (lf 6241820749) (lf 9664036880) (lf 127552744914956)) (node (lf 3020201997) (lf 7047274567) (lf 756691606333358110) (lf 1062968269382451222))) (node (node (node (lf 79790579942186610048679940) (lf 1071947978161815590) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 47833655336967) (lf 3277077) (lf 12214337590)) (node (node (lf 10134659219) (lf 1071975472529522768) (lf 10134659219) (lf 10134659219)) (lf 8929188018558074372242) (lf 3482023) (lf 8781388844198808289288)) (node (lf 1351843) (lf 123160269340830) (lf 79170072313872) (lf 91268994875406)) (node (lf 4362461225) (lf 7584161865) (lf 92363272060968) (lf 129753513033766))) (node (node (node (lf 1006739467) (lf 1062950674377506872) (lf 1006739467) (lf 1006739467)) (lf 44535120437257) (lf 3211559) (lf 917568)) (node (lf 116558434312324) (lf 65426780905495) (lf 10939662380) (lf 140746615717896)) (node (lf 8486285992611741450374) (lf 1153045214564942040) (lf 10201169944) (lf 1153022669206519822)) (node (lf 31339638464533) (lf 13503521126143666995246) (lf 95665028186156) (lf 114362497499206))))) (node (node (node (node (node (lf 1138821) (lf 135253218738246) (lf 1138821) (lf 1138821)) (lf 1499191) (lf 16040935598) (lf 426028)) (node (node (lf 1155085) (lf 1153030368606601272) (lf 1155085) (lf 1155085)) (lf 128656485138570) (lf 3211569) (lf 917576)) (node (lf 47832446984211) (lf 119311441649815) (lf 13086818356) (lf 9002902895471056437256)) (node (lf 3825541159) (lf 1892581) (lf 86866519113756) (lf 1071975468100337678))) (node (node (node (lf 10000343173) (lf 135255500439656) (lf 10000343173) (lf 10000343173)) (lf 35737953542169) (lf 135805928259798) (lf 14362001452)) (node (node (lf 81604190059559036492267526) (lf 129756868476996) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 53331750412365) (lf 3162439) (lf 5460875831733246869512)) (node (lf 1261038683667218440) (lf 104576584825608356753915930) (lf 83572547584016) (lf 1153051256106614792)) (node (lf 101716168335497) (lf 7315693605) (lf 5235114012) (lf 9076734914359372414996))) (node (node (node (lf 10134560903) (lf 9002902910864219226148) (lf 10134560903) (lf 10134560903)) (lf 581699) (lf 3350935) (lf 11677859886)) (node (node (lf 5435957261) (lf 1108004268877463622) (lf 5435957261) (lf 5435957261)) (lf 62127843385361) (lf 3514795) (lf 108860778528776)) (node (lf 1302559) (lf 1810645) (lf 783705507516235792) (lf 738667309266403340)) (node (lf 7449468967) (lf 6912794663) (lf 10603560990) (lf 14496858148))) (node (node (node (lf 92919001325703) (lf 8781541983078813581350) (lf 92919001325703) (lf 92919001325703)) (lf 117661100425350) (lf 3359007) (lf 12214730806)) (node (node (lf 46731190542357) (lf 9076870055333542608976) (lf 46731190542357) (lf 46731190542357)) (lf 134704738771155) (lf 3416479) (lf 8707610875103090622472)) (node (lf 88255274414894044026257412) (lf 193520556818512) (lf 117657408552976) (lf 14496677902)) (node (lf 7583686673) (lf 128108541542568) (lf 783718699374067752) (lf 114361557975096)))) (node (node (node (node (lf 1204363) (lf 129756331606096) (lf 1204363) (lf 1204363)) (lf 30239992635415) (lf 7584211049) (lf 5100797996)) (node (node (lf 42334217805837) (lf 118760543928388) (lf 42334217805837) (lf 42334217805837)) (lf 59928820162573) (lf 3473723) (lf 917580)) (node (lf 100615985504407) (lf 9076770979996205891734) (lf 548928) (lf 8707800026287440527368)) (node (lf 57728185999399) (lf 1925351) (lf 5100634140) (lf 8707538824106122330132))) (node (node (node (lf 11074183301) (lf 17181802604) (lf 11074183301) (lf 11074183301)) (lf 101717107875993) (lf 135805122822326) (lf 11677368366)) (node (node (lf 87420906365063) (lf 140753058463812) (lf 87420906365063) (lf 87420906365063)) (lf 62127843434569) (lf 3391821) (lf 8707502788712033533960)) (node (lf 119307280490633) (lf 1827027) (lf 86871082516496) (lf 82472767504396)) (node (lf 128105521160357) (lf 15906709733) (lf 622620) (lf 127553416003606))) (node (node (node (lf 11208351879) (lf 7305739406784581795878) (lf 11208351879) (lf 11208351879)) (lf 46734412161093) (lf 3211529) (lf 5235015732)) (node (node (lf 114908697059465) (lf 8781713137456840015942) (lf 114908697059465) (lf 114908697059465)) (lf 1712272) (lf 3211625) (lf 129751499767816)) (node (lf 10671538318) (lf 6510338079) (lf 79169937997840) (lf 972891878117212172)) (node (lf 15973343398) (lf 15638257831) (lf 86868935311390) (lf 17181212708))) (node (node (node (lf 92919001391241) (lf 8707800042780114944038) (lf 92919001391241) (lf 92919001391241)) (lf 44535120453701) (lf 3178789) (lf 622656)) (node (node (lf 83418980840614172431630340) (lf 140753059381352) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 134704738771093) (lf 13086818332) (lf 7674674271766769500168)) (node (lf 125355399856260) (lf 141302345490641) (lf 83570400133144) (lf 135249460641806)) (node (lf 7583670289) (lf 16040960235) (lf 1008898681950699560) (lf 13959299140)))) (node (node (node (node (lf 2483101701) (lf 15571026024) (lf 2483101701) (lf 2483101701)) (lf 135252279746710) (lf 7584161873) (lf 524332)) (node (node (lf 9664831626) (lf 140750776483908) (lf 9664831626) (lf 9664831626)) (lf 100344827939109294114947084) (lf 3506497) (lf 14227996756)) (node (lf 100615985488007) (lf 119311441764505) (lf 1597516) (lf 1044953869933412360)) (node (lf 7046766629) (lf 1990891) (lf 11677319196) (lf 129752305074196))) (node (node (node (lf 2617319431) (lf 17181884534) (lf 2617319431) (lf 2617319431)) (lf 11585104751532353863706) (lf 2105589) (lf 95665028333614)) (node (node (lf 783705509597364358) (lf 8560226107782356140102) (lf 783705509597364358) (lf 783705509597364358)) (lf 62127843434513) (lf 3424599) (lf 7305577260705321746440)) (node (lf 972861642219094152) (lf 6510321749) (lf 783705503087034384) (lf 108861046964236)) (node (lf 1044928033423917192) (lf 16443547813) (lf 917532) (lf 936831191234412566))) (node (node (node (lf 40133852209159) (lf 936839987327434790) (lf 40133852209159) (lf 40133852209159)) (lf 97926681115943859833552900) (lf 3162383) (lf 117653516173364)) (node (node (lf 114358941237384) (lf 1153052359779008582) (lf 114358941237384) (lf 114358941237384)) (lf 14430150867) (lf 3244399) (lf 7305649318299359805448)) (node (lf 122056462221454) (lf 15101321431) (lf 79169938063376) (lf 82472901722126)) (node (lf 4362461229) (lf 16577781959) (lf 10603839518) (lf 114360350015526))) (node (node (node (lf 756688309946753158) (lf 1153052357631524902) (lf 756688309946753158) (lf 756688309946753158)) (lf 44535120453641) (lf 3309861) (lf 14227767360)) (node (node (lf 116558434312338) (lf 1153052362060709992) (lf 116558434312338) (lf 116558434312338)) (lf 1761367) (lf 92363808899107) (lf 1044909887320522760)) (node (lf 88859811120682653817520134) (lf 141302345441489) (lf 10200907800) (lf 972868788506902542)) (node (lf 7583834129) (lf 110016382146554406048989228) (lf 95661806960684) (lf 15972810820)))) (node (node (node (node (lf 2483200005) (lf 16510550134) (lf 2483200005) (lf 2483200005)) (lf 35737953558581) (lf 7852433461) (lf 7516831788)) (node (node (lf 25840603766799) (lf 1071971067906097220) (lf 25840603766799) (lf 25840603766799)) (lf 61028197523471) (lf 3195205) (lf 1769595)) (node (lf 13745439023113) (lf 119311374647448) (lf 14228676692) (lf 8707908112678497615880)) (node (lf 7046897705) (lf 1876069) (lf 5100797980) (lf 936830091722784788))) (node (node (node (lf 4764852231) (lf 140748494766116) (lf 4764852231) (lf 4764852231)) (lf 4228309023) (lf 3187075) (lf 11677581358)) (node (node (lf 1140973581) (lf 9076734941847163109446) (lf 1140973581) (lf 1140973581)) (lf 62128917192781) (lf 3318163) (lf 8707538817509052563464)) (node (lf 253979) (lf 6241820701) (lf 783705504295010320) (lf 129751768203276)) (node (lf 7315234853) (lf 7047274535) (lf 783713199668428830) (lf 91270471270436))) (node (node (node (lf 79791760605864921497911300) (lf 140748628983846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 98531217785703672605851654) (lf 3424537) (lf 963870381587398710)) (node (node (lf 115458788458643) (lf 1098997070293794896) (lf 115458788458643) (lf 115458788458643)) (lf 1744981) (lf 3252619) (lf 9002749773083725561864)) (node (lf 1368227) (lf 1843297) (lf 79172354015248) (lf 101164599672846)) (node (lf 3154452497) (lf 7047028777) (lf 1008898681950535720) (lf 130853024677926))) (node (node (node (lf 80396297311661228071944203) (lf 140749836943416) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 57729259970569) (lf 3227943) (lf 5235114056)) (node (lf 1237015) (lf 12618104422856248672278) (lf 548908) (lf 7674737322161552801800)) (node (lf 8486322021408760414342) (lf 1153045214564909264) (lf 10201186328) (lf 972891878251429902)) (node (lf 64325255864357) (lf 110620845065368920025317422) (lf 11677319212) (lf 14497136710))))))
set_option maxRecDepth 524288 in
private def p13731 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x41c11b8441050a01fa274c04d09d1246e1e38174898f251c062892c85df0bbc48d444980a21382193c2e3098d05f62248326809f013c0be496d832a0eac101805d08e205924b4c02f12d1139e1d684e692d700ac07d448f8746251a1e1c01900c10c0e1818301066903be0778164852f0a5c247832686230f0c1884969835e0ecc0b5496383fe258a4b3c053123d25961d6825292c70eac0b2445d879a2492077c45d01dd258602f893102e925561e683e69293105c13a83e0924f04b449341cb808a032c04081ca928f006c0de816283fb00840fe816492530104104817692470c1c25e43b7876e05aa194c32906191cb649084cf07c10cbe197837a88eb010c1e3831082d300a40b4445d88ba11d2273c02304aa03e616f80f889630efc25844e3877e06440ba44dd880e072c49c800f09b9120e1e38043038e0a6424141cb878e010c203895502e905f60e5817c85d30bb4174443d86c610f42614187830e0532221c28b088510e61a28438831f01040c7429b807a0a6a258c4b7082e12c226ec2070235131e1d482548207040c13044c5838a05d222cc1c508b112be10484ae897f06ac0248072897b012c48b44b9809609aa258c9290961066e041819a896f00f40e283bf02e912c61d083e0895f2474250c4a11271120e241891c85370a6c1e381c509050f46488872c872f0e5c1e84459815211640ba4483895a120c0ba417d87aa05f224dc3bf096d0fde20683f6890b00dc4a3414d808612120a0c159124504f609e8140827f04fc0a6416182b205820b2c15902c9050e09e8142828b04f40a24257848a095a0a5c13f0295052609f814882e7056c0b94261848e09820bac15b02e9119624d84648923131c26244458922111222dc49108b5114e2488452895712fc255407f89ba01fa247c4dd096110f6273843c88ab139c257400389c6000a193c4bd064d10f625c8326846f123c11b407f88aa01fa001c43d00051116222800285370f1c021829b04bd250e1e98264927f0c5449f49418266250a49cc043129124961248940923b010c49c419b849624920b6c35502d9031e0cd80c684cf014c133428780a624720bec15f02f905be125828682bb05740b7416b82ba05aa16ec24d05b905a60ae81688217042c00844b7831612da495c04b09c30f4c48a44838922120a0c7c18f09c10f461e88426896f056c0e3840f12550bfe19384b705fd256600380b692770f5c49d4255848a09520bbc15b02ed13860ad83bf12b10c460ad831089770c9c25bc4b709c212ea4afc05104d90eee1d083bb081e0f824abc0c500bd10ae215845289cb014c4ab42e985d20cd226fc3cd04d30924025826889ab139426a445789c6115a26bc4df09ad0fde0e083a505260fda23dc47b03f12576097802700e9251e0ad8189128d256e1d789508403080417180ee890b08244a4441b883610a21f2c3cb07c911ee242847a92b308240bb43f787da0fda4abc3cd123925560e180b689431284255417f82be05fa4a9c00f0131082e0ad8037078a082a4a8c3ef07f1253e122801904a925361e4840488d31184234494b82b60f1410981769293056c1e38176928f07140ba44a1897e1202188c1c702e90c3e187832f0621015602a84a0928b084c4a24451897e114204ac02501960252063c159018d25160ad894488b311fc26f8458928b0efc020817684cb09241324943836601da4a0c05104d124fe1a1835706f524f6088835b061924ee182826488070fbc20144d386b20552217c3870712100a215c49109a502560408094870310ac1c8842e86ff0e04194837e894f00e4253420b841605da49cc3c704bf091c12f493787a6100249ac24700860982499c03700861c1a498c407089924be0e180ba925b017c238c47109ca113a244c4df091124ae1f081751253101c266448589c61212253c24704be017c25384e3089902d6006800f01691f6e1e483e482cf0564245816684a7091412947c989c6129a3dfc7bf0fb6060c3e447bf832e062c3df416382b2058a493c04700e11cb61e483e2888709141d0827b04a5031e0fe83a3003e059204dc09b018e02fc3b2409b8e5a030c39c4097812e001c04d416d827e0904052814c81fb1314263849681ef03dc00480fc80f3057401483b7035a05b203bc079000a01da220c00308861102492c3f1050d117e270845e92470e8c0b1491d84922472135c249079a09aa133c24904cd128e25f84a2924313942384267860e099a48fc3cd12292476183826a923700bc07c4479860a10b2223c44708f1246604280b4922f09241334915849209a2250c249094111b6224846c89b30fbc20044a187b209a2079c0f101e60042136c24904d91236250845d89b21172225c44b0919127e272849e896711842614449889212ca245c4a3097e11da231c48b09c2118a489c3cb07c50fae1c3842887d30fa41c383ea872f0e441cb840092230e1c1c48400921f0f44214490d8862205a485c04500e6001c05a4909892a11862738460920f092c1268334920b0b54172490385aa0bfa480c22f0275132e087815289330ec41f1440988de101e271847a8177101c1c78408817302e400580ba887f112c24c4385887e132c1c244e981ba0042249c49308cf13a423348ff856623f61a6836486d304f419d814086cf04fc1a7823d02950c961b4832506cd) (q (ReplayFast.packedGroup 6 0xb361c980cf07322744166439991de26a413888aa871b0e641c683f8935309243ff488f84e21fc238bc717113209c446c471784ea09bc452439384920e4c4e6888e82cf008c0b3439384920e4c1c689a907c61c5a4eac7f10ffe09cc36549d38a2a241e483824b049a27444e9836d06e60cd24e9c249139a27024e8c24b049a0dbc1ba8334920f2744483882093a309243fd826f101127361c9838d07c5117e13f845e920f273440a837306da241a4e7c28f0fe914661a6834b0a31144e1a68512939b0dac1b8890693970b8c12b49c9870e0e3c1fc49c7806a271a081c4070f92040c0bb49c7802e048c0cc8060938b1b2c060876693870a34245401d874a00724e0c817101609d43ff49bf857e0acc33f4193874e064a2a1c02304a9064e0df819302c510ae01b81890a8506460c883bf0192105c21549bd826601d24b0c189018a00dc4b0401d803a26f2023c20705ee011a00ac039002a0494030420b831a082a49ac3a104fe253a215c3e1085624d22a1c40d0a8512862508680937b0a4c12943c384fe0f0a4ddc3d7124926e61c38426936f0f1c0c184c50812263a4dac1bf02c526ce005816e93630dc41814223844611aa4abc019074a09520b3c3ad02cd01c602280708027004c0c48956820b005c0824935806e062402f4681878e24d22acc1ff1141155e2ab85590abf0ae42af4557858a0b04340415b8122056a0b3c16704ad0b2616182c90aad03d600680f4935f090c07e832493470f34132478786960d8a258c18b09610eae00f83aa89bb005c3e2407f808601fa053c04d09b900ee01d80a68eef223c4d186f58dea09ec38b44c7898e1ddc0e38786935b002c002809884db014c13640918016001404842eb85d61aa40648764934f223c37a89a70e2d07660ec86169357078c0f585fe88530a4c39c439d84fe2262189c24d073a0e4c21483129183021c0a1488f911e229413988c09353223c37a89a784e21c02447c27904fe223a2adc5610572156a2d4c33b06720cdc2d442eb8182030c36442e785d60b9a4d2c461011d268e45a88d904f21c2a4cac04b005201ca484c26d07220b7243ac04b01ad1f7e0e481c50fbd131e0e481c510e9111604080248293003400280fa824f107c2224101829204040934157800e055a234c469098d1116222813c8bdf265433d4463801e00240494227844e05ec072444581da118a012c02501250816168873881d703b420f820481c7038c0758444827b0cfc076813c88d708e4121446388c60812016c02d076d03d600280f487ab07a42f7417f83a207341ea817e82af001405b411986b604640ab417b9212090a073c33f01ce04f2089c11302f5049e093846a88bf09c437f412788be049a4c4c02500e10f2e1e5898893430b7419a440b9032206c2058816932f01240bf446988d2265a4cac1f70d35042e086810a92db011403945df83e207ac2ef44c781420d5409f4195832a131a4b2c01f12d91cb601b872c92930ef44a444b184f612c21d5c3ab132905261a98148898b00f4262493b80960e0a48dc02312c912de021891a864f008419343ff831612da1f6c24912750f0614f840d078207241f683fe92d70ed44b5499f86720afc1b2408f8682023a4cec34104862424047499b86760d8c259897c91370cfc44d49978682265a4ccc34b06760d8a4cbc08b028525ae016815c87fb0fb41fe49538056254c4b544e3806e138a273c49f09cd046e01183ad04a9011e02380dd0252046a4cac20302c9263e01183ad02c510161e0840485330a644c74405818210120fec3ad03f9264e1e689889323030402f40e981d20592253c3a104a512161e384848807070c2014405853e129a1f7c3ef07a610124aac02d076a05aa077c3ab040603ba4a6c1af12a91cb60c481c502460824083893102e5115e2048162870703440adc02500e504160c2805e814f056c22b840702ea05cc0538383020a000a2a3c31904c9151605e80b88927124c1214487890e07e22a1c1c708f60c42245c023075a122c1084459807a1162245c48b04a5150624783a30e5914ee1f7894c8a73150c2a282a50a8114de29b853b0a72076c2a9453b83ae079429d45378a6e151c0f6853e931f0f042534939875e24e41fc498d8086126a247c197091d262e01c826093130ebc1f1447188e201724c3c1b307d1260e1bb82ca890f24842434401839202fc0fc439b8726260a1cac395073610024c2c23d0485260e1cc84009303065c3968140829304040a4408f811e050a4bfc179045e06e24bec33b01c925ee1ad811902a510861c88387084125e6087814e92ef0d6c088815092eb0d6c0888152822f045c0a748b7856a0d3419d889b09660d92199c33306620c3244dc08902851c3644d870d04e622da25ac1790431112e1ab831906f5107620e82dc842b05e40e7417b82f608521bfc44b09690b6618c837e81bf0b6406f446588ca12d24b9c35706320df2150c283054111060d6844092e30d64265496f87ae0992072c0e5027924e61c783e28c771904127863a91ab096c46a42e785ce0cd20a2c33d011e03b40a2492d8166134a220c02900e90a16115865a84bf0f5c134424782de0cd211bc053122d08461d68946841f00a40b541bb8326251a083c0330182017203fc159048e113c2268921080e1f240b1893904be09840dd8211041e) (ReplayFast.packedGroup 6 0xae3d9802b0edd040e01387e0818b01543f0407f8302067c03f4095873206fc243407f937a1faa01dc0db01dd009e3fc803b0da201fc3b780271026033c081402780fe1dbc01d86d10306009c4e18094804f009c403803b0da2012c13d80c4820701fc3b7802300761b440138807030611744958827020605042378407092604163d98923103d040e0de84450e8101fe01d86d1004e201c025807f102612c4062c91f104d01fe01d86d100fe1d04068809680ff00f401d86d1004e201c0c1821108de101c1888047925620c201dc027100e005c3fc807f104e0f3440f828708ba1ecc3b78047018200ec3a0407f8ff20eb401b8027100e0efc13f82cd00fe126c41681c307de20c205bc45d100d013622e876e808f071401388070306011c1cc882d00fe0134413407f806e060c1df827f09c6101c0b1404d804e264c4034047838a00dc2378477080e1144188817509ce20c41dc827d103e204c0cd8265008b26c4165403b804607140c1821100fa00ec2374027804e011436882730ff10116013804d078e010c0c187f9004609bc409881f008e25043f5804508fa24841cc8963105a20d44e48498808b05d4262892903861dbc3d9804512b2249a013c7f9009a01fc36881771026011c12c818302e2009c3f581b3025601da03fc04d078e010c00b80b7102601fc3a0801b018a25841d384f1038620b429d8830816f005c02683c70086060c24180c9106204141e4844f089a2484203839902ea100c416407f802e060c03f844d09ce13b43b7407f878e010c203831102ea24bc418404d8086209c1d1807f016e1b4400b81910036013440940b7904e0e8c03f898d078e060c35086a302ee204c05b848f09d611bc23b84070f92128c1ff891d0d020d443fc848b02360a4414482a105aa05f203fc07f104d02de413804d00ff09c43fc404d8e820e8c1e3804303061a84351829b0da2005c0b18407090a138c3b781c3019a020405b804d0f66040c03f806082c7005c1d1844d08de133402f816303de0f8214dc3a3078e060c0e5846f093a13341f08413105a20dc3fc8023023605960b2841f086a20d20e5c40703960ffc3b7417783060a6c3b78177012b02543a04297893220d20bbc18313861fe2023c0d1019e1d043b781bd136e1fe2013c0270f3207f42378477103e1f24251868102360bdc16f812d063d009e1e38043004e11f42548177008e1a020ddc927103d05c640381711282207a0b8c7b3075a060c0b886a10d461fac10c814d095e082423e84a10a96127c49082f905f6046c48d839303760aac14b44f1820a24c407044ed819a025a275c1970a81119611480fc81db03b4232445f8042272a1bcc27b08bd004e01b8012832b0d0c1bc40e1806e038203fc18300fd006e00d819481fb03f41b1433f867e1e2c0e2887688af1f7c22b449380820c4441889451049115e3ae81c70ed909261a18248872b057c22b8395039d054e1ac815285530aa439f81c1037e1cc21bcc357062a0de222bc45709f214040f6850288af115c27d81e509f9115e0eb81db0a190cfe0e481c70ef10b9641c81bd0e910a5e19e8283052d0aa60e081bd0f950a8615482a0858b0f344af42c3858a0b0c2af414b8926052a085c00b000a042a0a8c25b118d053e059814e82170d6408580af02a105ee1a5842881cf08b40bd80e683130cfc07682e4830b005c0c2803708ae05da070c189062100ae040802b01c113a601e831081d3007c24f892101d2150a273c033132110f6028891688530cdc1b143f9810605ba070c0e109d1042e070810a81e70384079401181c200421cdc915071e05ba1aec0cf12d904a62fa8601014a1702013c0dd0252009c273432184be0c2a189c3cf0356265a082c03702090bc61bb8320859b104c1d28023037e260215cc41f02c90a76068898884970ad447e424985ae0c54178413f85720a9c4df868481c31454166851101c213d411e89d30a4613cc276851d055a0c94260851708ce04fc124824f0a3e0c5c1ae824a84930e6c12487ed053e1fda070c4ed053a0384291831b07f10386278833b053a10a4261846106d20384276888f062e148428884f106760d7c21484c9087e088c27683130a12142c1148979048602cc11d8504862713c4291831309662662189c4eb09e10a7628982490ffe13b4189852113a6148c289851f09da0c4c28c839b066e0b5440d869f0d3a10f414e851c8a27274c27683130639141e059897889df022c10244eb89d6050a276c51509da241c29144ed86be13b421d855689db144c27684ef1336141a214c42906c51bc613a82810de112ee25d890289d7145c278808b09d510a61a6851c85eb146c4be415581660552173c28d05161cfa126c7ef0852203a125c24b049a0ba417382f48aaf1e143fd42c98aae0afc16449a584f21bca07ec0fd048524164d284c2910b0a9c1b244f3869a0d3c279431384920d6c088897b0625119619f841f12090b9609e846505c90d1e109888485eb0d1c17a49a98fda0bf43fc48eb84e61b32447c24d068e0bca3c2c2491012273413888288e2f023c28dc4b30649136e261836088b70d5c18543f9859a1452054c07d09b6116c0544399874e26d2166c9a9059a273438b42cd939a0b321c9c1bf131d0e360df89b6859b26a444782cd071a26a43c288e9073623ac14f840d0a35))) (q (ReplayFast.packedGroup 6 0x11e11c8664800711bc0238002816f011c1c2401b80360932057c7fb014f0ddc3f840a584761912027c34d009d01fe1a6869280fb0d541fd80a502da11b41504079845a03f2030c905133d017e08483530295013e112823901f901360578116808f011c287401586ae0052024c9bb0615011e29281ed09fd010620f8188804f0e04013401d8426061200dc01b003900f60878979026a02ac057802c8077071401e817280730e54085402d872a03ca008c395002100ae020894a8053007c01d40278846004a00ec2e70e69006e12682e7139d005616b83150619004e00d8013104e1fe400a827f0da209c4403804b0056207a00dc013104e1fe400a827f0da209ec4098271100e24ac4188049009600743f5801b0f9a103c013847d08fe135426b8433106e20d421a882d07ee1d041c181a30fc2071c1fe40278026209c3fc801504fe1b44138880700361f34495881f004e0c1c3d984930fc2068c0b440278026209c3fc801504fe1b4413884bd100d006e00e87eb002a1fe4009882704e2201c024881f04fe1b4400d812d025e1ecc3cc80c708de101c49480c4803700543fc8013104e09ec4098271100e09fc368804b053a1d0400988270ff2005413f86d104e2201c49588310742103c00d401d8026209c3fc801504fe1b4413d881304e2201c49588310096207c1d08133053a1d0420784410f9a006e4a38027037a11cc3f0848907b21004492876e802b00e440380490ff2004c41383a1008e00543688029106a006c24f804f105a00743a0802d07c21344228893505be0064210804c805b004c4138181033a00b43e6404f82c600a60148013104e005436887f90036127c49a82df08660c9c40f87eb106e1e641bb81310645013649284e70edd01260098049104d00a6014883680930efc0624029802a1b443fc8013104e006400d849f094e204c1468741088620b40148935009225ac3e6404992421fe4009882707420592014c013104e060401440478026209c02384171025011e023881e8073004c41387f9002a1b4400d849f126a0b7c1d081a1103e00e44a48813008f260c41b4039877a00e426684d10f9211444c583c305ee047418f4029833a25543e6401b899e12a422787f9002a1b4400c8013104e0e840d083bb09ce20c43b78449100e00e41de8949103e09841e1881305ee04740b840158ff2004c41383a1048a00543f080490036201c1de8047103e013427b895d0f32008401484a9099e25241dd881310620e0c02788370e821dbc1bb803f00fa098417b831d05be09542c584a501c617aa014c7f9103e00543f08049009a25743cc80470026209c1d0849f12420c9c41a80290fd604cc03c857301d21f32014c013104e031c3e68029076d013600a87e10036201c0098827077a1fe40d187cd059a20b40d387eb0866058a023c013104e011c0cb87cc808f00543f080490026209c014807f103d00ae0cb807f00521f3200dc0c5002b004c413818b004e1f343fc8013104e0e8400a882d076a006c403898d12a220c200dc02b00361dba015c7f90026209c1d0803d0936011a00dc013104e1fe41d084491062126c0208104802b009c3e680290026209c1df87f9074200541f084cf099a127c203801d0e82006c403802b035a1fac1ff818f0ede1ecc06581ba8057004c41387f9132a24ec065881309621dba00dc7f90026209c1df83a1002a0f84267849f003a1d040e584cc802b004c209882680270fa400986d1003605043f0401380361f843fc80150fd6004c1398807004e1f341d9894c802700543f5801b0fc2004c01587cd076606bc07087db1061004e00d87e102361204228847d093e006c3f080150fd61fe44b481af0f320c9c41a802d00261d0200ac01b0fc200dc3fc80190d421a8c0c6802b0f9a013400a847d0902127c22884ab00c2207c08e812502461e643d980dd09ca0bbc40388350d0224741d4835104a6253c141833d05c212ea026c7f90032006c3f08273100e207c272845d009a1eca00ac01b0fc2063401b87f90032005424e84a50f92114c030805f103e047409180bd016e1ecc27288070d020bdc0534015802a201c06489670f65032600a880700361f843fc801908ba0136396876e802b00ac3e6801b0fc2063401b87f9003205343d9804d095a114c00a8061103e1e6408e802f01ba0bbc41a83a901f2253a05bc0c10edd013600d87e1031a12dc0e1814d0d022474026882d0a760384418404d86a21fe400c86a10d460e944ab825305aa0cf414182fe8057040c00dc7f9079e0fa40c081ab034a06a436887cd0fd6006400d8273100e207c272845d0f661dbc0918107089e24844b18296803702dc3cc87f907d206943e683ad03561b4400c81a90fd606040af804d100e00e400d87410056113c490819302ee20b440980c912b60a64418402b8ff2006427389c7005505de3fc83e9034a1f341d681ab0da20134403803900361d0400c81a90fd606040c9882d12b613b441884050edd01363fc83e903561b4400c81a90fd606943e68181009a113c490819312c620b40b1c163106901363fc83e903561b4400c818109ce013205bc7f907d206ac368801903521fac0d287cd030204940bb847708a2041c3b780b7002b09cc00a4177833207f2064c81301921b420b8c2f1106d058e21a8836828306c408dc0270f99) (q (ReplayFast.packedGroup 6 0x12611e834f08c9011e2c48027804e037201ec1bf1111009e043804900fe19e4043804900fe0324013804712f2141c026810f00f202ac05280df002201a401e821d01f9011e32f86490c16166c0238229133901fe1af8087004e01fc07c865d0c2e18e40d181d50be501fe03f834b004e021c08189790a0e013408780ab01be0044034803d043a06444cc823b02fa064a081c33b0cc21834482878680ff009c2ce850703b1009e013808700920d7c03f862701f21a640ed863880ff009c0438223092e1244024807900fe1a3207cc10d0375009e10382f7004d02ce1148190810f02cc07c80870c4a22dc348408781f2021c2b240f9810e02cc08580f908c2130c19b81030aa9042e0598087066e03e423084c30216092c0f586208217042c21440f9827a152444d8606818f08bc25a40b38b46164404381eb0a55021e04380c70c8618940ed8696810f031c4ba810d016601e42d9833b01ae034c151808706ca12cc0a140c7866e031c0ab80f9027a118424a84c3028a05ec19b813f029e132c1a48362827f25ec111813e829f088c31881d70c1503e607c89750b6903e6063817b098611842c881ad01f1031e063897500f2141c059810d066e05140fd81a1029e04f423084950986088c0cd8662829f18140a7865683f71a340d0c33702f6130c23088c101a5031e059810d018d051633786170ca205140d0867308c20a9c26d41d98b22168c0d6c1d70b2d031e0ec85a901ae034c151808706c2130c22a85af0b62031c2d240eb83f60884075417f88c2023c2ea414f835a023a086c14f021a141c059806f02fd06ee05981ba8333036c0a5848d0331060e0c1866e8427004c3d682fd0ff908460f68574840307ac2f041898312173c0ed85c282af0804328407182ae01c2102c3fb0ce5080631781e50cb5078e31384230c1907661a685b083971bd43854049862e0b5c024402d935a00b2078c0e5122900b601682f281bf03c406f41b980de2402076c67b0d3607b431440eb81da0dfc07541af8682089a024c04912ed068e037822f0079010616a8040818f0cf414182a5018d05de0bb826480bf087c02f419f8026243440e4197922a249443a4177887a03961e9805503a5018603085af00c2013c346833b1332130c23080e50ca905b60b6853682e3172c0f685be82ab07dc0f5862a827f18340eb8632824314f40f6856a80ff066c349406180c201fc08cc59103da16da03fc04f00fe0ce41a58363098611840d7407f8b6a189c03f808f08c2130c0dc408d884617b2030c08d0696168c33e80610c2d0236027867880f30d2c03f404f811a15f408c8079011a013c29481eb0b1d013e046807902320554090897b0676013c0f5861c809f1534027855c824314b42e288b70ba5046603c808d0a9e183c2cf88b70cd501e609f808d02ee02cc08c8197045a048424b849100f20cec19285ad0566169a03cc13f011a05dc0598119032e08b40908497092201e447f861b027e02cc08c808d03da01e63448171069a01e2090c46b024218220cbc59f0676065c0c7c4610986063c192419781ca1932090c121048505de046866f0b5e17540aac23d045a0cec0cb408d811a05542bb81770a4e22dc2b84177811a15fa090c1ed02e10236046815505910236046812102ed02360aa82c902aa0d7c04b819f0346023410241a3833e055404b835f09de16320cfc155033d06861a68672824325ec090415582420d6c0aa813e82ef05dc19282390345048609080b18af616140f68576815b02b40588010824306841a7833906c6130426184c908ce118421f818306ce04842c8822d0395060e0c185a28397023c4c285a283770b2c06b41a18bb2068415f851a8347130c23081a283730ce41b141af81ca023c30341ad8966066a0cec19d0392071c3ba41a79022071c3eb41a5935a034a0d1c59d011e18320d0c5c7011e16220cfc52b0e2e14f20cec871038a1e0a02fc23f00bd066e19c888483330084100414b8752117a077c23d0295007e00f80ee82e308e4333413f827e1a2c09f8171055a1a0a09fc13f02e1065e1a780fc832708ec31e4191867603f20c7c18f0cda0a9c338418f85660afc335418d811e15da0c5c34d0bad04861b48121130906260f285d8830b0ce42be4183811e185a0bec4c308c2060a0b8c17102fa18f40f2868e8307023c2ff417d82e2060c31f817d0afd060e0b881830af2165c17a862e83070ce41a68183047601e20c1c1e50b0905f611d8177845a26ba0b8c63901760d7c21d88330ce60fec33e416d9356076431c4169806a047c4b2401d878a0072051c0a30b7505961c583ea82c70f5c20d415f80aa097c10c41278372049c0da414d81821d82048c0911311037606e814c82230444414414d86be10ec1af82d10ab620520a0c1f703c607c42f4413583c61652088c271101103e633b8651027a168a06ec35f05a603e406e404982220d6c024893c824f0ecc1f1412583c6190207cc2b5058603e2091c123024a09c44754125900209fc36341238fda1fcc13c86c482370f141d6801c822f02140b7410b869a158a084c32b0651041e3868379134a2232082c39b0669040e125867281f30b0433f400f801e0b6c12340f383ee1762071c0e30d3103a611a812681c719e40fb856681bb10ec40a40c986760ce42d540c7849e0a52062c41d0669) (ReplayFast.packedGroup 6 0x233206ec193037622ea012c7f303760092069c8f711f604344894009801222f438981931141031e36987fb018b064c40440c38e4e234c0c988b081770e0405d40bf8e32229c09f88e88167064c46140a58f8a137401186f28013002444a81a10df500260dd8008814705ac34c409d83a219ca04dc0250d91025e46d88b9050e1ee2049c7fb102a063c404408d8ff620a40dc881480db20841ba81db102d0196032806d0fe6063c400406d8372066c3f640658ffa1fbc0c8880c80c30ecc3a34041914622fc0c98714804b203409f87ee80131c1c0c787128007000c04680a5063602f418c80e30012051c117817912fe03741e48214801300940fb8008804b196c0518041024a19d2004c1e7021618b402081408007000c0328025068a0c6418d8003026604b40ab80bd02b6242c0308113013601cc1b580070012034c19a841d042d00960598003814a01b40338133025a04bc05e831b0632038c06380c306e20ddc1b580ff000607743a1809308c6020c40489090669000e05e8191030e02fc001873d0f5e024c23182fd010603140094003817e060405e84bf0362000c04b872e8007063417e80130796000c3f487d1071a1f02001c0bf0f9e000c3cb838d0f21000e06d80bd000607f403d809d08de009420384b70e65061e0c881810eae1d543af8769097e06c43ae875b030e10240fe40ff80ce031c061836b06e202f418c80e3063601b409680fe83bb02fc3b840ff817a1d843d480bf0e6a024c2318083066a03fc20e89a8818704b406381df013602f418c80e300da019c0c08133025e245c049807b03ba063406187e70f2a1fbc06d8191000620340d887c48187030c0f0c18f0ec1077e3d680c30ead07763fe80c30ec5076607c8694818f055c09683190a8a051c10a8397018d05062d081e70b25019605e814100c9055e0ab80a482d7108c333415792ea25c40a3408d811a07c40fa81e90c29023604681ef03ee1772046c2010be1018605e80e30702004c03081f10119051e1c08157002504ae03783e881cb12f421e80d681bf20543fd81b9031e20a44d18808813f07641f4809f0266037c40b409f87d2027c09984bd0279027e099812b004e041c1f4813d009624ec270805504d20e1c04f8069019e03c422b89c902d6061204fc13307d204f402a804b09c2051c48589950ece039404f413d827a205a0edc7f10372202a04fc4570f7e027c29841858f7e0aa42ed413d8ffe06443f8410992e60cac084825f08b5041e1ab8107064203ca09ac32d0279037e09a81850b7901960ed80650a66037c29f406580ca079c2f241db8be201942b541d98256054e0a98026827f09fc09f41d5857a04fa0e8c2af027d072e152813e83830b1c09f41bb84fa04fa0dcc27b027d06b6128813e80af015c09f41a384f204fa0d0c277027d066e13a813e832709cc09f419184e204fa0c7c26f027d063612e813e83130a0409f413587be04fa079c31901e502ce05e80b281bf077c06f4079831201e42e440a3826a168204fc09f014616e204fc09f0142179a02cc059027d03e6158813e80cb07c40fa81df0c6d00460358065002102b605681d2817702ec07c806111e5062e4e0813e830b0f7409f407d845608b431685cd0c9e01f43264183858a035a0bfc9d5027d0326064813e82fb0aec09f417b83620fa2088c13f02221fea0b8c25b027d055e03081eb03c5016e02d813e82a31ddc09f4123824604fa07ec0fd027d053e4d3813e828b093c09fc13f0cd1050e2098828827f1a1c0f68618827b0cc41be40d382de0fc40e8408f81ae023a059c0d3016503960728268821f1044206880e821b0e2c4dc410b83ce07dc31a40f981f219f2083c32b065d03f607e810706f21bc2081c7b10d9e047c3cb40ff8606242207ec10701fa09f4137870281fb1bdc13b889081f3081431c40f38212112a030c0610cf103be1a2837a81db0ddc404408781de08b40434027804e03b2077c0270b0503ae013869a81bf07840ee855281bb049c1f4405f85ca06fc0e087448073009c076803901de24b432281e50d3100e601380ed01de25c402f838101d607b44b880dd12e200e418d891701bd03ae0778971070224b401c865b122e03aa077c0ef03da017a077c05f0bb2196c2db823d0452267434740eb8c9618bc05d86530cb2108c1fd88d481bf1a6434386670d2a108c0a840dd8d32199c34b80eb0b6d017e303802701da017c01c897101ba0c6c31385910c1a03ac31240dd922e188431383810c32078c0a8405f8b8e009c07680dd0636189c31583530452017c077860d01fe06e40f985e281bb189c31280410b21034e01385de8193072c06488d904fa2292064c281073902ce013861307aa1542047c2eb011d02ae079852e814b009c2f7408f804e15a2043c0270cf501fe1e7821880c3108c32e404f897a245c026c05101a5009e013804d0af6009c027804d00c208442c04061804e01fc026857d004e01840268787098611840c6407f809a15b40f6856e808f08f40234061830a013608e80608093045448040038042056400181fc808f090431c4027804e063c0c14027804e011c043860706760d3c1b184c308c20132023c027008e0ce42d7404780921662013c02700fe011c0c58363098605fc2e34087847a0d3c059407f86760ce42c34079831205c2026c08f0ca9)))) (q (q (ReplayFast.packedGroup 6 0x7400f80a705960072014c01f03661bf444b83af003e22c400f83b3107e0ebc00e801f0052060400b839908de101c25b80e1038610bc45940298352216c42f81a910b20ddc075840d07a2217200fc01d03520ebc00f8193005200dc432803907a2219a01cc40d01d60ddc43540378052007c0c9801d07a203b400f8037005200640c983b3075e06040758041089e11f407088cf007211dc2518035023a000c02e404181d600a400f801903260ecc1d783b10302127c490803911a2210c01a83ab02621e8a01cc393081a2112014c01f032606a40d983b3075e060404e886310820e4c237840701c20f44462401f836600a438081b3076600a436b8181075e1c141c984770946008c00f801d026200d41bb8708806b00741cf80388053007c00e81a903660ecc1d7839f030200d401486e50daa1b9c0988023072611dc2518039036606a400e83770dd900e619182df05a600e412b4035893a11bc00f801d03660ecc1d7839f0302025401a80230726095c38c82df026203da01ac1b30db61b6401a83d10db900d620680eb06ee1b82014c181076606cc021801f080e12dc18881c3085e1b74010c023003a06cc1d7839f030210bc38d872302620e4c23b84a3012a095c16f832306ee1caa00fc1a903660ecc1d783b1030200a4010801f02821c1c3758725073224cc2378407096e0c440e1842f0e5100a635b86b50d661aec0218023073211bc20384b70622070c21786bc803f00a4171801d03660ecc1d786d70e0a080c0df801f02cd00a61718021035206cc1d9839f0302025412b849d094a101c22383ab0daa010c25b8311038610bc36e401f80720b3a00ec1a9036600041d983af03021f14052801d00ae0e6423784070166060400081b303520ecc3e280b7008200741d88009014a0ebc02b839908de101c00f84770946064c3d080950295007e3798857111a038425b8147113d007605b8041076600043e281a903660ebc1d8839f03021394014889d0de6215c450879f0f6e06fc06d801d02d2047c00f88a300060b7c182831e805302dc12c8041076600043e283af07620e1c0c080bb006a239404b80290f4900d600081a9016e139405d803500820ecc0d980a50f8a0ec41cf8181073206fc23b84510946056402e811d012a095c16f831f060a056c171810a82b71e743c6801d0f4d00d601b80350f6905660018059016102ee05b8041076600040d987c5075e0ec438787130d7206fc10182e3012a059a05bc3b3000206cc05287c503520ebc1c581810e1602dc43688db073211bc20380e111ba11243bf803b098a081c1e2890f11c102de44c870b032622d2020c131016e0ecc00087c5030206cc05283af00ae0e642378407008202c202bc0bb113901060d481b3000206040598001036606a40c0805702b6038406e842f038605d40b983c5040e0564020415b90ae064c43041598716038448780dd81ba227a059c6f30dfe1b8c05984b7028f070c21740b78002051c1c48387016d051e09882ed06460dcc40a402985c6047c014414588ba06a41e881d28217047c3dd40b7934624544d98302812b06a401c8094816702cc37f86e308ea1c42059c19301ba038443040959222073c0b64039804e0ecc00080b70f8a025401c814503660ebc1d88249028e02ec004829307ea02cc30189530216080c0c986b8828f02dc0d98387028d02de0d980b708ba0e1c061c1a5122902de04a8039028a06a41d880b707ea009c1248611122207940e785fa816f06cc1d780c30595025601c81a9036600041d783b1070e06040138439012a02dc1bb8265013902de0d98197017502561c3838b084e0a4c1fa83f3012a02dc0208751135a09aa05bc3b1075e009c21c837712221034479409587620ebc01384390766103404a80b70f8a0ddc488884a816f0f140138387073e05644c7846f080e00ac05b841902b60ddc48888f082b71eec1368008812b0e1c13289110129030e04e8377018502ee45c81930e1d02ce35281930e99028e36481930ff902760598718812b1ba40c98866807300e404a86470c56075c33e409587a2085201cc09d01d602f40d681a9036600041d983af07b60e1c1c58181007202ec21680a3008220b4149891103a6025406683770ea502ee0758145076202ea01cc09d01d605140d98001076200e40b28041014602ee1248696807303ac0ad837701d60ec41198697049200e405d415b81d6034e1d783b10871025605180d3109a21e40e380948283211c0c986de813b03ac0a281b307660ec41c48387013a051c48f8265001609240b7814113621f1a0a3c92501ad05060df8622813b0ebc0758389070e065c48f8265001605bc4d8881880030ebc1c382a3013a1a3c0ea856b00020a2c0c781971005018603781248003050400081b3024900060a0800103560492000c09d0d1e07541d983af0282072c00083b3075e051c1478061037e187a0a3c83d0e9606f430f40018fea1f4c2b581b5019606043f687c30ec20f1c0e28459000202520a0c387013a1a3c0ea856b0546065a092c6c503421fb2089c7f5031e200a04ec17d0382158404e82a3075e0e1c488819703a2044c0f681e50bf1044e0e7821506261054089818f03421be2089c89303761c12086c06506ee04f2012c09b004a1b140dc86cc804b0624012410b8f42080c45e40ff8326) (q (ReplayFast.packedGroup 6 0x26b448b80fc809b036406b808101fa01440268043122d013618f804d00a20e6c181403181ca0192016c031005a260c49c8064806300b44c18031005a260c01a80a5097a268c04d40a5805a00d44c180a50096098c010809a814b272448a402d927210d405380a5006a02ec064825f005902ee05282ce814f0294167818a80db062c03680e4814b272449c80a504d202e2052c9391392053c49280c2810f1b2c40b813f014d00b601688e10862236203cc4b9030501b604f806d00f1006e00d82a90c3901260038104807307b42aa402f83a203e42b5402d91be23b40dc88a88017002c05d80490292245a005c0bb0016005648b89ad009d002e00a81630149001600580050091002e00980bb00a6015448a8237036e0e1c04f830902ba001c1cd806d0669001605d8013000a0e1c1ec81b7005e0572002c0bb122a02ec005800d000a00e413280fb010e0b5c01640bb8026053a031c7f10ffe063c40540138256004c031809f122e04f2018c9c9032d009e018802681730434013406d80da009a05bc135004d02ce0778026814f029c0134015802a009a057c195004d029612480268147151c013409f86ae009a04ec36d004d025e1b58026812b0c54013408f8636009a043c343004d01fe1ac802680fb0df4013407986f6009a038c375004d01a61b9802680bb0dc4013405786de009a026c345004d004e009806f07d204f2009c4df004e01a40378063002601b41bd401386ba0344495805504d203c44e4801308ae0612024c139026e01bc04f404790461cf414987f2806b002401a403d87a600ee48a80398096013200ec01d105d00ce1e68196800300e408a8319006600ec0af8001027900ce18c8033022a012409b83e9007a05240238915084a067a023c319029d00f6019824880030fa41178001007900e6165803905b2009a01cc03900870c64013404187ce0f9403f403d806e01fc1f14039822a00e4187803d006e054201ec43b022a041a01cc1150072057c01dc22f013d00e608a803901e603241e6803a8073109448a8039007724940474039822a24fc0a48136806f0fa40008912806710dc0198026806b15ac0e8856280670d144b9403186320422015c29f0fee064441240199156006438e4023915e03fc390402180460fa200fc01f00420f24011c00107c500861f4801f9256005e3fa88230322200a009c269070e083a004c1c103b10006009800107660ebc1d880170f8a00840d580550012015c00f81ff07a200c4011402981461fba011c0dd0e2100861d98001002e1f1400983af07620e1c0c0802111122274472886f0046258c2378407005209a44928781122200aa014c0130002005c1d7802111120ec447283b30f8a060444e802312c611bc203886f1172010c25b8311005100ae27487111116082c47383ed11b900861d98001002e1f1400983af07620e1c1cf81b504d200ac05e89110042070c0ce80b902ae01c2010c181037e008423784070066214425b8880806706040df802108de101c01a84b7117a00cc45d403590e621c4019c1ff0063103432d402b83020e7c1d883af0002004c00b83b30f8a06fc0108473091211bc2038387036a09a448881a703f2103445d84b710e1008601081610ab221ea014c1c3085e238a010c023131e00f44b181bf11c9007e43d888103261bba00ec40d1065005e1678017003a034403780cf03560ecc1d7802706ee134c05882a90c3a16440e683d100f2011c3b387df025206bc2fb4017803a01bc0678017070e09a40d580130766034c043887f110e215441d838d0ef9005e1d783b3002600740d5838704d2009c00b816d019e034403784d3003e02c403e8284803f214c441887d10721dec02f89b6803b0b2c00f8377003a015405780c50da5007e00e80550d9602bc0c987fe803b004c1c381268033064c464401787a2073a009c017075e004c0d487dc802f0ec41d78013105600a40c0839f07620ebc1d981b3003e004c4b380950042005c00c801d04ae127420384c5078a00c200ec3af003e00a40098967070e245416f82e3003a1ef4019878e803b00a417182df03020e7c1d883af076606cc00f801312ce02541c38915002e00ac00e88490f3600ce09880f4805711bc203802b006320b41f68818803b00641cf82b8802f1b6c35f87250e32008c1f6882d005611f424f89210572095a009c0210052007c0d481b30766060401880170d821b0c1c984090025005e018801d0766005c4c187ce802f008406080330052006401881810726005c2378477023a101c25180210052007c00e81a90302004c3f183770069004e1c3838b098a00ec1e2820708f2004a018c021003e06a41d98389006203043e387d9037e10ac49b881a806306cc3654021803e11743b3801f0072008401b845d03520ecc3ad875d037e10ac018403988ba0ebc3b54031803e259c010802908ba0ecc1f68145085e1dcc3ac8789037e046a010c029003e11740d481b307660ebc1d8838703021ab435586af0d620e4c2378477080e128c48a80950062052c18886a7028a008201bc01f08ba06cc35480290032007400f845d03660ecc1d781810eb61dac4e28393000611dc251803506ee1dc2014c01f08ba00a40a68029003e06a41d983af07121fd43e187d3037e10ac49b87f6802f005c2388398805306cc362401f8052) (ReplayFast.packedGroup 5 0x4cc097811d002e0ec43c9880503321f9200bc13300de04b41f383e500820f3c3308017041a08244344017868e213a006c043001a00540c7828b1005003601680430002003407281b9031e2332006c02d031e010c00080791011002e0dd86c6800f02740284005800a00040364005800200cc0314001800a0f4400089c900420012000c0071306000440c840d1035001e00e8000800b002c00680050002001c412840d1045002e09e800d000a00044c180170032002c38f88ad0326232a00cc983001a00040a1801e801b00140168828800b00140008019005a27244a8800d081e008a00cc0190056007c05f8983000e0202015c413000100660008413000200644c1840a8033103c47c4017803223d2002c005002e20a4000840f122200141c3800d004722cc0c888d68033104c20688f6802f0e1c010400592220e1c0008983005a00842054001800a0f44002801700021a3c00c8983000e008a00cc00500320f4409e4019800e001200bc00513921362003c001007900160038005001a00644c18110801b000401d40078d1e00041c7800d00ba025c4c18053002e01540278301001e001c19a80ad022e0cfc31d87fa802f2724002868f0002011c05e8123002e033c02f819100561d8439a87f7039200fc05483c080bf1cdc14987ec80570644015876080a700040068095009e260c4e480050d1e008e023880903221fea006c00d00aa0066002813c801b003400c80cf098d00660028022801b001400680cf004500360e98646800b00844e483cf000200140678019002602c40e9817b130e131c006401980420f3c00280cf03a627240008987130605ec1f4806f01620cfc006c6370bfa08b402f4007812e017400382468003000404b80d1013e00344d18057003100360008057012e0032011c6cb102e04fc3f840018002017403880d100460064022c3cd0041008e02e8071001b034438e88ef027e22aa000c00107f20e3c00689830042034441480a50da500361fc838f01a20034010814e801b02dc1fc838f07120344041839b04ca014c1998913010d000600080d1000b00841e6817f1306031a000c045066a03440668001016200144c1812304ce0c0c02a8265122e250c0bb8391001a115c16e82e90206050c323400b8826008a002c0d1010e01f2000c33501a2028c0a78055000208dc4b7821b00150006068814f0612000409d80050461028e0688983014e0e440518080814f010c047898301a20b74006891701032024040819103461bf2022c93913920344022826502450116016807d01a2011409140a5827e1fea040c721032622ba028c0af01bd0136026809501b2))) (q (q (ReplayFast.packedGroup 4 0x2c00b8013036201ac01089c9079e0ee40c08001017a006c00c801d01960264014807b08b1006600c8017004227241e783d10026060400080bd0362007400f81a710221ff43e284b7021e06fc23d401f882a072c3474019802e00844e480010226203a00ac08301a9004e1f48005002600ac0348019000e02e4025830100920092009c0150009001e0028013013e001c00f402b80560004022808c8057000404940298eca07843b14027800602c200cc0030031009603a807300270014001c003001a0b3c001800a801b00040054003825a004c0a9800d0086023c4c1809d00d212f403283e90042019c1c88003123202d44d040038026010c25e800d130601941f481ab006e0f440e9804301c6084c22b80030a71004e009806f07d2010c000800d01ca02e2006c025001a0b3a012c027001a038c01a84bd00ca00dc109400d8026003400088148017002c022802480470004167401f863e0012005c00b0051006618f8019011e007c047801900ee1b141f486cd0372026c4c186d2803f02c402d80590a6900763e987d7031e1f5200cc001012a03941f4801780020192005c125031e002a003c001000d00360008043002e01e4006806107d1005e021800100610056000804c801b010c00a81b9031e2004006818f00860054005812d0f56) (ReplayFast.packedGroup 3 0x260008090800f002400340118382001a007c059000d000e00180b2801b0004071400b8112001a002c08b000d000e001800500fe1762001c001000a01fc297807f000a000c2eb4005800200342b586950cfa16dc11e84690d1d000e15b80050006002c002800310410036000800d0aaa07bc30b400d800207dc01c853c8017015c4054005800a02c41168005016208ac328400580020014058809f01c6001c0aa8673014201640804007800204842aa4005800201fc05585d080030034015800500d2004c0058007000203941808335001e00440428014801f0004002802b0016065c1c780e500d2001c007400b8002)) (q (ReplayFast.packedGroup 2 0x440078007023a0024009800500161872003c0150da5000633e8001045a196c34b80e901cd000608e800f0d1e008c0028007012a000434a4007800e1d3c004870a800300340b88001002e12f43fe40178002003c36440158d92260c3654013800e1d0c39c80b1001e260c39d86cb135a0a72000c001005d) (ReplayFast.packedGroup 0 0x230006009c0028001023100162d180018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13731 : (runProg 6 (evenMask 217) (s13731,get4 s13731 0) p13731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h60 h63 h64 h80 h88 h94 h98 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13731 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7455 u16 16) u80 80),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1323,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z5435 u86 86) u90 90) u103 103)⟩,⟨⟨(R u65 Z221 65),Z7697,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1837,Z3505,(R (R (R Z5757 u100 100) u102 102) u120 120)⟩,⟨Z519,Z2217,(R Z4378 u96 96),(R Z6849 u44 44)⟩,⟨Z989,(R Z2487 u80 80),(R Z5043 u120 120),Z7147⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u60 Z1417 60),(R (R Z2996 u90 90) u124 124),(R (R (R (R Z5487 u63 63) u86 86) u103 103) u127 127)⟩,⟨⟨Z309,(R Z7745 u98 98),Z309,Z309⟩,Z2001,Z3637,(R (R Z6341 u16 16) u80 80)⟩,⟨Z568,(R (R Z2293 u100 100) u124 124),(R (R Z4692 u63 63) u127 127),(R Z6873 u64 64)⟩,⟨(R u24 Z1008 24),(R u49 Z2525 49),(R (R (R Z5144 u78 78) u96 96) u120 120),Z7257⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7532 u44 44),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u29 Z1567 29),Z3319,(R Z5568 u120 120)⟩,⟨⟨(R u24 Z359 24),(R Z7776 u44 44),(R u24 Z359 24),(R u24 Z359 24)⟩,Z2045,Z3758,(R (R Z6779 u16 16) u80 80)⟩,⟨(R (R Z694 u16 16) u30 30),(R u45 Z2338 45),(R Z4816 u100 100),(R (R Z6944 u16 16) u80 80)⟩,⟨(R u24 Z1111 24),(R u49 Z2587 49),(R (R Z5209 u86 86) u90 90),(R (R Z7400 u16 16) u80 80)⟩⟩,⟨⟨⟨Z165,Z7597,Z165,Z165⟩,Z1789,Z3452,(R (R (R Z5679 u63 63) u102 102) u127 127)⟩,⟨⟨Z459,(R Z7801 u44 44),Z459,Z459⟩,Z2144,Z3861,(R Z6805 u64 64)⟩,⟨Z905,(R (R Z2456 u44 44) u64 64),(R (R (R Z4875 u63 63) u102 102) u127 127),(R (R (R Z7072 u16 16) u80 80) u98 98)⟩,⟨(R u24 Z1208 24),Z2651,(R (R Z5323 u86 86) u120 120),(R (R Z7421 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1368,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z5445 u86 86) u102 102)⟩,⟨⟨Z261,Z7707,Z261,Z261⟩,Z1931,Z3547,(R (R (R Z5792 u102 102) u103 103) u120 120)⟩,⟨Z531,Z2230,(R (R (R Z4468 u63 63) u90 90) u127 127),(R Z6855 u64 64)⟩,⟨(R u24 Z995 24),(R u113 Z2507 113),(R (R (R Z5072 u63 63) u78 78) u127 127),Z7168⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u60 Z1426 60),(R (R Z3047 u124 124) u127 127),(R (R (R Z5502 u63 63) u86 86) u127 127)⟩,⟨⟨Z323,(R (R Z7751 u44 44) u98 98),Z323,Z323⟩,Z2033,Z3644,(R (R Z6733 u16 16) u80 80)⟩,⟨Z593,(R u109 Z2313 109),(R (R Z4759 u78 78) u102 102),Z6878⟩,⟨Z1024,(R u49 Z2530 49),(R (R Z5158 u78 78) u102 102),(R (R (R Z7297 u16 16) u80 80) u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7547 u44 44),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u113 (R u65 Z1701 65) 113),Z3335,(R Z5592 u90 90)⟩,⟨⟨(R u24 Z372 24),(R (R Z7781 u44 44) u64 64),(R u24 Z372 24),(R u24 Z372 24)⟩,Z2050,Z3764,(R (R Z6785 u16 16) u80 80)⟩,⟨(R Z746 u16 16),Z2382,(R (R (R Z4837 u63 63) u90 90) u127 127),Z6987⟩,⟨(R u24 Z1158 24),(R u113 Z2602 113),(R Z5224 u96 96),(R (R Z7405 u16 16) u80 80)⟩⟩,⟨⟨⟨Z178,Z7603,Z178,Z178⟩,(R (R Z1814 u100 100) u103 103),Z3462,(R (R (R (R Z5716 u63 63) u96 96) u100 100) u127 127)⟩,⟨⟨Z475,(R Z7818 u44 44),Z475,Z475⟩,Z2166,Z3881,Z6814⟩,⟨(R (R Z930 u86 86) u90 90),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z4897 u63 63) u127 127),(R (R Z7076 u16 16) u80 80)⟩,⟨(R u24 Z1213 24),(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z5336 u120 120),(R (R Z7439 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7464 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1377,(R u24 Z2850 24),(R (R Z5457 u86 86) u96 96)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z7735 u98 98),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1942,Z3613,(R (R (R Z5822 u63 63) u103 103) u127 127)⟩,⟨Z545,Z2240,(R (R (R Z4552 u63 63) u96 96) u127 127),Z6859⟩,⟨Z999,(R u113 Z2512 113),(R (R (R (R Z5101 u63 63) u78 78) u86 86) u127 127),(R (R Z7189 u16 16) u80 80)⟩⟩,⟨⟨⟨Z88,(R (R Z7484 u16 16) u80 80),Z88,Z88⟩,(R (R (R Z1461 u90 90) u96 96) u124 124),(R u60 Z3054 60),Z5526⟩,⟨⟨Z332,(R (R Z7762 u64 64) u98 98),Z332,Z332⟩,Z2037,Z3675,Z6745⟩,⟨Z607,(R u109 Z2319 109),Z4785,(R (R Z6932 u16 16) u80 80)⟩,⟨Z1031,(R u113 Z2550 113),(R (R (R (R Z5171 u63 63) u78 78) u103 103) u127 127),(R (R Z7302 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7580,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1725,Z3357,(R (R (R (R Z5607 u63 63) u90 90) u96 96) u127 127)⟩,⟨⟨Z392,Z7788,Z392,Z392⟩,(R (R (R Z2080 u102 102) u103 103) u120 120),Z3799,(R (R Z6791 u16 16) u80 80)⟩,⟨(R (R Z772 u77 77) u80 80),(R u45 Z2393 45),(R Z4854 u96 96),Z7014⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R u113 Z2612 113),(R (R (R Z5267 u63 63) u96 96) u127 127),(R (R Z7412 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z7608,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1821,Z3489,(R (R (R Z5728 u96 96) u103 103) u120 120)⟩,⟨⟨Z489,(R Z7827 u44 44),Z489,Z489⟩,(R Z2183 u98 98),(R (R (R Z4188 u63 63) u78 78) u127 127),(R Z6839 u98 98)⟩,⟨Z936,Z2472,(R (R (R Z4920 u63 63) u78 78) u127 127),(R (R (R Z7081 u16 16) u64 64) u80 80)⟩,⟨(R u24 Z1218 24),(R u113 Z2719 113),(R (R Z5369 u96 96) u120 120),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1410 u89 89),(R u49 Z2895 49),(R (R (R (R Z5472 u63 63) u86 86) u100 100) u127 127)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z7741 u44 44) u98 98),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,Z1983,Z3619,(R (R (R Z5859 u63 63) u120 120) u127 127)⟩,⟨Z557,Z2275,(R Z4628 u103 103),(R Z6864 u44 44)⟩,⟨Z1003,(R u113 Z2516 113),(R (R (R (R Z5126 u63 63) u78 78) u90 90) u127 127),(R (R Z7200 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7517,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u29 Z1554 29),(R u126 (R Z3205 u125 125) 126),(R (R (R Z5541 u63 63) u96 96) u127 127)⟩,⟨⟨(R Z350 u103 103),Z7771,(R Z350 u103 103),(R Z350 u103 103)⟩,Z2041,Z3735,Z6756⟩,⟨(R Z614 u80 80),(R u45 Z2331 45),(R (R Z4802 u86 86) u96 96),(R (R Z6938 u16 16) u80 80)⟩,⟨(R Z1040 u88 88),Z2575,Z5194,Z7372⟩⟩,⟨⟨⟨Z159,(R (R Z7590 u44 44) u98 98),Z159,Z159⟩,Z1765,Z3385,(R (R (R (R Z5631 u63 63) u90 90) u103 103) u127 127)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z7797 u44 44),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u109 Z2116 109),Z3823,(R Z6799 u44 44)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2412 109),(R (R Z4864 u100 100) u120 120),Z7064⟩,⟨(R u24 Z1204 24),(R u113 Z2617 113),(R (R (R Z5309 u63 63) u120 120) u127 127),(R (R (R Z7416 u16 16) u44 44) u80 80)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z7632 u64 64),(R Z193 u100 100),(R Z193 u100 100)⟩,Z1828,Z3496,(R (R (R Z5742 u63 63) u96 96) u127 127)⟩,⟨⟨(R Z509 u90 90),(R Z7845 u64 64),(R Z509 u90 90),(R Z509 u90 90)⟩,Z2204,(R Z4314 u86 86),(R Z6843 u98 98)⟩,⟨Z967,Z2482,(R (R Z4978 u63 63) u127 127),(R Z7106 u64 64)⟩,⟨(R u24 Z1224 24),(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R Z5423 u86 86) u103 103),(R (R (R Z7451 u16 16) u80 80) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7456 u16 16) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1327,(R (R Z2835 u120 120) u127 127),(R (R Z5436 u86 86) u90 90)⟩,⟨⟨(R u65 Z227 65),Z7700,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u45 Z1873 45),Z3506,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127)⟩,⟨Z522,Z2220,(R Z4406 u120 120),Z6850⟩,⟨(R u24 Z990 24),(R u49 Z2497 49),(R (R Z5050 u63 63) u127 127),Z7148⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7474 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u60 Z1420 60),(R u60 Z3009 60),(R (R Z5490 u86 86) u120 120)⟩,⟨⟨Z310,(R Z7746 u98 98),Z310,Z310⟩,Z2030,Z3639,(R (R Z6343 u16 16) u80 80)⟩,⟨Z573,(R (R Z2294 u100 100) u124 124),(R (R Z4708 u63 63) u127 127),Z6874⟩,⟨Z1018,(R u49 Z2526 49),(R (R (R (R Z5147 u63 63) u78 78) u96 96) u127 127),Z7260⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7534,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z3320,(R (R Z5571 u63 63) u127 127)⟩,⟨⟨(R u24 Z363 24),(R Z7777 u44 44),(R u24 Z363 24),(R u24 Z363 24)⟩,Z2047,Z3759,(R (R Z6780 u16 16) u80 80)⟩,⟨(R (R Z695 u16 16) u30 30),(R u109 Z2356 109),(R Z4817 u102 102),(R (R (R Z6945 u16 16) u64 64) u80 80)⟩,⟨Z1148,(R u49 Z2588 49),(R (R Z5211 u86 86) u96 96),(R (R (R Z7401 u16 16) u80 80) u98 98)⟩⟩,⟨⟨⟨Z172,(R Z7598 u44 44),Z172,Z172⟩,Z1811,Z3454,(R Z5681 u103 103)⟩,⟨⟨Z465,Z7808,Z465,Z465⟩,Z2156,Z3866,Z6810⟩,⟨Z906,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z4882 u63 63) u103 103) u127 127),(R (R Z7073 u16 16) u80 80)⟩,⟨(R u24 Z1209 24),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z5326 u63 63) u86 86) u127 127),(R (R (R Z7422 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1369,Z2841,(R Z5448 u86 86)⟩,⟨⟨Z262,Z7708,Z262,Z262⟩,Z1936,Z3566,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127)⟩,⟨Z539,Z2237,(R (R Z4512 u63 63) u127 127),(R Z6856 u44 44)⟩,⟨(R u24 Z996 24),(R u113 Z2508 113),(R (R Z5078 u78 78) u100 100),(R Z7169 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7480 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u60 Z1429 60),(R (R Z3048 u124 124) u127 127),(R (R (R (R Z5505 u63 63) u86 86) u120 120) u127 127)⟩,⟨⟨Z328,(R (R (R Z7753 u44 44) u64 64) u98 98),Z328,Z328⟩,Z2034,Z3649,Z6734⟩,⟨Z599,(R u109 Z2314 109),(R (R (R Z4767 u63 63) u78 78) u127 127),(R Z6880 u64 64)⟩,⟨Z1025,(R u49 Z2531 49),(R (R Z5159 u78 78) u102 102),(R (R Z7298 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7548 u44 44),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u113 (R u65 Z1704 65) 113),Z3339,(R (R (R Z5597 u63 63) u90 90) u127 127)⟩,⟨⟨Z380,Z7782,Z380,Z380⟩,(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),Z3765,(R (R (R Z6786 u16 16) u44 44) u80 80)⟩,⟨(R Z747 u16 16),(R u45 Z2383 45),(R Z4839 u100 100),(R Z6996 u98 98)⟩,⟨Z1193,(R u113 Z2603 113),(R Z5231 u120 120),(R (R Z7406 u16 16) u80 80)⟩⟩,⟨⟨⟨Z179,(R Z7604 u64 64),Z179,Z179⟩,(R Z1815 u100 100),Z3463,(R (R (R Z5717 u96 96) u102 102) u103 103)⟩,⟨⟨Z476,(R Z7819 u44 44),Z476,Z476⟩,Z2174,(R (R Z4048 u63 63) u127 127),Z6815⟩,⟨(R Z932 u86 86),Z2466,(R (R (R Z4900 u63 63) u120 120) u127 127),(R (R Z7077 u16 16) u80 80)⟩,⟨(R u24 Z1215 24),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z5342 u90 90) u100 100),(R (R Z7442 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7466 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1380,(R u24 Z2853 24),(R (R Z5459 u86 86) u96 96)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z7736 u98 98),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,Z1943,Z3614,(R (R (R Z5827 u63 63) u103 103) u127 127)⟩,⟨Z546,Z2241,(R (R Z4560 u100 100) u103 103),Z6860⟩,⟨(R u24 Z1000 24),(R u113 Z2513 113),(R (R Z5104 u78 78) u96 96),(R (R Z7193 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1462 u90 90) u96 96) u124 124),(R u60 Z3067 60),(R (R Z5531 u63 63) u127 127)⟩,⟨⟨Z334,(R (R Z7765 u64 64) u98 98),Z334,Z334⟩,Z2038,Z3684,Z6750⟩,⟨Z611,(R u109 Z2322 109),(R Z4788 u96 96),(R (R Z6933 u16 16) u80 80)⟩,⟨Z1035,(R u113 Z2552 113),(R (R (R Z5177 u63 63) u78 78) u127 127),(R (R Z7305 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z7583,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1735,Z3359,(R (R (R (R Z5616 u63 63) u90 90) u100 100) u127 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z7790 u64 64),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R (R (R Z2081 u100 100) u103 103) u120 120),Z3800,(R (R (R Z6792 u16 16) u64 64) u80 80)⟩,⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R u45 Z2395 45),(R (R Z4855 u96 96) u120 120),(R Z7020 u44 44)⟩,⟨(R (R Z1199 u88 88) u95 95),(R u113 Z2613 113),(R (R Z5277 u102 102) u103 103),(R (R (R Z7413 u16 16) u80 80) u98 98)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z7609,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1822,Z3491,(R (R (R (R Z5731 u63 63) u96 96) u103 103) u127 127)⟩,⟨⟨Z500,(R Z7828 u44 44),Z500,Z500⟩,(R Z2184 u98 98),(R Z4224 u103 103),(R Z6840 u98 98)⟩,⟨Z957,Z2473,(R Z4942 u100 100),Z7091⟩,⟨(R u24 Z1219 24),Z2737,(R (R (R Z5372 u63 63) u96 96) u127 127),(R (R (R Z7447 u16 16) u80 80) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1412 u89 89) u95 95),(R u113 Z2921 113),(R (R (R Z5473 u86 86) u102 102) u103 103)⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z7742 u98 98),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,Z1984,Z3620,(R (R (R Z5865 u63 63) u120 120) u127 127)⟩,⟨Z562,Z2281,(R (R Z4636 u103 103) u120 120),(R Z6865 u44 44)⟩,⟨Z1004,(R u113 Z2517 113),(R Z5132 u78 78),Z7210⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7521 u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u29 Z1555 29),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z5547 u100 100) u120 120)⟩,⟨⟨(R Z351 u103 103),Z7772,(R Z351 u103 103),(R Z351 u103 103)⟩,Z2042,Z3737,Z6759⟩,⟨(R Z616 u80 80),(R u45 Z2333 45),(R (R Z4809 u86 86) u120 120),(R (R (R Z6939 u16 16) u44 44) u80 80)⟩,⟨(R u24 Z1096 24),(R u49 Z2576 49),(R Z5200 u103 103),Z7374⟩⟩,⟨⟨⟨Z161,(R Z7592 u98 98),Z161,Z161⟩,Z1770,Z3390,(R (R (R (R Z5649 u63 63) u90 90) u120 120) u127 127)⟩,⟨⟨(R u1 Z408 1),(R Z7798 u44 44),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u109 Z2122 109),Z3825,Z6801⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2421 109),(R (R (R Z4867 u63 63) u100 100) u127 127),(R (R Z7068 u16 16) u80 80)⟩,⟨(R u24 Z1205 24),Z2628,(R Z5313 u86 86),(R (R Z7417 u16 16) u80 80)⟩⟩,⟨⟨⟨Z194,(R Z7689 u98 98),Z194,Z194⟩,Z1830,Z3498,(R (R (R Z5746 u63 63) u96 96) u127 127)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z7851 u64 64),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,Z2207,(R (R Z4326 u86 86) u96 96),(R Z6845 u98 98)⟩,⟨Z979,(R Z2483 u80 80),(R (R (R Z5011 u63 63) u96 96) u127 127),Z7123⟩,⟨(R u29 Z1255 29),Z2797,(R Z5424 u86 86),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7458 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1330 u30 30),(R (R Z2836 u103 103) u120 120),(R (R Z5437 u86 86) u90 90)⟩,⟨⟨(R u65 Z233 65),Z7703,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u45 Z1886 45),Z3545,(R (R (R Z5764 u100 100) u103 103) u120 120)⟩,⟨Z524,Z2223,(R (R Z4420 u63 63) u127 127),Z6851⟩,⟨Z992,(R u49 Z2505 49),(R (R (R Z5053 u63 63) u120 120) u127 127),(R Z7152 u44 44)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7475 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u60 Z1423 60),Z3045,(R (R (R Z5493 u63 63) u86 86) u127 127)⟩,⟨⟨Z320,(R (R Z7748 u44 44) u98 98),Z320,Z320⟩,Z2031,Z3641,Z6723⟩,⟨Z579,(R u45 Z2297 45),(R (R (R Z4719 u63 63) u120 120) u127 127),Z6875⟩,⟨Z1019,(R u49 Z2528 49),(R (R (R (R Z5156 u63 63) u78 78) u100 100) u127 127),Z7267⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7535,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u49 (R u1 Z1669 1) 49),Z3327,(R (R Z5576 u63 63) u127 127)⟩,⟨⟨(R u24 Z365 24),(R Z7778 u44 44),(R u24 Z365 24),(R u24 Z365 24)⟩,Z2048,Z3762,(R (R (R Z6783 u16 16) u80 80) u98 98)⟩,⟨(R Z696 u30 30),(R u126 (R u109 Z2358 109) 126),(R Z4818 u103 103),Z6948⟩,⟨(R u24 Z1154 24),(R u49 Z2590 49),(R (R Z5213 u86 86) u102 102),(R (R Z7403 u16 16) u80 80)⟩⟩,⟨⟨⟨Z173,Z7600,Z173,Z173⟩,(R (R Z1812 u100 100) u103 103),Z3458,(R (R Z5697 u63 63) u127 127)⟩,⟨⟨Z471,Z7809,Z471,Z471⟩,(R Z2159 u44 44),Z3868,(R Z6811 u44 44)⟩,⟨Z907,(R (R Z2459 u16 16) u64 64),(R (R Z4888 u63 63) u127 127),(R (R Z7074 u16 16) u80 80)⟩,⟨(R u24 Z1210 24),(R (R Z2676 u120 120) u124 124),(R Z5329 u96 96),(R (R Z7435 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7462 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1370,(R u24 Z2844 24),(R (R (R Z5453 u63 63) u86 86) u127 127)⟩,⟨⟨Z263,(R Z7733 u98 98),Z263,Z263⟩,Z1937,Z3570,(R (R (R Z5806 u63 63) u102 102) u127 127)⟩,⟨Z543,Z2238,(R (R Z4538 u96 96) u120 120),Z6857⟩,⟨Z997,(R u113 Z2509 113),(R (R (R Z5091 u78 78) u86 86) u96 96),Z7180⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7481 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u60 Z1432 60),(R Z3049 u124 124),(R (R Z5510 u90 90) u96 96)⟩,⟨⟨Z329,(R Z7754 u98 98),Z329,Z329⟩,Z2035,Z3651,Z6735⟩,⟨Z600,(R u109 Z2315 109),(R Z4775 u102 102),(R (R Z6886 u16 16) u80 80)⟩,⟨Z1029,(R u49 Z2532 49),(R (R (R Z5161 u78 78) u102 102) u120 120),(R (R Z7299 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7566 u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3351,(R (R (R Z5599 u90 90) u96 96) u102 102)⟩,⟨⟨Z383,(R Z7786 u64 64),Z383,Z383⟩,(R (R (R Z2078 u100 100) u102 102) u103 103),Z3793,(R (R Z6787 u16 16) u80 80)⟩,⟨(R Z748 u16 16),(R u45 Z2384 45),(R Z4840 u102 102),Z7001⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),(R u113 Z2604 113),(R (R Z5236 u90 90) u96 96),(R (R Z7409 u16 16) u80 80)⟩⟩,⟨⟨⟨Z181,(R Z7605 u44 44),Z181,Z181⟩,(R Z1817 u103 103),Z3464,(R (R (R Z5721 u96 96) u102 102) u120 120)⟩,⟨⟨Z478,(R Z7820 u44 44),Z478,Z478⟩,Z2175,(R Z4084 u100 100),(R Z6817 u64 64)⟩,⟨(R Z933 u90 90),Z2467,(R (R Z4906 u78 78) u86 86),(R (R Z7078 u16 16) u80 80)⟩,⟨(R u24 Z1216 24),(R u49 Z2682 49),(R (R Z5362 u63 63) u127 127),(R (R (R Z7444 u16 16) u80 80) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1407 u89 89) u95 95),(R u24 Z2856 24),(R (R (R Z5460 u86 86) u96 96) u120 120)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z7738 u98 98),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1946,Z3615,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127)⟩,⟨Z548,Z2269,(R (R (R Z4588 u63 63) u100 100) u127 127),Z6861⟩,⟨(R u24 Z1001 24),(R u113 Z2514 113),(R (R Z5111 u78 78) u120 120),(R (R Z7194 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7486 u16 16) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u29 Z1473 29),(R u126 Z3195 126),(R Z5535 u96 96)⟩,⟨⟨(R Z348 u103 103),(R Z7769 u44 44),(R Z348 u103 103),(R Z348 u103 103)⟩,Z2039,Z3715,Z6751⟩,⟨(R Z612 u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z4798 u63 63) u127 127),(R (R (R Z6936 u16 16) u80 80) u98 98)⟩,⟨(R Z1036 u88 88),(R u113 Z2555 113),(R (R (R Z5182 u63 63) u78 78) u127 127),Z7324⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7587 u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1736,Z3366,(R (R (R (R Z5624 u63 63) u90 90) u102 102) u127 127)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z7792,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R u45 Z2084 45),Z3811,Z6793⟩,⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R u45 Z2397 45),(R (R (R Z4858 u63 63) u96 96) u127 127),(R (R Z7038 u16 16) u80 80)⟩,⟨(R u24 Z1202 24),(R u113 Z2614 113),(R (R (R Z5284 u63 63) u102 102) u127 127),(R (R Z7414 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z7614 u44 44),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1824,Z3493,(R (R Z5734 u96 96) u120 120)⟩,⟨⟨(R Z507 u78 78),(R Z7836 u64 64),(R Z507 u78 78),(R Z507 u78 78)⟩,(R Z2187 u98 98),(R (R Z4252 u63 63) u127 127),(R (R Z6841 u44 44) u98 98)⟩,⟨Z959,Z2475,(R Z4960 u86 86),Z7099⟩,⟨(R u24 Z1220 24),Z2750,(R (R Z5418 u86 86) u90 90),(R (R (R Z7448 u16 16) u80 80) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z7471 u16 16) u44 44) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1413,(R u113 Z2933 113),(R (R (R (R Z5480 u63 63) u86 86) u102 102) u127 127)⟩,⟨⟨Z303,(R Z7743 u98 98),Z303,Z303⟩,Z1989,Z3632,(R (R (R Z6321 u16 16) u44 44) u80 80)⟩,⟨Z565,(R (R Z2289 u100 100) u124 124),(R (R (R Z4648 u63 63) u103 103) u127 127),(R (R Z6868 u44 44) u64 64)⟩,⟨Z1005,(R u113 Z2518 113),(R (R (R Z5137 u63 63) u78 78) u127 127),Z7219⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7526 u98 98),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u29 Z1556 29),Z3317,(R (R (R Z5558 u63 63) u102 102) u127 127)⟩,⟨⟨Z353,Z7773,Z353,Z353⟩,Z2043,Z3738,Z6760⟩,⟨(R u45 (R u29 Z628 29) 45),(R u45 Z2334 45),(R (R (R Z4812 u63 63) u86 86) u127 127),(R (R Z6940 u16 16) u80 80)⟩,⟨(R u24 Z1107 24),(R u49 Z2578 49),(R Z5204 u120 120),(R Z7378 u44 44)⟩⟩,⟨⟨⟨Z162,(R Z7593 u98 98),Z162,Z162⟩,Z1774,Z3417,(R (R (R Z5662 u63 63) u96 96) u127 127)⟩,⟨⟨(R u65 Z434 65),(R Z7799 u44 44),(R u65 Z434 65),(R u65 Z434 65)⟩,Z2133,Z3830,Z6802⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2433 u103 103) u127 127),(R (R Z4868 u102 102) u103 103),(R (R Z7069 u16 16) u80 80)⟩,⟨(R u24 Z1206 24),(R u60 Z2645 60),(R (R Z5316 u86 86) u96 96),(R (R Z7418 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7692 u98 98),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1831,Z3500,(R (R (R (R Z5749 u63 63) u96 96) u120 120) u127 127)⟩,⟨(R (R Z511 u78 78) u90 90),Z2209,(R (R Z4354 u86 86) u120 120),(R (R Z6847 u64 64) u98 98)⟩,⟨Z985,(R Z2484 u80 80),(R (R (R Z5028 u63 63) u102 102) u127 127),(R Z7127 u64 64)⟩,⟨Z1321,(R Z2809 u63 63),(R (R Z5427 u86 86) u120 120),(R (R Z7453 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7459 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1360,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R (R Z5442 u63 63) u86 86) u90 90) u127 127)⟩,⟨⟨Z247,(R Z7704 u64 64),Z247,Z247⟩,(R (R Z1920 u102 102) u103 103),Z3546,(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127)⟩,⟨Z528,Z2224,(R (R Z4432 u90 90) u100 100),Z6853⟩,⟨(R u24 Z994 24),(R u113 Z2506 113),(R (R Z5064 u78 78) u102 102),(R Z7154 u44 44)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7477 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1425,(R (R Z3046 u124 124) u127 127),(R (R (R Z5498 u63 63) u86 86) u127 127)⟩,⟨⟨Z321,(R (R Z7749 u44 44) u98 98),Z321,Z321⟩,Z2032,Z3642,Z6731⟩,⟨(R (R Z590 u16 16) u44 44),(R u45 Z2312 45),(R (R Z4750 u63 63) u127 127),(R Z6877 u64 64)⟩,⟨Z1023,(R u49 Z2529 49),(R (R (R Z5157 u78 78) u102 102) u103 103),Z7270⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7536,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u49 (R u1 Z1675 1) 49),Z3328,(R (R (R Z5583 u63 63) u120 120) u127 127)⟩,⟨⟨(R u24 Z369 24),(R Z7780 u44 44),(R u24 Z369 24),(R u24 Z369 24)⟩,Z2049,Z3763,(R (R Z6784 u16 16) u80 80)⟩,⟨Z724,(R u126 (R u109 Z2361 109) 126),(R Z4822 u120 120),(R Z6949 u98 98)⟩,⟨(R u24 Z1155 24),(R u49 Z2591 49),(R (R (R Z5221 u63 63) u86 86) u127 127),(R (R (R Z7404 u16 16) u44 44) u80 80)⟩⟩,⟨⟨⟨Z175,Z7601,Z175,Z175⟩,(R (R Z1813 u100 100) u103 103),Z3460,(R (R (R Z5704 u63 63) u120 120) u127 127)⟩,⟨⟨Z472,Z7813,Z472,Z472⟩,Z2165,Z3875,Z6813⟩,⟨Z908,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z4893 u63 63) u127 127),(R (R (R Z7075 u16 16) u44 44) u80 80)⟩,⟨(R u24 Z1211 24),(R (R Z2678 u100 100) u124 124),(R Z5332 u103 103),(R (R Z7436 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7463 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1374,(R u24 Z2847 24),(R (R (R Z5455 u86 86) u96 96) u102 102)⟩,⟨⟨Z267,(R (R Z7734 u44 44) u98 98),Z267,Z267⟩,Z1940,Z3594,(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127)⟩,⟨Z544,Z2239,(R (R (R Z4551 u63 63) u96 96) u127 127),Z6858⟩,⟨Z998,(R u113 Z2511 113),(R (R (R Z5093 u78 78) u86 86) u102 102),Z7183⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1447,(R (R Z3050 u124 124) u127 127),(R (R (R Z5520 u63 63) u90 90) u127 127)⟩,⟨⟨Z331,(R (R Z7758 u64 64) u98 98),Z331,Z331⟩,Z2036,Z3672,Z6743⟩,⟨Z606,(R u109 Z2318 109),(R (R Z4783 u63 63) u127 127),(R (R Z6917 u16 16) u80 80)⟩,⟨Z1030,(R u113 Z2549 113),(R (R (R (R Z5164 u63 63) u78 78) u102 102) u127 127),(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7579,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1723,Z3352,(R (R (R Z5600 u90 90) u96 96) u103 103)⟩,⟨⟨Z386,Z7787,Z386,Z386⟩,(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),Z3794,(R (R Z6788 u16 16) u80 80)⟩,⟨(R (R (R Z771 u77 77) u80 80) u95 95),(R u45 Z2386 45),(R (R Z4850 u96 96) u102 102),(R Z7009 u44 44)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R u113 Z2605 113),(R (R Z5264 u96 96) u120 120),(R (R (R Z7410 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨Z184,Z7607,Z184,Z184⟩,Z1819,Z3488,(R (R (R (R Z5724 u63 63) u96 96) u102 102) u127 127)⟩,⟨⟨Z483,(R (R Z7822 u44 44) u64 64),Z483,Z483⟩,Z2178,(R (R Z4152 u78 78) u100 100),Z6831⟩,⟨(R (R Z934 u86 86) u90 90),Z2469,(R (R Z4917 u78 78) u120 120),(R (R Z7080 u16 16) u80 80)⟩,⟨(R u24 Z1217 24),(R u113 Z2708 113),(R Z5368 u96 96),(R (R (R Z7445 u16 16) u80 80) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1409 u89 89) u95 95),(R u24 Z2859 24),(R (R (R (R Z5463 u63 63) u86 86) u96 96) u127 127)⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (R Z7740 u64 64) u98 98),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,Z1948,Z3618,(R (R (R Z5849 u63 63) u120 120) u127 127)⟩,⟨Z555,Z2272,(R (R (R Z4620 u63 63) u102 102) u127 127),(R Z6863 u44 44)⟩,⟨(R u24 Z1002 24),(R u113 Z2515 113),(R (R (R Z5114 u63 63) u78 78) u127 127),(R (R Z7197 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u29 Z1483 29) u30 30),(R u126 (R u94 Z3197 94) 126),(R (R Z5538 u96 96) u120 120)⟩,⟨⟨(R Z349 u103 103),Z7770,(R Z349 u103 103),(R Z349 u103 103)⟩,Z2040,Z3719,Z6755⟩,⟨(R Z613 u80 80),(R u45 Z2330 45),(R Z4799 u86 86),(R (R Z6937 u16 16) u80 80)⟩,⟨(R Z1038 u88 88),(R u113 Z2557 113),(R (R (R (R Z5189 u63 63) u78 78) u120 120) u127 127),(R Z7354 u98 98)⟩⟩,⟨⟨⟨Z150,(R Z7589 u98 98),Z150,Z150⟩,Z1737,Z3382,(R (R Z5626 u90 90) u103 103)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z7793 u64 64),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u109 Z2110 109),Z3821,Z6797⟩,⟨(R (R Z776 u77 77) u95 95),(R u109 Z2409 109),(R (R Z4859 u100 100) u102 102),(R (R Z7053 u16 16) u80 80)⟩,⟨(R u24 Z1203 24),(R u113 Z2615 113),(R (R (R Z5291 u63 63) u103 103) u127 127),(R (R Z7415 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z7629 u64 64),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1825,Z3495,(R (R (R Z5737 u63 63) u96 96) u127 127)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z7839 u64 64),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,Z2189,(R Z4273 u100 100),(R Z6842 u98 98)⟩,⟨Z960,Z2478,(R (R (R Z4965 u63 63) u86 86) u127 127),(R Z7100 u44 44)⟩,⟨(R u24 Z1221 24),Z2757,(R (R Z5420 u86 86) u96 96),(R (R (R Z7449 u16 16) u80 80) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1414,(R u60 Z2962 60),(R (R (R Z5484 u86 86) u103 103) u120 120)⟩,⟨⟨Z308,(R Z7744 u98 98),Z308,Z308⟩,Z1996,Z3633,(R (R (R Z6323 u16 16) u44 44) u80 80)⟩,⟨Z567,(R (R Z2292 u100 100) u124 124),(R (R Z4672 u63 63) u127 127),Z6869⟩,⟨(R u24 Z1007 24),Z2522,(R (R (R Z5139 u78 78) u96 96) u102 102),(R Z7249 u98 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7530 u64 64) u98 98),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1565 29),Z3318,(R (R (R Z5565 u63 63) u103 103) u127 127)⟩,⟨⟨(R u24 Z356 24),Z7774,(R u24 Z356 24),(R u24 Z356 24)⟩,Z2044,Z3756,Z6774⟩,⟨(R u45 (R u29 Z634 29) 45),(R u45 Z2336 45),(R Z4815 u96 96),(R (R Z6941 u16 16) u80 80)⟩,⟨(R u24 Z1108 24),(R u49 Z2579 49),(R Z5208 u86 86),(R (R Z7398 u16 16) u80 80)⟩⟩,⟨⟨⟨Z164,(R (R Z7596 u64 64) u98 98),Z164,Z164⟩,Z1788,Z3434,(R Z5674 u102 102)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z7800 u44 44),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,Z2136,Z3854,Z6803⟩,⟨(R u113 (R u65 Z872 65) 113),Z2435,(R (R Z4872 u102 102) u120 120),(R (R Z7071 u16 16) u80 80)⟩,⟨(R u24 Z1207 24),(R u60 Z2648 60),(R Z5322 u86 86),(R (R Z7419 u16 16) u80 80)⟩⟩,⟨⟨⟨Z218,(R (R Z7696 u64 64) u98 98),Z218,Z218⟩,Z1834,Z3501,(R (R (R Z5753 u100 100) u102 102) u103 103)⟩,⟨Z512,(R Z2212 u44 44),(R (R (R Z4367 u63 63) u86 86) u127 127),Z6848⟩,⟨Z986,(R Z2486 u80 80),(R (R (R Z5035 u63 63) u103 103) u127 127),(R Z7145 u44 44)⟩,⟨Z1322,Z2810,(R (R (R Z5430 u63 63) u86 86) u127 127),(R (R (R Z7454 u16 16) u44 44) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13731 ok13731)
