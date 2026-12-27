import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s20536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85772107743256) (lf 57349) (lf 57349)) (node (lf 8707709976289488486540) (lf 9076590800270807924758) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 59928820162629) (lf 2023669)) (node (node (lf 1155085) (lf 117659958689846) (lf 1155085) (lf 1155085)) (node (lf 93091568025196665124454420) (lf 108862657576996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 134704470319253) (lf 3408175)) (node (node (lf 5838659591) (lf 918829986595848232) (lf 5838659591) (lf 5838659591)) (node (lf 516139) (lf 8781695128555888640080) (lf 516139) (lf 516139)) (lf 1892581) (lf 3539325)) (node (node (lf 8412526040113556504708) (lf 8707601867903835865096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1663171) (lf 7315497005) (lf 918841536836894748))) (node (node (node (lf 7158066364012550996100) (lf 105563585773596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458762415) (lf 101166210285606) (lf 131404458762415) (lf 131404458762415)) (lf 130305886822541) (lf 210015244697710)) (node (node (lf 3154239495) (lf 117661971955796) (lf 3154239495) (lf 3154239495)) (node (lf 65424767508503) (lf 107763280150566) (lf 65424767508503) (lf 65424767508503)) (lf 135804116164759) (lf 3506497)) (node (node (lf 1253401) (lf 7822284272944942678060) (lf 1253401) (lf 1253401)) (lf 4094074909) (lf 7852630117) (lf 11543085091)) (node (node (lf 31339370061863) (lf 101164197019656) (lf 31339370061863) (lf 31339370061863)) (lf 8412670170696942895236) (lf 139654017663206) (lf 139648916504616))) (node (node (node (lf 13221666949) (lf 15033172008) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 127555697705016) (lf 35737416622121) (lf 35737416622121)) (lf 5436448841) (lf 3416479)) (node (node (lf 29139004497941) (lf 7527046284777389129752) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 114361021104176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1728715) (lf 3391835)) (node (node (lf 1279072875734867988) (lf 7896125296833490157620) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 8523358271) (lf 7047274535) (lf 14228414548)) (node (node (lf 1400875) (lf 91268994875406) (lf 1400875) (lf 1400875)) (lf 40136939708425) (lf 1657385143260282928) (lf 1144009973803499566))) (node (node (node (lf 9740061028098481635332) (lf 116559910174766) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12282388627) (lf 1998964) (lf 12282388627) (lf 12282388627)) (lf 5839167571) (lf 3408159)) (node (node (lf 117110136316053) (lf 7896125281440327368728) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953443865) (lf 108864805060676) (lf 35737953443865) (lf 35737953443865)) (lf 14832804045) (lf 3285391)) (node (node (lf 1351843) (lf 81372987424776) (lf 1351843) (lf 1351843)) (lf 1441187619047702584) (lf 1908841) (lf 774708756306296856)) (node (node (lf 90673421184014633310388236) (lf 8707691946493453205524) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 128106595131529) (lf 16443416757) (lf 918839882200670272)))) (node (node (node (node (lf 1138821) (lf 98966247473176) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 114359276273686) (lf 26941189316623) (lf 26941189316623)) (lf 100344827939109294114947140) (lf 16577798329)) (node (node (lf 112710479093899) (lf 112163071557696) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025301) (lf 8781695104366632828964) (lf 134702591025301) (lf 134702591025301)) (lf 1098999269653364932) (lf 3473717)) (node (node (lf 118207768879251) (lf 864791188308672552) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 130857453863016) (lf 1548467) (lf 1548467)) (lf 1876131) (lf 3441023)) (node (node (lf 88859811084653856798556166) (lf 7674593206973476683784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926681079912863791333380) (lf 130307833233580) (lf 1144000075715338268))) (node (node (node (lf 1409392645) (lf 117658213859356) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 129753513033766) (lf 131403384938639) (lf 131403384938639)) (lf 8707854109071898132620) (lf 17114718431)) (node (node (lf 95667109314694) (lf 139652339056726) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855638) (lf 127554489745446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1108007568553951382) (lf 3293509)) (node (node (lf 31337759285257) (lf 9371900847131911159852) (lf 31337759285257) (lf 31337759285257)) (lf 499741) (lf 15906709733) (lf 13087653934)) (node (node (lf 57728185999399) (lf 108860778528776) (lf 57728185999399) (lf 57728185999399)) (lf 127008023060679) (lf 139654017630382) (lf 878300894926897196))) (node (node (node (lf 1543626759) (lf 100067101294636) (lf 1543626759) (lf 1543626759)) (node (lf 3288703017) (lf 127556503011396) (lf 3288703017) (lf 3288703017)) (lf 663625) (lf 3547567)) (node (node (lf 46732801187861) (lf 7084333434206809341976) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 130853695766576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510321741) (lf 3539291)) (node (node (lf 120956816359564) (lf 9371810780636921724982) (lf 120956816359564) (lf 120956816359564)) (lf 516143) (lf 7986798631) (lf 14362632278)) (node (node (lf 11611234443) (lf 130851414065166) (lf 11611234443) (lf 11611234443)) (lf 57729796874309) (lf 16443662547) (lf 1008905283517022260))) (node (node (node (lf 900803497552822404) (lf 100067638165556) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1482805) (lf 6494001601647080685604) (lf 1482805) (lf 1482805)) (lf 16309215443) (lf 3522847)) (node (node (lf 6641530511650192507012) (lf 864776894657396764) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 129755526299716) (lf 12416639157) (lf 12416639157)) (lf 17114603743) (lf 3277173)) (node (node (lf 1351717) (lf 96766150443016) (lf 1351717) (lf 1351717)) (lf 12953575601) (lf 15638241481) (lf 963859940656201752)) (node (node (lf 130304007577771) (lf 9003074038853966594068) (lf 130304007577771) (lf 130304007577771)) (lf 1044945627757707400) (lf 69826975162423) (lf 1008913531800387648)))) (node (node (node (node (lf 1138823) (lf 116558433779736) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 101166076067876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 114912724082885) (lf 1908921)) (node (node (lf 112711552835717) (lf 139650862661696) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 96768163708966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9003002017000365523092) (lf 3277113)) (node (node (lf 118209782145171) (lf 1144024264971190312) (lf 118209782145171) (lf 118209782145171)) (lf 1466539) (lf 1892515) (lf 10939990040)) (node (node (lf 127005875364007) (lf 6789194527430081380360) (lf 127005875364007) (lf 127005875364007)) (lf 112713432342661) (lf 1957999) (lf 98966985670696))) (node (node (node (lf 9463472261) (lf 11677319208) (lf 9463472261) (lf 9463472261)) (node (lf 8781442908838841073806) (lf 1441840) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 5436399631) (lf 2089153)) (node (node (lf 10134659219) (lf 6715317487938654404632) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 7674674293757002055728) (lf 101717107859607) (lf 101717107859607)) (lf 761931) (lf 3490125)) (node (node (lf 101715094446217) (lf 7527091332868290822190) (lf 101715094446217) (lf 101715094446217)) (lf 12685058221) (lf 16443613413) (lf 12886237248)) (node (node (lf 57727649128485) (lf 130851011411976) (lf 57727649128485) (lf 57727649128485)) (lf 1035945575462789314) (lf 7449944145) (lf 954857689941966892))) (node (node (node (lf 13355786375) (lf 116559775957036) (lf 13355786375) (lf 13355786375)) (node (lf 105564995961004) (lf 130855172161606) (lf 105564995961004) (lf 105564995961004)) (lf 6510223433) (lf 3277077)) (node (node (lf 117108257235091) (lf 7084360455804573614104) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772813353) (lf 108863999754296) (lf 31339772813353) (lf 31339772813353)) (lf 761941) (lf 3490145)) (node (node (lf 19193315342) (lf 9371900852629469298742) (lf 19193315342) (lf 19193315342)) (lf 12953575599) (lf 15638257831) (lf 15033172035)) (node (node (lf 15771984011) (lf 8781587005880947834894) (lf 15771984011) (lf 15771984011)) (lf 114912455614661) (lf 2007157) (lf 864791188510081078))) (node (node (node (lf 109961364447364) (lf 116560312827956) (lf 109961364447364) (lf 109961364447364)) (node (lf 64324987412501) (lf 8707610890496253411364) (lf 64324987412501) (lf 64324987412501)) (lf 46734814781461) (lf 3309861)) (node (node (lf 7822230220957683957892) (lf 7895981168451274506268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703129) (lf 127556637229126) (lf 106115288703129) (lf 106115288703129)) (lf 193520556802128) (lf 3187075)) (node (node (lf 88255274414894044026257412) (lf 1114120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953526449) (lf 15906726059) (lf 107212853018652)) (node (node (lf 130304007577765) (lf 1228822) (lf 130304007577765) (lf 130304007577765)) (lf 630859) (lf 16577880247) (lf 1008916280780783688)))) (node (node (node (node (lf 1204363) (lf 10469310492) (lf 1204363) (lf 1204363)) (node (lf 97318524510375) (lf 127554355527716) (lf 97318524510375) (lf 97318524510375)) (lf 121510062301381) (lf 208914994659388)) (node (node (lf 918828891447050372) (lf 116561923440716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 7305739406784581795878) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1540295949585891398) (lf 3350935)) (node (node (lf 963870386017198226) (lf 7084369473998944649260) (lf 963870386017198226) (lf 963870386017198226)) (lf 4362575917) (lf 1990851) (lf 13087506460)) (node (node (lf 26940786663461) (lf 8560081958509419560968) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289221) (lf 909359) (lf 105564055535656))) (node (node (node (lf 10000375941) (lf 13422362664) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 107764488110136) (lf 1450033) (lf 1450033)) (lf 1504262754050588742) (lf 3162371)) (node (node (lf 14161207443) (lf 864774695634141208) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 8781478938181588418608) (lf 135801968418967) (lf 135801968418967)) (lf 1810643) (lf 3424597)) (node (node (lf 828746454143238280) (lf 9371864819434403758126) (lf 828746454143238280) (lf 828746454143238280)) (lf 1564735) (lf 16443547813) (lf 13690830883)) (node (node (lf 31339370061833) (lf 108861046964236) (lf 31339370061833) (lf 31339370061833)) (lf 1035945575395639430) (lf 7315726385) (lf 810743601377476654))) (node (node (node (lf 11208417415) (lf 98967723868206) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 130855843250256) (lf 3691421747) (lf 3691421747)) (lf 15034097868) (lf 3440925)) (node (node (lf 99516339658901) (lf 7822239225953552613400) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772715033) (lf 135252279214136) (lf 31339772715033) (lf 31339772715033)) (lf 761885) (lf 3195235)) (node (node (lf 303139) (lf 7896125303430559924288) (lf 303139) (lf 303139)) (lf 17114325167) (lf 16577781959) (lf 17046683715)) (node (node (lf 59926672416781) (lf 107762072190996) (lf 59926672416781) (lf 59926672416781)) (lf 114912455614601) (lf 13724904574675183108148) (lf 1008906383028650038))) (node (node (node (lf 11476770955) (lf 105565330604086) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 8781442902787499622436) (lf 64324987297813) (lf 64324987297813)) (lf 12544308438262509879316) (lf 3375405)) (node (node (lf 5838675991) (lf 9371810766343270563868) (lf 5838675991) (lf 5838675991)) (node (lf 864792845495992472) (lf 127557308317776) (lf 864792845495992472) (lf 864792845495992472)) (lf 15101321425) (lf 3416479)) (node (node (lf 810742502000967812) (lf 6493992579054663139336) (lf 810742502000967812) (lf 810742502000967812)) (lf 614467) (lf 893035) (lf 878301993364799516)) (node (node (lf 130303739076749) (lf 91269531746326) (lf 130303739076749) (lf 130303739076749)) (lf 15772246155) (lf 16577650871) (lf 1144030864524427348))))) (node (node (node (node (node (lf 286739) (lf 10200875032) (lf 286739) (lf 286739)) (node (lf 8707709974640019669132) (lf 101165136543766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 44535388872717) (lf 16577896633)) (node (node (lf 42334217805837) (lf 123157516910646) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 127554355527716) (lf 99517816152213) (lf 99517816152213)) (lf 134705007206597) (lf 3457327)) (node (node (lf 5838921751) (lf 1144009971319816232) (lf 5838921751) (lf 5838921751)) (node (lf 417835) (lf 9003056057440805912656) (lf 417835) (lf 417835)) (lf 1925349) (lf 3359103)) (node (node (lf 1368103) (lf 6494001586253917896712) (lf 1368103) (lf 1368103)) (lf 1728707) (lf 130307900154029) (lf 954848888547205148))) (node (node (node (lf 1089541) (lf 109961632350236) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 114360350015526) (lf 131403519221903) (lf 131403519221903)) (lf 8707854109071898132676) (lf 210015244697662)) (node (node (lf 122887) (lf 123159530176596) (lf 122887) (lf 122887)) (node (lf 65424633258007) (lf 108862791794726) (lf 65424633258007) (lf 65424633258007)) (lf 135804116066455) (lf 3522881)) (node (node (lf 13745439023113) (lf 9371810775139363586092) (lf 13745439023113) (lf 13745439023113)) (lf 499765) (lf 7852564549) (lf 11544059948)) (node (node (lf 26940786663433) (lf 8560117987306438590472) (lf 26940786663433) (lf 26940786663433)) (lf 8412670172895966150788) (lf 1144045712696983726) (lf 783720904101576748))) (node (node (node (lf 13221798021) (lf 17046683688) (lf 13221798021) (lf 13221798021)) (node (lf 3288719401) (lf 129754720993336) (lf 3288719401) (lf 3288719401)) (lf 6510223437) (lf 3449251)) (node (node (lf 46731190542357) (lf 7822194189957278826520) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 8560226095687728234544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122060556353738) (lf 3440987)) (node (node (lf 1279072875734867980) (lf 7379562420672666271798) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 4228309039) (lf 7986864231) (lf 14227767363)) (node (node (lf 3154485291) (lf 96766553096206) (lf 3154485291) (lf 3154485291)) (lf 57729796874311) (lf 1657385142991847472) (lf 819754092724666420))) (node (node (node (lf 110511187370119) (lf 117659421818926) (lf 110511187370119) (lf 110511187370119)) (node (lf 16308953267) (lf 2015350) (lf 16308953267) (lf 16308953267)) (lf 14430150867) (lf 3440927)) (node (node (lf 99516339626117) (lf 8265060162915189489688) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511025036863824265240) (lf 114362363281476) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 14832803997) (lf 3375473)) (node (node (lf 1368227) (lf 82472499068936) (lf 1368227) (lf 1368227)) (lf 1441187619047702576) (lf 7047028777) (lf 819744752580083736)) (node (node (lf 90673421238059478307651596) (lf 108861583835156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 128107132035209) (lf 134705544077493) (lf 954868679756505152)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 134150485868566) (lf 61026184060967) (lf 61026184060967)) (lf 100344827885064449117683724) (lf 2007273)) (node (node (lf 112711552835723) (lf 116561118134336) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915996881045) (lf 6789194543922755797030) (lf 103915996881045) (lf 103915996881045)) (lf 990909030104334484) (lf 3359031)) (node (node (lf 100615582834823) (lf 1144014369366392872) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548459) (lf 130857722298476) (lf 1548459) (lf 1548459)) (lf 1925351) (lf 3473791)) (node (node (lf 88859811120682653817520134) (lf 91268592222216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 97926681115941660810297348) (lf 1067481769849749676) (lf 94568939094056))) (node (node (node (lf 2483134469) (lf 123155772080156) (lf 2483134469) (lf 2483134469)) (node (lf 131404458745999) (lf 130853024677926) (lf 131404458745999) (lf 131404458745999)) (lf 8707854107422429315212) (lf 17114718399)) (node (node (lf 11678113930) (lf 139653010145376) (lf 11678113930) (lf 11678113930)) (node (lf 101717107957911) (lf 135251071254566) (lf 101717107957911) (lf 101717107957911)) (lf 1108003719927611542) (lf 3342661)) (node (node (lf 84122774184073) (lf 7084360467899201519662) (lf 84122774184073) (lf 84122774184073)) (lf 12953559221) (lf 16443580645) (lf 12080930868)) (node (node (lf 57727112241161) (lf 114358336749576) (lf 57727112241161) (lf 57727112241161)) (lf 118210990497927) (lf 7449976937) (lf 819749701120606252))) (node (node (node (lf 9597689991) (lf 105564659515436) (lf 9597689991) (lf 9597689991)) (node (lf 4362477613) (lf 129755526299716) (lf 4362477613) (lf 4362477613)) (lf 794705) (lf 3383707)) (node (node (lf 83418980840614172431630340) (lf 7527055291976643887128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 135251742343216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 794717) (lf 3318163)) (node (node (lf 120958896808084) (lf 9371846809433940754486) (lf 120958896808084) (lf 120958896808084)) (lf 8523341871) (lf 16040927463) (lf 14362001475)) (node (node (lf 15772000427) (lf 8560027918612425900046) (lf 15772000427) (lf 15772000427)) (lf 44535120437257) (lf 16577880275) (lf 1008913530995081268))) (node (node (node (lf 109960357789828) (lf 105565196386356) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638579237) (lf 6789149506826970382372) (lf 31339638579237) (lf 31339638579237)) (lf 14430134419) (lf 3178789)) (node (node (lf 7822122132367603810436) (lf 918820090991149084) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719513) (lf 130855037943876) (lf 106115288719513) (lf 106115288719513)) (lf 17114587351) (lf 3211639)) (node (node (lf 29140078370853) (lf 101164197019656) (lf 29140078370853) (lf 29140078370853)) (lf 106115557171377) (lf 128108541542600) (lf 1144003925751349272)) (node (node (lf 95119232770189) (lf 101165136543766) (lf 95119232770189) (lf 95119232770189)) (lf 1044949476249747592) (lf 69826975031351) (lf 1144019866924638272)))) (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (node (lf 91277957880799342247591950) (lf 108862657576996) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 114912724082829) (lf 135256306679992)) (node (node (lf 112711552966797) (lf 112163608428616) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 8560081975002093977638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1098999269653250196) (lf 3359035)) (node (node (lf 118209782145159) (lf 7084333445201925619756) (lf 118209782145159) (lf 118209782145159)) (lf 104466222563498) (lf 1990891) (lf 10201096216)) (node (node (lf 1035923583015338118) (lf 7231916385199915925512) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125908377215173) (lf 7449927727) (lf 98960543219752))) (node (node (node (lf 10000343173) (lf 12080021544) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651726) (lf 127555160834096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 7449747471) (lf 17114603713)) (node (node (lf 12013707411) (lf 7084252369413516525592) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 101166881374256) (lf 135802102669479) (lf 135802102669479)) (lf 680011) (lf 3408207)) (node (node (lf 828746454143238280) (lf 9371765740242601426990) (lf 828746454143238280) (lf 828746454143238280)) (lf 12685058205) (lf 15906676933) (lf 12885450816)) (node (node (lf 31338833158153) (lf 8707908112678497615880) (lf 31338833158153) (lf 31338833158153)) (lf 963880284776317062) (lf 7449944113) (lf 963864884029186092))) (node (node (node (lf 10134610055) (lf 117659287601196) (lf 10134610055) (lf 10134610055)) (node (lf 12886352046) (lf 1704016) (lf 12886352046) (lf 12886352046)) (lf 123709085556937) (lf 3326231)) (node (node (lf 99516339626131) (lf 7896017195049270280216) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813337) (lf 114361557975096) (lf 31339772813337) (lf 31339772813337)) (lf 6241820701) (lf 3514795)) (node (node (lf 19193643030) (lf 8265042170506912530496) (lf 19193643030) (lf 19193643030)) (lf 17114341567) (lf 16577847527) (lf 15033983072)) (node (node (lf 1417261) (lf 130851414065166) (lf 1417261) (lf 1417261)) (lf 128106595147973) (lf 7852679221) (lf 918834384642531382))) (node (node (node (lf 1006739467) (lf 117659824472116) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 6789194542823244169252) (lf 31339638464533) (lf 31339638464533)) (lf 64327135043605) (lf 3326245)) (node (node (lf 7822230220957885309060) (lf 9371720694350722990108) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 129755660517446) (lf 12953526453) (lf 12953526453)) (lf 23623114844) (lf 3219847)) (node (node (lf 99517413499013) (lf 127552476479496) (lf 99517413499013) (lf 99517413499013)) (lf 869299194305118384) (lf 16040943819) (lf 774708756574732316)) (node (node (lf 103915728511117) (lf 130851950936086) (lf 103915728511117) (lf 103915728511117)) (lf 614411) (lf 17114783959) (lf 1144024269602144328)))) (node (node (node (node (lf 1597579) (lf 94568469331996) (lf 1597579) (lf 1597579)) (node (lf 105015240155303) (lf 129753378816036) (lf 105015240155303) (lf 105015240155303)) (lf 130306155323589) (lf 208914457788476)) (node (node (lf 1171471) (lf 117661435084876) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 7674674288259443916838) (lf 1499191) (lf 1499191)) (lf 1540278906820018198) (lf 3375425)) (node (node (lf 7896026202252887867526) (lf 7822239236948668891180) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4362575901) (lf 1990819) (lf 327715)) (node (node (lf 31338833174565) (lf 8707655911099364409352) (lf 31338833174565) (lf 31338833174565)) (lf 8412670172896167502018) (lf 8523735087) (lf 116561319460904))) (node (node (node (lf 11074117765) (lf 13690830888) (lf 11074117765) (lf 11074117765)) (node (lf 26941189365801) (lf 108863999754296) (lf 26941189365801) (lf 26941189365801)) (lf 1504262754050588686) (lf 3187075)) (node (node (lf 945853788350218387) (lf 1008889885857480728) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015642742935) (lf 9076626843361478115376) (lf 105015642742935) (lf 105015642742935)) (lf 1810635) (lf 3359063)) (node (node (lf 101165338640520) (lf 7084369478396991160372) (lf 101165338640520) (lf 101165338640520)) (lf 4362592311) (lf 15369543845) (lf 13691543628)) (node (node (lf 57728186064937) (lf 114358605185036) (lf 57728186064937) (lf 57728186064937)) (lf 1646665) (lf 7315529777) (lf 819750800632234030))) (node (node (node (lf 13355901063) (lf 100067235512366) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 1900648) (lf 12282405043) (lf 12282405043)) (lf 15034097864) (lf 3490077)) (node (node (lf 117108525703317) (lf 7527136356769936703512) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953542185) (lf 8707908139066776682552) (lf 35737953542185) (lf 35737953542185)) (lf 15101305045) (lf 3260771)) (node (node (lf 319523) (lf 9371864829330008408128) (lf 319523) (lf 319523)) (lf 1581121) (lf 16577781927) (lf 17047249022)) (node (node (lf 59926403915789) (lf 1212436) (lf 59926403915789) (lf 59926403915789)) (lf 128106595147913) (lf 16443662517) (lf 1008913531129298998))) (node (node (node (lf 13624254603) (lf 109963377180726) (lf 13624254603) (lf 13624254603)) (node (lf 93089501971846011145191444) (lf 8560118002699601379364) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 102762974726246480931749908) (lf 3391789)) (node (node (lf 47832447000599) (lf 9371846795140289593372) (lf 47832447000599) (lf 47832447000599)) (node (lf 516157) (lf 129756331606096) (lf 516157) (lf 516157)) (lf 15101305041) (lf 3441021)) (node (node (lf 1026919682631049378) (lf 6789140484234552836104) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 680003) (lf 893005) (lf 864776894858919964)) (node (node (lf 6936768500368374268044) (lf 6789194535126662774806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1053954476615417994) (lf 140204310421687) (lf 1144031964036055126))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568200896536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488437388) (lf 107762206408726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 59928820162573) (lf 2023657)) (node (node (lf 9887797121270128132100) (lf 139650191573046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447573) (lf 135250937036836) (lf 103916265447573) (lf 103916265447573)) (lf 121510330671253) (lf 3522863)) (node (node (lf 84023517546404981246148614) (lf 819754091852234792) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1414164371881738282) (lf 9076843033735778336848) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1990885) (lf 3383707)) (node (node (lf 30239724216359) (lf 6789149491433807593480) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 130307497500845) (lf 963856087936163868))) (node (node (node (lf 872488965) (lf 112160655638556) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 1359910) (lf 131403384971431) (lf 131403384971431)) (lf 8117504253868195217548) (lf 210015244632126)) (node (node (lf 385039) (lf 139652204838996) (lf 385039) (lf 385039)) (node (lf 65424633159703) (lf 8560226090190170095654) (lf 65424633159703) (lf 65424633159703)) (lf 1108007568553951430) (lf 3547567)) (node (node (lf 31337759301653) (lf 9371864818334892130348) (lf 31337759301653) (lf 31337759301653)) (lf 4094009373) (lf 7852564517) (lf 13087637548)) (node (node (lf 57727649128487) (lf 8707691939896383438856) (lf 57727649128487) (lf 57727649128487)) (lf 1630279) (lf 131407344877742) (lf 810742501865848876))) (node (node (node (lf 1105927) (lf 95669054717996) (lf 1105927) (lf 1105927)) (node (lf 4362477615) (lf 108864805060676) (lf 4362477615) (lf 4362477615)) (lf 663629) (lf 3482023)) (node (node (lf 46732801155093) (lf 7895981166252251250712) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 127555160834096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810525) (lf 3473755)) (node (node (lf 103914386137229) (lf 7527136373262611120182) (lf 103914386137229) (lf 103914386137229)) (lf 516151) (lf 7449927719) (lf 14228676692)) (node (node (lf 90068884478223274941366282) (lf 108861181181966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 44535120453641) (lf 7986913395) (lf 918841538447507508))) (node (node (node (lf 110511187370117) (lf 123156980039726) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308920467) (lf 129757942218856) (lf 16308920467) (lf 16308920467)) (lf 16309199059) (lf 3473695)) (node (node (lf 117108525670533) (lf 9371864807339775852568) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 8560226106682844512324) (lf 106115288719541) (lf 106115288719541)) (lf 14832738461) (lf 3408241)) (node (node (lf 1400995) (lf 90169080578056) (lf 1400995) (lf 1400995)) (lf 1441187619047669808) (lf 13282128667113555558440) (lf 918817891968114712)) (node (node (lf 90673421238059478307602444) (lf 114359142055956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1044949476249747652) (lf 1103514964915290292) (lf 954870336271843392)))) (node (node (node (node (lf 1335429) (lf 105563317338136) (lf 1335429) (lf 1335429)) (node (lf 61026184060943) (lf 91270471270436) (lf 61026184060943) (lf 61026184060943)) (lf 100344827939109294114947084) (lf 2007225)) (node (node (lf 95118293049477) (lf 117660629778496) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 7231916401692590342182) (lf 134702322458773) (lf 134702322458773)) (lf 1098999269653364884) (lf 3424567)) (node (node (lf 118207768879239) (lf 954868679756480552) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 135256305746036) (lf 1564851) (lf 1564851)) (lf 1990887) (lf 3506559)) (node (node (lf 88859811120685952352403462) (lf 8560036922513145774088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 117111747322053) (lf 130307833036972) (lf 107213926793256))) (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (node (lf 7010555477762724118670) (lf 101166881374256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8707854109071898083468) (lf 1148553160883421374)) (node (node (lf 11678113926) (lf 702645107438092312) (lf 11678113926) (lf 11678113926)) (node (lf 135802102669491) (lf 8707908129171172032550) (lf 135802102669491) (lf 135802102669491)) (lf 1108007568553853078) (lf 3375437)) (node (node (lf 101715094462613) (lf 7527082325669036064814) (lf 101715094462613) (lf 101715094462613)) (lf 12953559213) (lf 15638241477) (lf 12215148598)) (node (node (lf 31339370061861) (lf 8560226073697495678984) (lf 31339370061861) (lf 31339370061861)) (lf 127007083520135) (lf 7449976913) (lf 864785697394393132))) (node (node (node (lf 10134560903) (lf 109962706092076) (lf 10134560903) (lf 10134560903)) (node (lf 4362477609) (lf 1622086) (lf 4362477609) (lf 4362477609)) (lf 5436448841) (lf 3178761)) (node (node (lf 86321931657363) (lf 9371729699350954491928) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 8707908134668730171440) (lf 1515577) (lf 1515577)) (lf 6510321693) (lf 3375457)) (node (node (lf 120958896808076) (lf 7896125297933001785398) (lf 120958896808076) (lf 120958896808076)) (lf 1040447) (lf 16577798375) (lf 15033172003)) (node (node (lf 11745452171) (lf 8781388847497343172622) (lf 11745452171) (lf 11745452171)) (lf 57729259970569) (lf 16309182643) (lf 1144013272338382900))) (node (node (node (lf 900803497552822404) (lf 109963242962996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864371) (lf 91270471270436) (lf 64325255864371) (lf 64325255864371)) (lf 8929188018558074372242) (lf 3195173)) (node (node (lf 7822230220957885309074) (lf 6715389547731715719196) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526455) (lf 135253084520516) (lf 12953526455) (lf 12953526455)) (lf 139653010940118) (lf 3342711)) (node (node (lf 88255274378863047984037892) (lf 107761266884616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953559225) (lf 7449976939) (lf 1143997876692082712)) (node (node (lf 103915728511141) (lf 107762206408726) (lf 103915728511141) (lf 103915728511141)) (lf 1044949476249731208) (lf 13798700558169410289718) (lf 918844288233209928)))) (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169870) (lf 114360215797796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 130305886871749) (lf 208914994790492)) (node (node (lf 774704907278172292) (lf 123158724870216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002839869819446395028) (lf 9076590809066900946982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1761367) (lf 3391803)) (node (node (lf 819738705199775878) (lf 7084360466799689891884) (lf 819738705199775878) (lf 819738705199775878)) (lf 1548349) (lf 1925315) (lf 10940022812)) (node (node (lf 1035927981061849222) (lf 7674638242969750470664) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 117111478853765) (lf 1040495) (lf 100066497314856))) (node (node (node (lf 11074084997) (lf 12214255656) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715618958) (lf 129754184122416) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5033746447) (lf 1843393)) (node (node (lf 14161191059) (lf 7895909108658213191704) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 8560118009296671146032) (lf 100617327796375) (lf 100617327796375)) (lf 190221686292554) (lf 3457359)) (node (node (lf 84122707067016) (lf 7527136368864564609070) (lf 84122707067016) (lf 84122707067016)) (lf 12684992669) (lf 15906676901) (lf 13087801408)) (node (node (lf 57728185999397) (lf 7231790286609372577804) (lf 57728185999397) (lf 57728185999397)) (lf 1035937878814244998) (lf 7449747505) (lf 1008900885470511148))) (node (node (node (lf 11208351879) (lf 123156845821996) (lf 11208351879) (lf 11208351879)) (node (lf 12886352044) (lf 127557308317776) (lf 12886352044) (lf 12886352044)) (lf 123159329734856) (lf 3375389)) (node (node (lf 117108525670547) (lf 7084369463003828371480) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558569) (lf 8560226100085774745656) (lf 35737953558569) (lf 35737953558569)) (lf 761933) (lf 3539297)) (node (node (lf 19193643022) (lf 9371846814931498893376) (lf 19193643022) (lf 19193643022)) (lf 12819292335) (lf 16040911047) (lf 17046683683)) (node (node (lf 24741897609229) (lf 82473304375316) (lf 24741897609229) (lf 24741897609229)) (lf 110514274869385) (lf 7852564533) (lf 918841538581725238))) (node (node (node (lf 2885787659) (lf 123157382692916) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864357) (lf 8560081973902582349860) (lf 64325255864357) (lf 64325255864357)) (lf 12544308438262509879364) (lf 3162407)) (node (node (lf 1237015) (lf 7084369465202851627036) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 130855172161606) (lf 12416622745) (lf 12416622745)) (lf 193520556802128) (lf 3375485)) (node (node (lf 125906229502117) (lf 129751499767816) (lf 125906229502117) (lf 125906229502117)) (lf 565315) (lf 1071986469458493610) (lf 878296495806578716)) (node (node (lf 130304812916909) (lf 90170020102166) (lf 130304812916909) (lf 130304812916909)) (lf 15772262603) (lf 17114783927) (lf 954875284275494988)))) (node (node (node (node (lf 1335443) (lf 98966515908636) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 130852890460196) (lf 97318524477583) (lf 97318524477583)) (lf 114912724033677) (lf 1711431637323710524)) (node (node (lf 3154239499) (lf 123158993305676) (lf 3154239499) (lf 3154239499)) (node (lf 31339772698647) (lf 8560118003799113007142) (lf 31339772698647) (lf 31339772698647)) (lf 1540295949585891350) (lf 3408193)) (node (node (lf 963870386017198214) (lf 7896026213243641315372) (lf 963870386017198214) (lf 963870386017198214)) (lf 532541) (lf 8929278100447367282850) (lf 1335336)) (node (node (lf 22542605918217) (lf 7231952413996934955016) (lf 22542605918217) (lf 22542605918217)) (lf 7822338331541218279556) (lf 140203773485231) (lf 123156241842216))) (node (node (node (lf 13221601413) (lf 14227767336) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 114361557975096) (lf 35737416622125) (lf 35737416622125)) (lf 1504262754050555918) (lf 3260675)) (node (node (lf 1220629) (lf 6715389545532692463640) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 107763951239216) (lf 135802505322663) (lf 135802505322663)) (lf 1827027) (lf 3424599)) (node (node (lf 101165338624136) (lf 7527136372163099492404) (lf 101165338624136) (lf 101165338624136)) (lf 4362592303) (lf 1892455) (lf 13690830915)) (node (node (lf 57727649128457) (lf 82472901722126) (lf 57727649128457) (lf 57727649128457)) (lf 44535120453701) (lf 7047094321) (lf 864786796906020910))) (node (node (node (lf 13356032135) (lf 105564793733166) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 1933420) (lf 12148170899) (lf 12148170899)) (lf 123159329734856) (lf 3522845)) (node (node (lf 99516071190661) (lf 8265006119719660945432) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 8781695115361749106744) (lf 35737953542169) (lf 35737953542169)) (lf 15101305037) (lf 3178857)) (node (node (lf 352291) (lf 9371909869724328706120) (lf 352291) (lf 352291)) (lf 11806208975238779568176) (lf 15503777959) (lf 702645109250031640)) (node (node (lf 90671650296583557193433100) (lf 129752305074196) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 128107132035269) (lf 16443547861) (lf 1144014371850010678))) (node (node (node (lf 13624270987) (lf 112162400469046) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 8707691955289546227748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 134704470319301) (lf 3457325)) (node (node (lf 5838659603) (lf 9371864809538799108124) (lf 5838659603) (lf 5838659603)) (node (lf 499763) (lf 130855843250256) (lf 499763) (lf 499763)) (lf 123709958095056) (lf 3473789)) (node (node (lf 1026915284114751620) (lf 90169080578056) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1614019) (lf 892973) (lf 878307490923020316)) (node (node (lf 8707709976289488486564) (lf 96767089967126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1679437) (lf 140204310192311) (lf 1144031961552699459))))) (node (node (node (node (node (lf 1106053) (lf 95667712540696) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 108861718052886) (lf 1433647) (lf 1433647)) (lf 59928551661581) (lf 2023609)) (node (node (lf 95118293049483) (lf 109964048269376) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 8707908128071660404772) (lf 101716973625493) (lf 101716973625493)) (lf 134704470204565) (lf 3424565)) (node (node (lf 100615582834835) (lf 864790088797028392) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 129757942218856) (lf 1564861) (lf 1564861)) (lf 1876163) (lf 3408255)) (node (node (lf 56628003266567) (lf 7231871349203642138632) (lf 56628003266567) (lf 56628003266567)) (lf 46734412161093) (lf 130307833233612) (lf 1008913529384468508))) (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (node (lf 131404458746023) (lf 127554489745446) (lf 131404458746023) (lf 131404458746023)) (lf 8707800064226900869260) (lf 1720444884563640382)) (node (node (lf 9597698182) (lf 123159664394326) (lf 9597698182) (lf 9597698182)) (node (lf 93694038668630720082395158) (lf 9076734924254977064998) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 999917328870719638) (lf 3178821)) (node (node (lf 31337759301641) (lf 7896161321232462676012) (lf 31337759301641) (lf 31337759301641)) (lf 499757) (lf 6778560549) (lf 11678277678)) (node (node (lf 31338833174537) (lf 107761266884616) (lf 31338833174537) (lf 31338833174537)) (lf 5839069255) (lf 139654017663150) (lf 810742495423397932))) (node (node (node (lf 2617319431) (lf 98967589650476) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605737) (lf 1605700) (lf 35737416605737) (lf 35737416605737)) (lf 6510223433) (lf 3514795)) (node (node (lf 29139004465157) (lf 9371720692151699734552) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076626847213796245654) (lf 129754184122416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510321749) (lf 3490139)) (node (node (lf 103364630315148) (lf 7822284278442500816950) (lf 103364630315148) (lf 103364630315148)) (lf 8523341879) (lf 7986798663) (lf 14362001443)) (node (node (lf 11745468587) (lf 1163278) (lf 11745468587) (lf 11745468587)) (lf 57729259986953) (lf 16577896691) (lf 963869282075697204))) (node (node (node (lf 83572078723204) (lf 139649654702126) (lf 83572078723204) (lf 83572078723204)) (node (lf 8929043885775664726162) (lf 130857453863016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14295916691) (lf 3490079)) (node (node (lf 117110136348821) (lf 783712100156768284) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974297) (lf 127556503011396) (lf 101717107974297) (lf 101717107974297)) (lf 15101321431) (lf 3482023)) (node (node (lf 1466531) (lf 91268592222216) (lf 1466531) (lf 1466531)) (lf 1441187618913452080) (lf 15638257865) (lf 954846689523949592)) (node (node (lf 97318390292645) (lf 8560226080294565445652) (lf 97318390292645) (lf 97318390292645)) (lf 936859236700815496) (lf 2023543) (lf 963875879145463872)))) (node (node (node (node (lf 1597573) (lf 112160387203096) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 96768029491236) (lf 61026049777679) (lf 61026049777679)) (lf 100344827939109294114897932) (lf 16443580601)) (node (node (lf 112710479093893) (lf 123158187999296) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 7674638259462424887334) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1098995421161226388) (lf 3211577)) (node (node (lf 118209782161559) (lf 1144019866924613672) (lf 118209782161559) (lf 118209782161559)) (lf 1564843) (lf 1892547) (lf 3539327)) (node (node (lf 100617059360903) (lf 8707610875103090622472) (lf 100617059360903) (lf 100617059360903)) (lf 125907840344261) (lf 130307430383788) (lf 95668450738216))) (node (node (node (lf 4630814725) (lf 11543085096) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 114361021104176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449747527) (lf 2089185)) (node (node (lf 1543675923) (lf 6346382606463792283672) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 7231952435987167510576) (lf 135802505339063) (lf 135802505339063)) (lf 9076798001593970114710) (lf 3457357)) (node (node (lf 101715094462601) (lf 7084369475098456277038) (lf 101715094462601) (lf 101715094462601)) (lf 12953559197) (lf 15638241445) (lf 12885426211)) (node (node (lf 26940786647049) (lf 127552476479496) (lf 26940786647049) (lf 26940786647049)) (lf 127008023044231) (lf 7449976881) (lf 918841537910636588))) (node (node (node (lf 11208302727) (lf 112161729380396) (lf 11208302727) (lf 11208302727)) (node (lf 106114751783085) (lf 127556637229126) (lf 106114751783085) (lf 106114751783085)) (lf 6510223437) (lf 3178765)) (node (node (lf 99516071190675) (lf 6715425574329711493144) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 8781713125362212110384) (lf 35737953558581) (lf 35737953558581)) (lf 6241820749) (lf 3408225)) (node (node (lf 990895282651824268) (lf 9371864823832450269238) (lf 990895282651824268) (lf 990895282651824268)) (lf 12953575607) (lf 15638257863) (lf 15033720928)) (node (node (lf 15772016811) (lf 8781442890692871716878) (lf 15772016811) (lf 15772016811)) (lf 57729796874249) (lf 1108019665060905138) (lf 1144013269854871604))) (node (node (node (lf 109961364447366) (lf 112162266251316) (lf 109961364447366) (lf 109961364447366)) (node (lf 64324987412517) (lf 8560036937906308562980) (lf 64324987412517) (lf 64324987412517)) (lf 1744981) (lf 3260709)) (node (node (lf 7822230218758660702340) (lf 7084324429206577840156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416639129) (lf 114362497499206) (lf 12416639129) (lf 12416639129)) (lf 1843297) (lf 3449251)) (node (node (lf 88255274414891845003001860) (lf 108860778528776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12953559217) (lf 16040960235) (lf 89620666974236)) (node (node (lf 97318390243469) (lf 114359276273686) (lf 97318390243469) (lf 97318390243469)) (lf 1663051) (lf 16577880279) (lf 954873085252239432)))) (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 1343524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 112713566560397) (lf 208914994790460)) (node (node (lf 918820095354028164) (lf 139651399532616) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857884217955877012) (lf 7231952430489609371686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 65426780905495) (lf 3522875)) (node (node (lf 963853893275631750) (lf 7527082324569524437036) (lf 963853893275631750) (lf 963853893275631750)) (lf 4362575925) (lf 1925283) (lf 10469531676)) (node (node (lf 8486322024707295297670) (lf 96766150443016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377247941) (lf 8523735087) (lf 100060054863912))) (node (node (node (lf 13221568645) (lf 12885426216) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 130853695766576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7449665551) (lf 17047486656)) (node (node (lf 12013723795) (lf 819738698689347608) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 8707691961886615994416) (lf 135801968418983) (lf 135801968418983)) (lf 1827037) (lf 3539279)) (node (node (lf 101165338640532) (lf 9371810776238875213870) (lf 101165338640532) (lf 101165338640532)) (lf 864795044384964764) (lf 16443547845) (lf 13422362691)) (node (node (lf 57727112224777) (lf 107761535320076) (lf 57727112224777) (lf 57727112224777)) (lf 8486466154191170060422) (lf 7315726417) (lf 1144008874291871788))) (node (node (node (lf 13355835527) (lf 139649520484396) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 129756331606096) (lf 1466419) (lf 1466419)) (lf 14027423944) (lf 3391773)) (node (node (lf 86321931657349) (lf 7527091320773662916632) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 8781587028970692018232) (lf 35737953558553) (lf 35737953558553)) (lf 6241755165) (lf 3162467)) (node (node (lf 157234323701774) (lf 7822338327135587500096) (lf 157234323701774) (lf 157234323701774)) (lf 17114325175) (lf 16040911015) (lf 17046986878)) (node (node (lf 26941055082509) (lf 101165002326036) (lf 26941055082509) (lf 26941055082509)) (lf 128107132035271) (lf 7852433461) (lf 963870386754863158))) (node (node (node (lf 9597722763) (lf 139650057355316) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 8707655926492527198244) (lf 64325255864341) (lf 64325255864341)) (lf 12544200348022960848916) (lf 3162411)) (node (node (lf 3691192343) (lf 9371765730346996776988) (lf 3691192343) (lf 3691192343)) (node (lf 12953526425) (lf 134153707094086) (lf 12953526425) (lf 12953526425)) (lf 23623114832) (lf 3391869)) (node (node (lf 125906229436549) (lf 6125057697579801018376) (lf 125906229436549) (lf 125906229436549)) (lf 581699) (lf 1941613) (lf 878300893853155356)) (node (node (lf 130304007577741) (lf 6494001593950499291158) (lf 130304007577741) (lf 130304007577741)) (lf 13758980235) (lf 16577781943) (lf 1008922877850550356)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (node (lf 131403519221927) (lf 96768163708966) (lf 131403519221927) (lf 131403519221927)) (lf 130306960629957) (lf 2089087)) (node (node (lf 122891) (lf 139651667968076) (lf 122891) (lf 122891)) (node (lf 65424767508519) (lf 8707691956389057855526) (lf 65424767508519) (lf 65424767508519)) (lf 118211661586583) (lf 3473729)) (node (node (lf 963870385950048390) (lf 9371765739143089799212) (lf 963870385950048390) (lf 963870385950048390)) (lf 4094074925) (lf 7047258149) (lf 548904)) (node (node (lf 57727112241189) (lf 7674674271766769500168) (lf 57727112241189) (lf 57727112241189)) (lf 8412634141899923931268) (lf 140203773452463) (lf 123158389325864))) (node (node (node (lf 11074183301) (lf 14362001448) (lf 11074183301) (lf 11074183301)) (node (lf 3288719405) (lf 1507384) (lf 3288719405) (lf 3288719405)) (lf 1712209) (lf 3350935)) (node (node (lf 29139004465171) (lf 7084324427007554584600) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 108863462883376) (lf 135801968320663) (lf 135801968320663)) (lf 1827019) (lf 3359067)) (node (node (lf 1286173) (lf 9371846808334429126708) (lf 1286173) (lf 1286173)) (lf 532543) (lf 7986815079) (lf 13691805772)) (node (node (lf 57728185999369) (lf 90169483231246) (lf 57728185999369) (lf 57728185999369)) (lf 57729259987013) (lf 1657385143260479568) (lf 1008901984982138926))) (node (node (node (lf 40134926082057) (lf 112161863598126) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308936883) (lf 1949806) (lf 16308936883) (lf 16308936883)) (lf 1728595) (lf 3359007)) (node (node (lf 117108257235077) (lf 7822338305145354944536) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638497305) (lf 9003074058645175894072) (lf 31339638497305) (lf 31339638497305)) (lf 15101304989) (lf 3211625)) (node (node (lf 417827) (lf 9371909871923351961676) (lf 417827) (lf 417827)) (lf 11806208975238779568176) (lf 9076870068535266164902) (lf 774702701744513048)) (node (node (lf 90673421238059478307651620) (lf 8707601874500905631764) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 114912455598217) (lf 16443547829) (lf 1144014369366499382))) (node (node (node (lf 909820592747806859) (lf 116560447045686) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93091568025198314593337364) (lf 8781478931584518651940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 117112149942421) (lf 3359023)) (node (node (lf 3691175943) (lf 864785690750451752) (lf 3691175943) (lf 3691175943)) (node (lf 499755) (lf 135253889826896) (lf 499755) (lf 499755)) (lf 106994141370981130044981282) (lf 3506557)) (node (node (lf 1026919682161262724) (lf 8560027915313891016712) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1630403) (lf 7315497005) (lf 918820090991370268)) (node (node (lf 8707655931444491223180) (lf 8707655918795945803798) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 42336231399437) (lf 9372058511608756486326) (lf 1144037461594194016))))))
set_option maxRecDepth 524288 in
private def p20536 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd41c5418b82b6062a326c1630c9906260ad81888c9b0ac45c945ed80ae0ee2159c55b0565150e2b7858680c3193403043b589c21232082c37f00a20ed2001c5430ada17b437586ed0de61a6436c865309fe000c0824c618a9615aa349c7050d260c1262fc331052d317604980ea98b70dfc2a783db076931660b18b9298af17e41634bcb82c62f2a249c03300cd123e24784b90925315619681fa98a717e425543a186fa0e82628c4e30291313e188822c989b0c2c116454982b6152215ec10f02750ade15b82bd062530461e9856a832b058c0ca45498a923042159c2b3032916962b785a49897195c3304c49839e0c4a241c5510905300e25f84228313082c0c444ad86fe0f5460144ab895612f42564ba780ba2e9a5a3c46309510b261be8b46858f0b1c18682c8988f00c46104bf182b22fc2622c00b000e0452621c007022d0ec628d850d043a01540c9429986fe0ec214ac29906120a52620c34d187f188c61ecb2702a530ee26d8c3989ce13f25c9c05d172530de06d84e3091930b62298c2c922b0c741938914823b28fc09489da823304740098118986b30d461b8a190366290261bc1b7037e284261ac97312d606d44b24c3382c200ec0bc4c3185be0b4416d88d4985f276c51f812513e130b626d84fc8b1f00640448b4c8b1b163c281858c9857114c26e842c98531bf433ec6e70cf911fe29d8180855f11fc26142ad855e0ab41894c2786aa0b02612c0b1022d2bee57e8af90b562bea59ecb3d04292e262998b88984702c40774c2180ee0262600c30518021bd260cc0d51831103e1a8840e983f0df426d84dd07451a5e18286a50d2d30761548c1b8e121a36377868c9833138c0a54c178c560d442d14c1580ee029a609c16503920082608c29f0315303e1a88372981b088431585a28dd319bc370c6e10dd1302e12d83129813058c2ab851c8c9b2d0c3264c07838e08b2602c6fb0d731bbc35c4c03806e0e82600c7050d251bde19e835e8c831bdc3208bff8d9e13ca5fec31d0c2d0e261ba8388936b00ac01789b497f72fec5fe8a27033228625fec1b1034a28325fdca0f1466067c50f416d82b205b25fcc04d00d12fde409810310152fd6191861697e716940e383128b9317242614bf184e6147c016816e97df02c40754be397c613ca5f6c4e1071a10925f5c34501ee054a5f4c349014a05525e1c33d17852f9e19385810c352f9627a8be386c62f8636886d30d41103e0e3824f0465102e20584b1081d127626a857b0dc903ce24e80ed8c86198a038c0ed001603ca037c071000e01ba5efc04107392f7600c8013014d2f6e2b983fa882701ec209809897b313d45ebc62517ab2c943664b77849e2dda5e9c3590c592f46296839a979f14bc2b5448382c6120a056c22901592f360b1855d0325120e158819488fb11f424184c2979715440ca4bc98bc2184a5e3c25b05852f1602080ee97870c741b1468f8cda1a3a348c6e10d212f0623184c2977f14cc20f83a28d9714ec021839e8d531b2c354466d8de619b2339c54f177102ce05983128c7f18fc3394bbd843608641894bbb80fa029a1d9c37f07652ee61bf83b4976b15542ae822e974f0dfc5da465f974e197a5a0c59104651ad65a086b4976f15bc2d04bb58aba0ed25d9c55b0329065e0b18196976302dc08a4baf816204525d6c45309f92eae26f865a97530cd41b34ba78e0a1b325d2c0d101be00821b3c4e306cd2e8e270848a974315641dcc37f07712e7e35e84f4973b0dfc2ae83b89737058c2ae8196973313742298424972f138c06d84928ca31b843284b9589ba10925c9c55d03291aee38286ba9723195c36746458c8a1ad233dc6f90cf51af659b86ce8c87190c35e4b8f865e05325c6c6a90d9619c25c5c32d16d52c662728b18971315bc2c445c18dc617025c3c6870dde1bea5c2c5530b412e0e0e3822e9703143428985a096ff140428185a096fb191c37f4703810215dc5b545c38b861b8e38187050dc52d6e1928b5a96f72c9437a4b798b2a18825bbc32d06e52dd61658b73862208da5b8c08f02992dbe0b2816706252db61a08595163f2c7c1b04b6b838e080258fcb1b0c491a9e2ca8b1e8ceb19d437886a696d30fdc2614b67809601ac00480a696cb014c0534b6396a60d8233bc69d0caf1be432b463b96a60d7a0e2c63b0cee07125b0c3810706130a5afc46109392d7605e85d109192d6e26c857d0c352d6612d8b57838e0cc41894b5589b205025a9cb370d392d4619980d902952d3e1298200969b05340a4833301dd2d2e26c86189693038409e4b478a6e0e825a2c66b16871bc433a45a996360d922d3c5a70a1616a2055c0ab002202b2351c70f06be192632486a28d0b192434246d78c761b5c27f4b3d967a18925a0c6e70e152cfe085813a967b1c2c341c6e70d0519fe382867e967702c40104b3988c61232372c5c10c361b9459bc6f90ded2cd602580a696670cfc1b1815516631a6c597c7050cbd2cb62ca8b2b869a2ca63128155164f1c34333c6d30ccd2c96382870296470204100464b8e061c2c32586450dea1ad430d84b108752c8619881fc963f0d043128b1d86c62c6e38187050d352c66049865b866a0532323c6470cb52c5e22584f486cf036c0a5436586ce0bec1b24b15899a0c6c0a04b13867e054a588c3f508452c3e16b833b06c9) (ReplayFast.packedGroup 6 0xdf41c08422967b0d2c59e4d5b811e053a6acc4c1097e12a26abc15503cb197c27941e183ca0bfc0f04acf847e165c5674d37869a34da538c0d90529078e18c823d03c5144e4c08a87035629c211ac5130bc908c611a830f0461314606d8c509a7f0ccc69f4be789922e7c5f341e38386078a6aac4610d7d354e687861a9a8717f46a14d5181b6122a6a7c57d0496306a6a6c10d027515fe125857f088a306a6a5c4df16a12c6e58d86229a9311ac05d4b3d8b2e2cf26a3cd1d16b511e623c86fa9a8b165c6a04d43821e0b126a0c34d0c49192e2ca864a9a7f03640a34d3d8a6a05f2342c2150d0a10ea675c0bd19d5273e05289ce9a77135430d4cbd838632f269cc0b50b97172c2364d37964e055a5a0c09b168134c60408d308cf31a4c33c81de9a6b0d3468c4d338a6a05ea698c0bd028d34be5ad8d2d8dea2c94695c34719e934a61808cf49a4f070c11f81e29a4b13545f3440d87e2103260dc3411835346630d8d190de9348e274862c88f31ae423c4c27831e309a690c3410c451bde16d86f699070d3c6414d1f8646175c30c4d1d8dea2c9468dc34d19e9343616d8d0c9a332c9467a4d1784b60a4a68ac4bf0851344e21484251a2314cc1d04d0f8d2a1bfa686c24d06bd342e2f380f5058d342612c8d029a0f0d7c682cb530c35306e2ca85c08d63130421444098d621022154c5eb0552306c3114d038bae09fa371c0e1091916fe37185be9a03137c5d5814b0072021c066802084ff0c8c13f861899ff14dc1cf4cfd89be052a67dc4e909f933e623380ba99ef06745494cf58b2a1892679c53502fd33c619484d90aee186a677c0d9052533b623184a699d717441494ce998d610a2325c64b0c49339e05281568b83170431249cd8aa62732672c34f05da0dca671cc2903bd33862ac82988d6b1ad421c459b8b3618925c3c0c1028109fe5c3827e99bf189435a843a99bb118c2444cdb81ce052a66ccb7b0c3131d626f8c7499af17ac3114cd596fe3182342c6850d6d334e2ac81048d631ac437f4cd18dfa1abc2064ccf807e05e2666c0f50bce0b12665c52f02f5332626f8b8e998f137c0a64cc580b60eca661c12b184933062978caf806a05f2608c52d18211a3e65782750d1d2cee0298b3a815b01540564cbf814a201a65ec6930cf2078a65dc03b02f932ce29d8cb2996300fc6584cb98a76010c64c4cb7807e14e4146817e996b00f41ce4bdb8a76010c1d1407b80f62f6a659c04307411b1e1e886c687bb14b41ee86c698c7010463146c7807a1b1a2a2c40d0d5e1b020c4c545031132c62978287850e05fa657c275195d0e262938388995f14940b74cad87ea15d2655c25b05891a3e34782e2971b0eec5c64ca98a9e15aa653c6390c9e0212652c25b06aa0b12651c4b7095132861988b6a993f042405d406d809a04bc0364c9d897a13f25c6c52702da2e341c54c9b8aa214bc64cc195032605fc5ac817c992f14ec0bf4c95806e0f7c0354c938a7605f2648c1ef02f9323e026812f00cd323601a81789917013c0334c8980a20f6c0354c5b80a2316a643c03707c201aa642c0d9150b0ccc272814a885b012c60a4427884e12ec21649f5950a27d2641c2eb06e5320612d828e98ff073c28e4c77890e0e8a633c50b0b0d16962a585a4937f014403346ef937e31dc63386ef07b6284a50ec35706251bbe37789be939b2e042ff49cb8cae2c52377c6ef00a2285450e89cb0b6231f44e64a1d80a2285421983b90aaa287263ec555077131ee26d848a98f313742114c7788622852165c307059531d6197814a98cf319c4df4a85892e2a12639c1630aae06540108c7184c202ea368c6d114f629ac0d28a7298df13940a44c6d891613042124c6b897e13f2328c04f0ca131a612586a698cf2dd4377c6ef1429318e24382c896eb01441d94b7187ee01fa544c35516e91c16294856a8df3013408b46f18b7a16d454446ef8862284a373c54b0ad618bc5bf46db8a962eda369c4df02911b463688a75034229ba368c1a9037629a2328c21f0aae064a002c65100090ede2ae83b68d93133427940b996c202e2363c37d18c51a960188066831b012c033417189ca2dc20acc15902e105be0ac816e82b7056c0c646698d4a19a232ec6a50cb91a5636986948d8b1b4c36846b18da61ac2357c6e70d5d1a1e37786868c7b1be431e43058df20c1235fc7050d7d1a2e382868a8c731bc431c44ff8db613fa25ac6c909691b0e36184b48d831b1425a46bf8d7e12d234ac6c7096918f636084b4860b1a5418240058c7a001231cc639000926d62aa829888ff058423f402d805a26d25edc38117b52fc60da8bf097bf0df45ef4b7786a22dda5dfc37d177d2f461be8bd098cb15445e7419382c6064a1fdc38107f506060b0818082ff05840bf417b82c205ea0bec16102f90e761be839c87470df41d143b786fe0eda133c16704cd11b61c1846c82f305840bc4b4b86522d2a1cfc37d073d0e6e1be839a8db3016436c448380b2120a5cdc05d17351b2e1be86ca98c710741cf4bb386220c3c161420588c612920ffc1ff061608125cec05107712e4e2aa8bb896b30d545ac46f387ee10a2376c4eb17a51bae033800901511b660b182bf1765163e272858e8567058c15940b98b92130c05c846c8d3307dc12a465380ba2e72242c0b509850abe24282ae8717)) (q (ReplayFast.packedGroup 6 0x3a861a68da69d3f0d340aa4e9d89c210ac26084909d370ccc06c8cbb1a7d34662688d189d3301440354e97839a02245b84e958a5e14ac14a4e938b22026c1184e9188c62e8e1c68ba282ef038c0bb82949d1f01641184c299852185a746c28f0a7205f2745c5eb0c4d3a2612d85df0bb636ea743c4631d0b13841c6848885472c9415185911a810a8e1a28b2f164a0554151809b0d2607041194e839cfa01641164e8189c22ce2151c34716f20a8c0a94e7f807200ec14a4e7d846608b473dc55703292f062708bc09cf300240334e778d4a00c400880949ab713941998d5a9bdf11ac261458f86320d8a0b8ccdb0666139464281710b1e37bc6da4e6f8bc2138c7374cbb8a7232ec1474e758dea186a666c34d199914e61478539052539ce19980e3052a00ec0a34e7198521872737c0e7167139b601980ea9cd72c945bc4e6986820d8a0eec1c303b9399e5a983629ccb2d4c5a54e638c8e1c3272fc1b5152533de4c28977036a263253ac67706c129a62698e5e92f325e453a8cf7133125e64bc81ab036e29a2730c4d30636397e06181409cbb067c5104e5b8096013c1164e538216309a4bcc979033e260a61fc34d04b60b0c72985e701ea30fa72cc1b9037a068c54e49878342261a72bc32916a9395623485ef0bb6097a61ec34d187a3502594c34d1651394e12d82c09c9702047254e518662038c04681469c9f1bd45928cd6841f287c4e1820f146d301660286149b87138c6e14967869a335c0818c3c92cb25940d981a7141925964b3819b12c916ae52e8a5f0b56296a141c28306251bae02586ea9c9b06d45064e4b8c8e364a311c62319d61c1a724c25b0bea0b0a723c04d0235391601881fa9653071c1168b83013616445944ac9809e0652563cac9158a16ac5634565877615926fbc3591bed37662718dd89c870cec16b83609c830c6c3534df1817a37c2374c6e90bb138fe18e86189c7b17f43164e3b8bce2de271cc5e101c20a522a9c5530bfd37de2cf859d1bed38de04082029c6b0c3c1014dcf9b9e1c3a719cc59095538c608683ab095533365978b2516f233340a94e2f897213042154df982ce37e25a0cd4116820552716cb7d1b25345625b8d149c570c743534e29898a2d42713c1cb0625389619881750bbe0a42711c04b00d537ce0498df29c4316b430d4e0d9c1a2d5270fc1750bbe0a5270ecb3102a5386e09e8137009a01aa61bc463186d386612e8b569c2713641948e130281385e2b48e158bbe184a6adc0e31ab5384e5be8b4a9c2301640c94e0f81a6038c0104e0d8cee0d8a705c69d06c9382607a813883c702040f14e0797861a6c702cb2f17d1317601c8c5c9c0702046c94e0186220c2c63f4dff814e08da6fec31106160a426fdc4d10c39097e12f85ce8ddb17cc3764df984ba00826fbc33116ae2dbc12f851c9beb13841c68dc5091137ce272814e9be3174414b4def81a600826f6ca55142a067c5114de9829637a40a64c7f96de31fc1894deb80ae0fa26f4c0390131379e0a6814b007230826f2c67706c9378e34f8bea9bc32cc41ae4ddf807a0e8a5cec3ed173a0f926eec57b14ad376e2be8a349bb3039c0a74dd78d3a2cdc6eac31d1a75374e2cf851c972f0e345cb4dd1839632b26e7c64906c137365a580bd0ba2123a100c335012608026e5c64906c5372607a8136992300ec6484cdb8666336a6e3c10302a5371626084229b870cc40738093029d34ee2bd8d3a9b8303842474dbd81ce36f26dfc1c7164136f61c6848e9b7714742fb8191058536e619f83629b6f07fc10181c704a517de2f885f70a3936d6199814a80c3068c030458f8012163a6b7c5e11add36962718da49a870d5c6a14db388c63542677c33319dd2e1e1908b86838b05740e24083864a020a66bc34719ad364e1948d92871300bc1c44d1f89a2347a661c04d1985336e2718cda97eb18ec5fa4db1865e0d9a63bc53718ed324e0218c92876f01741db447f808611fa6d7c34d165e2c946d74bd59a362f5458b4daf96f2054c2f380f5095136b6264844f09e9020e26b808281cb03940a74d6f84b6039c6b74dab863a132c30c86f50e022cbc592864902aa35041068bc299d70ca426c8657166e05046758b4a9b53134406183290281369e5978b2502a60a843114da581ce368e2f0848c9a030cd46804da181ee2c4a6cfc5f50589367622584f681e703cc0a9400580e600a40024d9b81f2054a6ccc4f31b2f2f543114d95896e12f4371c5e10dc5364e26c8142883f13940a64415882a107c2614c77808231da6c8c56f0aaa16826c7c0071771363627786369b170e341f64d89823e04da0b6c02f0a4e05b202ac0551829361e6c38809018620726c3c0c9018a20025cfcb9f0c35361617482f5023135f601d8d7c9b07010c6474d81821e04da6bfc12b00cd35f629a81f902f935ee1f2806a9af3180c2544d77806a323a6bac3db094932a62948ca89a7b142c2c44c8f83e234f2622c12f188a323a5a2cb4502d935ce018806a979b1364194861a8d3f2cc41b0418980ba2f32065c67d0d3d001600280ca80c3011c03081889823153c6084d7186c22f865f08b169adf0ba41494d6d8a5216226b5c56f181135a60398084988b0ac46224d678636359619f83609ac717cc2524d6181f2054265cc55d00ba32e2041c0830285357e2668b869abb) (q (ReplayFast.packedGroup 6 0x38b45e64987930e264a4fecacb092e27f27c4c3270afa132c30d4f8794b6294c1e18a4c9f0b06c47c24a41948228cc0da8a2c948306c40d68a409f0b3e0c0da8ab09f072b540d68ac29f03271c2188a5298c30f842968c6096c70ca45b18bcc9eff0f545ba4f7d85d22f226bfc04d1afd0a1e01f82869ef715ec39f4f799966114c5ed4f77889e15ec5cf4f75865e051a10ac33d048a0d8c17f821497b3165c5ec4be5867e2f927b9c3270afa2e7a7b8c4cb1e213dbe0618e5700c32e443644025804a01827b6c3f508511e563ca8799059e1e427b5c1ef19250f8e1f1856a9ed32844510819d12d53d9e01781589ecb3ad43834dcf9b9e2de2706c31d1c193d8e32b8bfe96370d0458d8f229ec3136c2444f5f817a123a7aec32f08fd3d6e26084bb09113d662738cec9eaf06e40d98a769eab13842444f5388a2224a0c9c04f03253aa60098ea899bb136c66e4bf5862e092c2be8bf49ea303dc1a28a829e9f136c59c4f058012001c0328f049897395c62581529e9b2e1c6258d9a9e97092c2c74f49863a092c2be8d050b1d3d1e125835e9e8b0b3c1af4f438a9e0a627a0cd1f0bae11e279fc32102813cf60bc817b000e14040ca4e4985d239226a8c4e31aa136f62f08dbc82af0d140ab4d6f866635ba6afc3211abd354e18e8d529b570d2c6d54b9f89962e7a79dc347125d267618d899c9e7306c40cc8aa497af2f5c279493386820cf419d89329c7314b41e983a0955f269c1e489ae952f043c6294a8d85ea38e24ceca750285079606781e4930f261c54b81a31339261e0dc89869327264c54681a7155d3cde29b83a29e6b0cfc6cd4f3380b23092591cceb1b260c445914a93952613d26efc4211bbd3cc636c84a48aeb06dc0ce8aa483a307442ba41bd8d3a0d7a0d2c1bd135e06944c54d979b2e13d2797c30d060e0a42796c01900160262795c0b501d53c960b08f249e530d045ec4c0f8656303a6ecc3331bb11fb620387ec92d325a451981ab143d383e1e68ae29347383c0a5499993462662793c31b02853c960b281fc9e470c7473441e588d60792790c4c9098e22624cac995034e2a3a295c52b0a5e0a420dec1a3037a2aa278fc52d074139661a08e66934739644d181a5037626124d1ce59131a06844d14f1d866637e4149829102c2383a64fc4e50845097618e8d6483cb097464f415183ca054278dc85b1b8e218a72ece5d14213c662de8a5a9e2f2bbc57c83c713553c56299839a9bbf14cc6ef45fb86ae17ec7694cf780a200d40354a938cbe054a541c1e502a529ee01a8e22943b096c50e4a6d94da2a0c53d819f036e33da541ca6d037e06a467b4a7b92f606ac5354a6d94da29ec0cd81b319ed29ee54e819d134529b653d8a6f034e25fa4beca8312fa067c0db898a92fb25f40d58a6c95072a0c4d7819d155126664cc8a8b152606fc4c149999e2a26640d489909e2b06ac0d38ab49e1714342364f098336283a515c85f047a213a11dcf0b047508261068209145523fe5a9836484772174784823b11fd399e18e8e671c7d3c4e19f8f1189ea197c0aa423b847620da787c33f1aad3c3636284f69e173c2c422824710613c2e11e8241105d3c2611d884a9e0f004c00380f082af040c0ab4f05974a04f2771cd450d032dec69d42118b2e09641a3823f1dc6070c38386610d02189c0a982a5042136be2318dae9e072dec30d4235846a161a780c10b031e0b1a77fcc33199e051a77ec0db029d36ce2718db288ff138c0a6419780b2065a0c0c47f030214d42114efb811a035c0a34e79809639e40534ef98012001c0534e479d62391a77bc03500cd3bd60cd8a149ddf139406b8eee8d471a8c66b4ef382060aa2778c10d009604ea6f9c3351be503962718335011a0392745c19f13591a5e1a38e8a86030d5418041d5863e075413a826b0d2d1a2634481c10cfa077a777c08f02913bb634d8eeb964a3ab2774c31d0c353b9e2f7846909493b9613f86f49dc7070c18f83048c3b0c8c30e4ee1966e34ea137c67b060a09bc0ef4edf96fe150a76ec5c90bc93b6e1678de09d732cc475b4b559d722d5276bc4e108563b5c2144ed98be62d1a316c5f50c593b5e1c6845a842f093c1a8832d042d3b561a68de29da7098c1614b2986aa2ca213ec25904f92e0e1aa8b82963f0d0458f45dd891612342ee839e9683144428b85a084ff2cbc5928b40818b175c26880c504fd09ee169827a9d872d545a580bd1d853b4618b86a69d9f0c8c69d4ecd81922df468f4ecb85ba29d45c34ec984c20b12763cb2f164a3a7c6a0809b0b2208da71ec3571c793b165928d449d87174459c4ec18306026c1164277865209da154c34705511a5e34b87010c2d3afe297817e9d7b08645d94301965e2c9466683111681085e0e387030e0e19845a04213842e0c041094ebb8bf2043c62b8189095509de32b8b3716aa09dc5a54eb984f22d2a064c32109a603240a04d0389b203246814eb786760d82381c32909b2195c59b870296830d345a04dc7868a371a381cd930e06186a75ac65702813ace0218c968cb31964343827a9d63002c00980669cbb39745204eaf87060df4244403b807600e41474e6b9cd61a6a756c34119e9374e2ce8dd29d57147c0b74ea9800e03aa753c293007e0a4202ac23300aa08ba752c011000e026204ac01b001e0252751c34d02a5) (ReplayFast.packedGroup 6 0x233c08188d2832306442d0477585ba29423adc0431926328464b475382d6078239ac9eb12d6048c4eb4729801e14d46b547198016310a2e3c5c71da517ee00785fb1ba514560d289688a1f35145938be88a0f0b9c65244ed862e3432007c9b709da003c39a44ed884a1c643ad44378bce2d7a212c34109960c7420484f317ae1b3c59b85af0c3510261a084cb16c1101e4e586ce87ff0c5c16e8360870713245ea437f89962f521bec44b012b1654794401b8636109200bc09b0129003e00784090ea6143c00b801b0896029c207872914d60d247b8401f869e007a104c2e5178d02a61a58bd8812b0824107400f87fe10243a9800f0eea025421f8f72803f0b94655400f81520d44203809508120e0c1be87530e321fdc272832f087e141c00f8017001e052c07782f302fa019c28a8c350c1618143f284ec8153006c00b80a90a1e0dfc21b46d18da229dc53e81b913011b4636889a5035e2ada368cf57035a266a203c40908b202521bec4e3080e005c1c1800f00ce0254204837f06fa0fa422d443794be10dc52644ed86fe007c00b8115095613b22c5c6d10b1606b40d881991539162e6ae819b1cbd14567b9878c87032cdc7c440958b160e043fb80948703162c28a850707020df425b858908451906320861a8f5f0cbc641458b8a2a141c2c58a730f5e295a539c40908961d4a3f7c7ef0b0d29ae0528728931b06bc0cc81b1131925ee5358a73034625ea6aeca8b033e2ad2175c2eb16ed33466f08f3499333c0c6a04c07867e3d2a5f1c2fb1a752e4617d861a96fb0c940ec81428a1f14542878b7d0b41191e1278646812b1454283837d012a16242134b8b865e0dca5bec4090e321d4a4eac12913a92d8618e8be295270b3c18b8a719d72371a528cf351662359232fc65f1e69259622589648e4b132c7a8465f8cbe367238cc44b0e3218c439a4719863a0ffc7b98b9f0e321c9458c8f7a9497132c18e8be494173b8434e49fd889e3d4a4b2c9651e69271e07c8a8292e73e147c149658cbe13c23fbc4e516c11fa622283f119a11f962878507002e003c12d8bc719320a423edc5e11b811f2e0b5824714e51036222840c8efb0cac3be440b9a7615ec37e86af08151f1612d83571b3d1ea61e089728c770c8c31d8d1e8f3f125c50546778cee05023bec25b05ca0a4a3b8c31d1c8514662218be688572e4427b43838856102428c87e909961dc41be838307fe1df46a887e51a3e1bfc3628b170fd1146628c83ff0e311466283800f0ee209a40bf82f70a320df41c18d510bca1e6e5308a3f04ea285a3bcc4cb0eef1b3458b4771936e112c52983ff08121c6422c8c8516323dcc3d4449192ca3da2215c491063a10241c0837d0ee21f2c26583ff0eee13cc3678b370c3615dc7bb857d0f8a1ea4272809308551dc63cd831d07fe1de43ed87708f370c7424887790f3e132c1be83831aa21fdc3cd89c58c82347a3fbc2db049a0d923cfc4090f961e7c3edc2db1ac91de6248840906fa0e0c34e8b370ef21e1c3e58d511a3e1fda3c3c6a10d8a36723bcc6a10d8a0ffc2048d9d0f0d12461ff840909221e1c2658be109220ffc3b8831d0ef20b5475b449185ea124400f801701b226dc3ed85d119de096c6c447db8996190471f477985ea0ffc3bc87db1e4627141268770938b096c204800f066603646778e8d0ba22d643a98dab0e511f6e1ff871904b6143c2838017001e0ccc06c828f19321d6c3eac3571c911de618e83ff0812141c00787db0ef2132c06c84f30d9e2cdc71f85d114e205f46f98f770fa926de20487528feb2f8475b449189220d6c20486368fe7125c50147f1849e2e2a3f7cb190b111ebe2bd857d0f5d1e064fe8abe8e8b139c253473f85e2303a323c351180d10de21b89c6892313ac3f84471948e29341e08970885f0d14549440987fe145428387ef0812137426f85870f0215ec2228a5688131fbc7168a530a2a143c2d0842f0a2a143c2d0837f14a210cc20489c4885f10c421789c90813005c00d80a6880f182c757440589f6130a1ffc37d148e0ffc2028407077e296a203c37f149910161dd850f0a0e15aa201c7ed1cad0c160ae815f0609100626c840917990ffe248875308020ffc27d8a5287ff003c09f801b0806101404b84010e8a1fd439f8d5d09b2101c1ff8bcd0dea1bfc3238e5708e21afa3a2c7f30e891fd61c08383098613e44dd47f39ec212443a947f186fe0e0c6b144918802136427a87f1092235741be86cf0cae2cdc7c68e571b262d2c5e680bd010217442bb8e9d0e891fc66ae87f10d9e195c59b8d93080e2f323f8c40109b213d2248c40109b213d46ae837d0d9e3e3424887f48fdf13e427d8b60880b114c202442586820d82202c4dd0849100621f844b0802109426e8752880304fc28a8507001e006c2c380970e7e10041be87ef080a292a3f7c37d136d124632b8b371b9a395a201cf8f09221fba200c4030802264a3f6cb7d179912461be8a470fe21b3c32b8b370922364c5e684e10fd91fc63f986c90fe13e3e3f987f109b20df45238bff1f1b195c59b8e5708e62d2a3f9c5150a1e18bc3f985a10b2a297a7b0c37d0706136c7b0848b1f17174405e8e129ec30df41c18f609c5b13a45b0449186fa0e0c32b8b371cae2d2c05e85d1092135761be8a46884b0e041be8d5d084a15dc565c0811327)))) (q (q (ReplayFast.packedGroup 6 0x1d2406182cd058600341838163002a00740b3876b05ae091c3ee42c381860b341ad87490e2a0b0c19f851b89b23d2428d851085871c540618341059a0d6c3a48015003a0b0c08f8137059a1444183816302ca02f472b8655164a369c7638d450f7514460b3816105223e2c14742c38682136418d816302ce30fc16183070bce188a161c16302ce058416140c38a22030a28dc3310f6d14461ad874905ea28fa161c2c7058603d41838153051e198405e8eb481870d6c3a4851102c6005400e851b02ce030c2ff82e9001a0c1c123c1170581030e1ad87490f461c54123833106b6030c3a44297868218a2061c16702c20cfc31487fb0fba1dac07d8c4b017a030c14b85e10ff1091e1ad87490f461c5418d8769067e1e943b587b7048e1e823d2c3610d362c9466b8a510ec5091e1238cd08c530c6c0b3816109b20d4c6f886288ed30d6c3a487a30e2a0c6c3eb87fb1daa1da23d1c16305d2340c163478f85ae378a3b9c5771dd1031612c80c48b47132c71f43539cca0d82152c31b14ea3982108ce9f1d2635020f4c0bd1e9d075e2658e6682b305643d1824b0f79056611f82450f59045608a81d7060e08440b3816105e60a441a881630c16162c4f0823f0f1d04560eb834f04220c1c0b3816105e60a44147811506a6058c3008158822b02f42e882f3002a007408a85a301b2182c7098a6c82b31dcc0f4815913f507a615281e915151dce55d81e91401168e00a801d025604521a9c1d7069e1eac1a887bb06a61f7428b85110a12168c2be8589159d0db6193857d08a22e7a108c7230a2e14242c4851103ae305c108835106a60db43e687b90afa2b3a1b6c1d706a20d3c1a9833906da0c9c3ee87c104b23e240e18c0086db145c28485890a22075c60b8351069e0db42be8acf0f750db66968f8884231dd40eb8351069e0d4c3da87ff0fb21efc10887c883af075c0b2816706da0c4a0ebc1d706e60c54195832f13be1e944f0877302c6059c0b086350c6218143da87b705861eac1a384d914221c1c36786250b5a13d24f0c16302c227da4efc57d03af2dbc4ef81d6932325ec4c8819d1515277e28b850913be343428b850902c606642c48a2893bf058428b85090b12286a3f6c9e113d209d44ef41d78f160cbc18a876f0fda136428b850902c2075c0a14d0d8b1228d2682c16502ce0cb41894795859e096415447758c6a1d2639887950e921cac3888b530e811d26395831d0f2a18bc388875705ba35943ba869b0e92139c6d74d03802a007408b440b870e102a674c4dd19d13406308897c9423195c59b827716aa2842603c5170a122c6419a85871e491e563ca86350e612ca62248d4e8f2b340419f831d1aca0d8c3ca824d0f211e5611c835b02c60b6c31787a10f2a301c122878b16521e3a680c69b165e2c9468082cd067e058c0b3872b059e1cb40a980f505820b1c1ab85e716f21d5a680c69d166e195c34d8b2f063a05846808a110e56347c5aa862f0e821c543ab80db1b923a8a680c31d05de1a7459b869b165e1cac3968dc70e92340438a860d1a3e30dc3a04d01966e195c064874109b63b0a59cc4db08c635e459c4ca1862e1dd263fc2591a052d4e19f8d1f16a60ffa630c24d0d4d2a065268a63092e27c24fac9f5150130360878c568a8b0fc42a24bc78cce2d763868cf494db058c0b08a6d0edd2d161ea84a481d713ac76c400d801a00740b3816105220a3c2f080ea943f0cfc70e8c0683b3287c51041d78b12076450d81d7146907660ed81d9141d28860b18161142228840cc8a2c943f058c0b08f09143d19de1aa81c704660cd4189826104c619dc043808d00412a562be857b109d28e613f86cc93ef162c3c540978022001c04b469f8d3e054a4f6c25b184d276612d82e705252716268863c8f3725ac68f40f38bce03ca3c6c31d1a0a0d8a394c4c7138919de0e3822d16d61ca40fd465185ea04da314c31b0cee006a2fdc657166e3b0a2d2c0bd0cae395a2b7cb2f16250e261a0818b862e136476540478cae2cdc72b8b5d0c31009e013819d008e2d140c5426589d2169a0f4c2a1053a2a520acca01053e27da01cc54b0ade16842a585290ade161c6308d6d03ee07d40f48c0d0c22182c63f83db077635dc32886310c520c4c5b782530a3a17ec1118bc704ca17347738039071212ec270807f02b10e261dd848909860fdc0acc3e31c8e074c1fe8b1900e200b42d2852707121aac31f879b02b116964ec89ed147209cc3c643e380ca018c01040398a9614a41f186ef18fe0f6c2a585290ade16942d0835909d618c4773825517ae07d45b7400f80ee00e40074c978a160ba412d850d0a022a72641c29519263a7263fc54b0e0931ce02b83b28b9315bc2aa851c88fb172423e85e498870c741268db8986b131c27940059cae00146c94b3b88c2126a102c4e70409003e0078b3a9827003c78249a3801e268a604c00f1e392fa60078df897b3003c7444bd7801e374a0b8c00f02e12f1e0078df6974b003c63f4b61801e38025afc00f1ad52c9e0078d00953b003c6dd45f7801e17da539c00f174929ae0078c7293d7003c60949d7801e302228ec00f0a390086007802093972ee428583fa936f0ba45e34641899619024cdc4d11e81260601b839c92d73b1437a4969859e3ada469ccd3094d1fde16b8ed48fcb1544564478d824a) (ReplayFast.packedGroup 6 0xdec1bc84d906521afc31e86550d361bd43308e5714d22e1c30c8beb017a174423b84b501f204946b287e31e9e1f9a25acea302a60cfc3f54477817a11dc75187cf0efa1f7a23bc37506ee048c23aca47149a0f544b843d189aa15ec3c6435f89ba2eb209fc71306be04fc1e884b50a8a352c3a184df06ea0dec1bc84d10d861ae423b8475017a175c0a587c7066a30e431787a7087e353c3e7454586f60de43c189c50e0e3ab43178788896b12d431a877a896b137c25a8c390e9112d621f87430c5e0dec1bc89c50e0e1acc68d86330fd50f461bd83d10c2a10fc22987410ef61f842bd873b18a202042a243d186f60de41e8878517521ecc2be873b1aa504fe1af813f09b20dec1bc84b50c92310c38f413f827e1d22360c5910dd904fe09f832909b20dec1bc8c3909ba18d43f08d0f1a7504fe09f843f08a61b0439947498c6a1f9a3a0cdb10d831b0426c84d50efd1b061bd83790d821914319c37706f210e431985950eb118561bd83790e8236c43198c3b0f0a1ff426c86148e8330ec3f346958af62f321e8c37506ee293452383d118750d7e1af837b06f218bc3b686950c291cc63868d1a8d2b1db41ba837709b21354268875d0eca1d9c2298c2d071a165425f8ae115d6364464f435f8e760d7a30ac34d0d2a2d721afc37b06ee0de425a86c30d2a192435c86430dfe126c24c80f50206179c1ba837b0c6a0d7c09d81370e6202f430984770ba218545a58e3f0af61d043f1435f859a0bd417787970f861f441268323067e0d7a39dc4d509a21cea3a0c7410efe36c43f04741985a0e3431a84bd1aa21dea39dc375148e1d0c1c6873c8e6301941ba837707c23224570472d8656302a0f5c1eb01311cae208848517891c9e1bc837b0c791c8e2708e13169602f437f8e4b18d91c7651f82a113e11ba620d8f1488570c647a3411b885636a2036c11b00d911fe01080e901de021c23f46b7838e08da33bc30d16e517de1268e2a8b7f111475685950b7d003e13c86e902dd0036006800e87c700341f145c9801a172228ec00d0ced145e0068c968a2700346094509801a1ada1b4c00d0e4d08360068bd682e300340b841b7801a1da20d7c00d0bed059e0068a7282cb00345934163801a1472010c021001b00341b4816282c306840d68976822b137c61c400d86d205940b0800d0f3a132c0b381150f31059e19f831d06d205847a4878b041a301c50783630ede059c34e400d86d2145c28481b70f320034603878b035e16246ed41b786d205940b08115822a06dc1968c0703fa02043b78577132506de1b4816502c2315408a419d8a2606dc556819d136506de0db819f131d0bfe2258599014a0bfc789471597d62cc45874711862e1d220b3cb370cae2d6c72b876316961e2c05e87910ba2059a372c57b16c516061938d250b02338a311c57d0dc90da61b4862306e21cc2311c369059a08e419f831d06be1a743508b370d8a188c38a800d09b22c5c3a74623863a34ec39d8b190e4615f47c48ee90e9e13443a08cdb0ee90da638e83690e620c7411c816104aa188c19a83310e2a1cac16d8a111c15188e1b482530e622dbc18e835506b21cb431187570fee0034388877486d30dbc1b48b6e8e23352c38847cd965e2c947518d0b16f11f2609389708577316479842b585760ad418947c580ba326a3e0c53b050d1efe01b83d51d311ef62f8826305891eee26a83f10969046e005800702351ee6193824b11fe186a030c0611abd1ede19f87ab16251ed60838a6a8f6325cc50a47ad9ec603223d5c31d0cc22cbc59b869b0d9a3ba41b185bb09e91c9e17487268f4b0bbc60647a3806635fa104c34f04111e8617487c48ed7149c7b3430f861e2d82137c5831ba1076e18f826e83ab076c0ea476986aa2a723b1c32116a91c9e1aa8bd88d6f0ccc4d145cf84c6173a342c3010d3510ee06d8df285ff0cf4258843b0d0a1adc17f8dca8c532a3464987da841f3814366420d841a083c28b850904720cb4792816502c207ec3b1823902ca058419681fb01023c942bb89930e29083e1078629048a1c9a314c20f0f7a090c3cc420f841e1cc4314820c8ec7024c2c3476186b20c4a107c24d0e39083611c81150f5a09343c5420b9d3e08346a041d984b23bca00bc017041e272410589c0835f092c3c540278a4a009a0b1c1af02c605843088bfa835f058c0b08a2103b206b40d08a0c833325ec0cc81af13091d2619f8edb1b8d16a612285a91a8918a61a88d048c4708e41b4874f0e6216962258a4a8a3702942cc844513a10b0e09784a8852f0bbc75d428592fa0566308849081870cc4147401d85aa0d8200ac33f0d3d003638a801505860d6c3a4800d060e0cc41ad87490c5e056419f801c802b0b0c00a87150c1a18bc1ad874905d2030a0f4c5d103d1030e26c82cd02ca058406182850fba1e84288824d06761edc3c6899d066215dc71b4285859a0d0414b801b054a0cc4142869d1e9e2cdc5ad87b0818713643b1876b06760a5c19880c28a232d6c12588fe85870d6c3a482f50e2a0d6c3a4862f067e0d6c28883070662056400ec161003a146a123c33f1e91059e0b3816118bd0056317801481873d243b04015802a0d6c3a480c3059a0b0c0068331060e1c540b0801d02b3058c0b2823902b22d04117401d89b2396479185d10d3a169414a401586b6)) (q (ReplayFast.packedGroup 6 0x1ea23efca4f079a25ba3d9ca4514920f1c4b6479d8be618da3b0c037008204d232dc7df01160082315cd87104e204406088708b93071c3b04523866a00842d180d7029d1176541833f0692217206ac0d51b1a117454b810f0f4a17240c7818888bb03543d980d51b1a17cc275833508ba38c42e481090b462c643bd89eb0e921e9c055835917a6167443982230b0e2daa290c5210f3a20ca290c2db05aa21a2284c99f1536068c55841cb8bca184a06acd8d01aa072c6c684eb0be6142422e41cb9b1a196c2778b1908b211740e580e30a462ebc1d5804d04c70f9c1f585690745072e05884eb066a2f143cc80ef0a422ebc2d18033075238f40e582630c55196e41484b9066a051c58c8f211b1a17cc07a84eb094a016c2d181110f6e196a315c62b1c4e2fca439c50110e522061bd889890e71414281826717e511762778b1908ba27f452940d581d617cc2758463094a016c2718e6f01ca0cd441480d508fd20a619a814a8b9317cc2758813095211ac414452385d221ca290c7a307cd142625485090a41072e1f685690fce172410681cb169d003e5828b0313ce2b9423985230b8a003a439c3570bfa0cd47288a1d1956072408981110041218e54b8ba70f49214e16788088cb7222443c8443085d142625588130756142432d483f9116347c43540578956204c02b88298b46196a3ffc7ff1b65204e25c8ca28fff33fc61b47fd914a1ca443b47fb8b0a160c0b147df8fbe00823fccebf1d660fa23f5c6010c0e0a4a1a5c34106963cea3f3c5670ad2058a234c46909511f8e4e584c28fc30e5c7aa47df93d62dc23eec0870e911f6608785068f9f0c5c4b44749821a1f3a2d1c0870e91129e08684a700a204d2290c335097211ac32d814b011a03ba001cb2516f22cbc58985a31dd209742e285211d42000a3ebc9571a3e24f20c2c185054d1f4e0108e310c0e1ee23e8c05109551f3e08480208f8f110c44f47c38212033409b47b39ca21eca3dcc02107c635323d9c0d903ca34fc0438021021a19423d3c08700fe12ec32d40c585a60312284c0870a111e7616788348f33004c00380ee8f2f114c1c683e68e930234010446788ce1d223c9c2e9194902a626480a88f232e04133478b863a09dc6b247898642050a3c2c4dd09f2130a3c1c04d023d07ee12781c7065a1fc40fd8535050e3acc2474097812e30523bfc5771c5d173626185cd08d91dee19a8efa8ef30bdc5bb477596f6347a39fc24f0e7d07b632b8b2283cf079c0f683128dc3182c14a45d981b204da27fc0d7011a3dd209fc5210bb21b8427f4005827e001231cc13f0c71000e09f800289ff04fc27f46d7827e1b5a30ec4d10bae18723b7c3e50ab22e723b6ccb517be1b4a3b4c4d9170d076e59b81db17f91d9e0408ed68ecb1c0c367475d84b633aa104c01f1e6608223abcb251c751d3e2eb8bf48e8f0c6463442ff86820c646a2823d16390a8e12282fe81cf039c3a782a30e8e20a43ab888d063a3ddc58c889a8e8f0a8c26581d30e8e1d5c4468759867e1eac58981550092132c58b809f04021b3a3abc63101cd0276024809d0403195c59b82008ea30d2422580a51ee10a8e07382a30e9f18bc453473b89963d22151c85304ff15f41938640842f136412340e79152039c2878862840304fc19484d91cae050c69d80af0052329a073c0e70402214c124883e840322a4073821704721cec43983230546071c1a8827f0dea34ec44d80930402332426588a68e771d0c1514217842e0a8e39d888c842f20a41a882390652085c429874b0546220417683008e97136432a86f516fa2f32073c8a901ce1d2c4468ed110e510ce1a6831706c61a6c5928625165e3a7c2198a4a8e971d2c31a88a68e970dfc454474981aa2e8a100c351038e093c100827f0aee39d2073c8a90e921d3c4538d4b1026039c4468f23063a1fdc34d888106aa096c3a58ccc81cf352c409874318ea214c07383270afa2284268861b0dea2cdc597873d17d622023a7c74911521d3c204888c8e9f1d0c42983271f123ddc37a8b3711362cbc39e84e511022d445f588128e9322a441487491a8e214a3a5c2e905e60bd4440888d0e2a204a3a4c83f0e86223418d8c608e87093c1798c0e8e830c1c666473d8cc21c1c5bc8ea30bce03d400f473b849a20fa39bc0f501d51cce2f08e868e6317843be469f8636040c34f43798216023a09fc379027d1c9e776842a811f022404780208e4715f43dc471f8996091a1bdc3231eed0de6265837b06f21afc3bc471784e628fa23ac2451c0d04fe3a88635027e1cca0f4cb370cae395c0f48b4a8733139c5a3416782ce00841cc848a86ef040c6e380ed81da126a09fc13f0e6e0ddc1bc862f0eb2112423a471385320ecc2808007073d1b0e02d8bb88d7300dc02880688d6b34ec77586f4893b091418e84450b321272359c4df066a2eac006814a8c67195c701461584b60b9c6a144b5871a1c8c2e88df51eb615dc5658bec88ef111466f44759d5a165435a43758b2a30f209fc635027e18bc23b87170c660c741bd837906ea271439384d50e8611d407c873d0c2a1d2a23ac33f0d3e0b5c17082dd09690dd619f86610d3a054c12e812706ea0ddc23a463388ee1dec3f5834d0a8a1c9c26a87e10c2a1f9c6cd86670e61185622981148a8b1c1c68d44b58f2635bc6de87d288ef) (q (ReplayFast.packedGroup 6 0xb5c3fa472d862e005228ec1770a3a054426480030f42132c07a865f0f6e2562381cf2d1d4a045a28ec4cb000613240a8851d0c62197e27986cd165e132479a88888a3b18c44ac894109960cfc5f083fe82ef18c40a8c4c900061cb44af81510cbe256a0a8c4c90e5a0544265888c82a3000c264872d12be132c27986cf166e3e24492832d099613cc36780f902ee054449c809b049e1c0c28e88fc8e5b132c2c7872c8cbb195432b865d164a1b3c3808d411c4213d23aec2e90eb91e4e16e831706b906161a181848ea7073435c474b816603ba264c0030992039a0c2c2d903091cb600180e68d4309243a944c9899213cc3678b3717c6271a2c7c34d138d05de1a489c680071cb4001880e82271a6c3a5858e80071cb4434831d0896000c43e82d71d6e3c3435040038006015c43488c90e5a044419f84cb063a044c16e8d7082273d2448b41118bf20d5419982e90706096c72a8793022631240b1811106d214e40bb80210522073414148cb867e1e3a464c8c910d321a4396888891931cb40c484cb063a112c5f2824d11d5062618d84cd067e13cc6b88189150521a61bf86310e5a227a35ec6bd1f11211618c8317108d1ff6124816b14ed1cb6227805709de11642c68ddc84232c945978ea3042203d471946b986aa302a221cbd5123d02a66f78020800702a4001837f0ea218c449c40a988862f9c0548057108902a600180a900ae18c47b98856880f2f544664189824a101a0bac18902e9088e4f582228d3f0d1434f406d825e01b2347c4e716710a2e19a886885070a2c14145d985e21762340c34f0e5917ee02b80e68a2f0f5435c447d80961a921c1c3550a2d0d4e29b847c85470ca42fd420f86360d4a08dc1b50d1d02560608c4a8007112c24a820f02360a8c26580030706132c04a4383899613d436a864904ba0b844814003919a0d047948f1309ea1b3436786d5165e2cdc32481530092000a151c11b041e24d41c1893682370a8c107811b0992143c4ad420f841e0cfc34084cb09ea1b3436786d5165e2cdc324815301ea1ff46d083ff1baa24c43d0892c8ffb132c27a86cf166e375446546818546083e265820f126a232427a86cd165e2fac4978f7706f60bec495815309ef03d43d0411b8692046a0f6c33103d9103e19e823d0b1d0fe6194868083f739542ef816283a30fe40e840d58c0e12aa04bc6070951015e06a84f70ef2035427b874301aa13dc127832d19ca1ff406a846309ee0d440e3832d00ae2ddc58c860d03f60ed404880b301d1015e3fe80d50c6213dc1a8824f038e0cb45bb86070c1a0c4c20781fb127a2f7402b80968ffb035427b874301aa13dc1a8824f038e18c426587fd14722c5a4b4c50f10b1255e052886683db2cdc0f6494f806e0e8a0f6ccf103d913de06a863109961d44323420f841e13da4a1c877019220b2323cbd510cd067e79c8a8f033e2b0a28ec24f0c8e063c28e493d80a62ec247fc127141122a625b8c02914f13ac71e48a194463bd451e488d91ca3d444a748699832168a3ecc5b314b11eb60e4807e8f4f00dc019848a8a1301340288cec834314244ca81b903411e765598ac503522a423c8c13d18ee0fa238ec3e50e3a0faa3c3ce5d0ee71dcc0d48e4c8ee728640cd8a268e3b00dc79b4633942a18cc0da819b154918ce56a819f1535047608e89708c2b140463345858c261414286856a8adf071c72d806b006a3912239c9db14c211cc52341a183422622207c351065a103c323856f17022dfc62489d68adf0d440e38e7d081e004c3c8445d93ca26ac0918a08888f262c0d089a08227063c0898c56844700842d1807e832f07243d34189831215447088c5282eb2e6c3028551032e12aa08dc0a51e21035611180d51042132c08d81c7088e0cc42778e550f5a18dc376859f041a2c5c3fd81750d9e18cc1014387928e25141c389428237088c22384ef0f3a18dc53184cb0896046c40682f50c2a21e42b780f50e39046e11180d51042132c08d888b01d603d422e43a987ca00dc1f5422384463632149c25b0bf20d5417487d919560a4c7538bee84470ea422383591c3213ac06a8e550dda17cc106822304b60ba471242238bbe298c277822305ea385c309888d0ee6116c296852906cb12e46e2422382ea298c0e383310ee616141018b21012208e4111865b0f16317470f82cd0f0e0d923b9c175099613bc22c844b09ea1b3c36a8657166e19243b981c70662080c59080810472087c793836514460a7c40f47df8482219a1d4cd8d0be613ac3d684471caa1f7c05583a901ea1f8626587b68753204c6ac84ab095237bc1d583a90cb61fec04883911c5d1f7e277844b10d1185630a86368f5b13bc22c844b14a5178e2f187e08f17118c252805b168d111e06a844709961e2c43588210f5a222c58b86cf0cae3cfc05e8e91111221ac1908f7688ab1f7c58b444781aa13bc265878b110e21ac410844709ea1b3c32b80c911163cfc05e8b3706421d8c30c85fb0ba2138424784550d96285244dc6390c9d1e2e22580d5099613d43668b2f16261b5432486cf0cae226c18b8d6505b61e2c40c489b81ea207418d8b151aca02f41668125026e2022446c4a9094a04345c948739e0e04e2434c45b14a51f7e36786d50c921e2a3d9c8a5105a3b3443b456f89ea10bc366856f10f11ea63d987df077e) (ReplayFast.packedGroup 6 0x1d0c2fd81cd09d620342658409101507360018269003e2d640018057023217ec075c0f913e1000e075800302ee132c406833f063a3d2446040038c62000c66d80eb0ce609a400f835105e605dc3d78967039a096c66686cd186a1a0a0e6c7330a3222f2001c0eb02ee18c400181d70f5d03ae0e680eb0412203466d833f0e76131c7a4880485470fd43f341cd841213bc0758a850546132c7a880d31ab60ccc134801f05f61ae40e68021031e1f5431b42fb899613cc36686cf165e2cdc7c4891d1e6a2462151c269003e03ac088872504fe2122104c0eb05460bec6ad831904d2007c1a882f30666096c3188c4906d21df435c8209039a179c6048c2701ea310440b431989962fdc2258f73085e22f217dc2a301d618c473784cb08963dcc27a88c70d9e2cdc7c48406854703ac15180e70996163c4e384f31ea20bec36686cf0d762cdc7c486190ba20c646b78848863303e418c86310efa24a421b8208863313c448d42a381d609a400f86310222132c7a8827f0885091e24d84351ac103ae07584cb05460c644598247115d0c6613f88bf0ebe1d62075c2a301d6132c18c827f11de25944784319899606247b7827f12421b242f08f510d9e2464174893081d70a8c265837f01d609fc47788f3063a0cfc3c787ab162613dc47640eb83123dbc13f892301d624820ebc32b06322314457896703ae22f218ccf890dea2cdc597873d17ee3a8a151c6310546132c13f8bd5118d0a8e19582a304fe0c6419288f30d92132c7a886cf0eba247a192c4cb0b1e23c41b680bd0e623d4448e431989960c942c7831911e50c964788f6f124d0a8e192837f11e6132c7b782a312510db626583290cb90c9672a8269003e0d44195837f064a096c1c1852b17490c962ef85e11d0e24bc1b680bd099a3d8c19245df9f121bd437f8b2f0d8a2fac61a89508a5717e412d82f30656177c2958bc90525101e20388c28ce705dc001867311c113ae19f834511a9020e00184eb010622d2492cc591592156c25549139622168247dc24d0492212a206c57b0819239678c8a308bdb2ed42f648df87460f9a46bc3c515e1176e2ed8ba4916f31241b4489b9412125c5774325864a13340a047e18ca61f8411845af958e226c2d785b3160d226e58585b91611216e41a8cd71085201e576849714091f861168b8116fe155418746698cd224922ffc5050a0217fa3d7c8e50a32231a3c6c9d512c51cee39d88c28e67235c4b388e48d0705dc6d688de8ce71464462466587fa2a5459b8bcd12690db6479836d11f5197632e8140854713841518bfe89d705dc470401f8ea2007a075c4eb0be603ac3998463125e1e2c2528baf0ce63df2227c57d064e22da10ac665165e1a0c34d821488472d6c100401f90b2007c265864683af1d7439e401f8c62363400f885d0bf6132c0eb44098f56371a0ebc33f150603d408187a110b501ce1a284cb09e62a0c6ab86cf01fe195c10080731b25007e00f81d70846219c11d840888470dfc49b41d78c521ebc19f831d099608ec52583630f1a075c21f844f0d3615dc2e8885f165e2c4c07a87a11e360bd42f984ab0c2635644098429084639fc71c47af84fe244a178c89b1ad1079e06c82f106560d3c12d87af03ce3202002c049000a05020f5c073040100ee01d807903d513c623080f9098e112c27886cd0d9e2cbc35d863d127a358200fc01f10b1101e2638bd4803f1f8400f84cb0c62101a00fc63109963d4426584f30d9a2cbc433834d1b323a8c2f380f5003e216a3f0c807042617ec07c87e110b9084e11d82511461061e0c382129283162c646899891833ddc460477f9b262f34040877e927b10d459d49399f12201249acf89103524c659b86570652364c72b861b010202f42bb8c8286333dbc4944083810623120eec319047a07720e4c1c916e124be2f08e80925b138415141ab863e0d240d5492b867e3342492c34919cd059e27081668cf339c40ef45f586ae17d41778479820e3b220dfc3230bae13440df846108f109ae19f8bc30d361a745978155013a054a11fc4d11a69075626c8f488357070c2be81ab04d6075411f42cb82a6055404f826d809208020dfc5d71bf506ae33c826d1852077a0d4c3090595069e0d581a7035206fc4c741a7955a069c4d941ab95b626940d58a9e922f2abc4d5426180820e7a08bc05b022d082e38386610415034613080d119f123f6735801a8d2f0d3408185eb183a1a5a15ec2ef057908fe11f8cbc91c7092447141cf839e2e12475c0bd0ca11a16342836083b70b9c0af41bd863a0b3c0ed81bc91c705ac53c48dd9de60bf4351c3410d45233e12c82cf1de51d5e18d8b6c84231d5c108462d86ae18b20afc25b1d35037606780dd004105760ae815f0d2523361948c988fd313543f4417382e60082464c1c3047a2cf245dce4f1a4911de1f8859508ed22de2cb8c98911b0c74771485390a622dc16d88ce8f77136c24640478652011a334c6690f7521a618581cd1bd1203e12588048feb16d453346b58aaa2e9c118451d900e091412188b8815f205431a880d015e238c28e87010c92310c45d40af8c5e1ad2002c0af00091ad640b86b510191ede2d18baa8d6b203c32fc31d0d690fe61fc8d1a8a3b375446e44c9867e0c743c741778992132c0bb865e8993132c0bb851d0992000c4a68959063a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c32b8f3f166e09dc3b18b4b0ba209c427b8a1682ef05dc1888049099613cc3668b2519ae207a0bbc31104fe012406e801f11ee132c27986cd0daa2c9432487cf0ef2101a072c2e701ca05dc26684f30d9e05cc59b86571abe24e20b9c17301b905de1738177099613cc3678b370313012449a417785da2ddc06e4061803e018440b415181ba132c175817709e61b3436786d5164a195c3248189064205446af87890192335c04088d904fe190413b857700361fc44a342eb8092132c27986cf0cae062479f862b01cb0394173c01f1b1906260248729104d05de024801f0f6505ce127832d0eca1b220a8c3110092133427986cf0cae18ac79f408382ee012418885fb0105039606e82eb04fd01261bf84cb0092007c0a884f316321b3c1c088568093007c024837f102d012607280dd04fe0c443bc8049084a21ac5ac896710f1039606e827f0ef20124188801f10ee2c645ac84cb110a040c3e3842e80930c44173804906820dec0c484cb01ca233c5ff8b3702e5039613f83350bb6021c07280db0312138c06e80d10886148c2f384f11b2e018c4fe437b8622233c1a0831701ba1ca4219887f04720bbc34282db10790b9e024827f06220b9c32e404984d2007c39488a503120122188c5fb04fd0b9e4b383350bb6036c43c82ef01a2168c278804f1b3a1f3436640dd8ea2132c06e4189887609fa06ec01f0c8d012600f889f06f621da00fcd9d003e012400180dd00e60d6470c80570bf61b5432486cd165e371c621883482e7375443e40dd803e012403983591c32000c02b863109962c5c21a85fa80af0cc4173875301ba096c6408e5302e5012602b8437062201242f08189103901260e98057086e0c44024881c886f10dc02b8628886f2c641888057063a3ddc437431180ae18c4435401f803e015e18884cb08aa015c2258a4b049a2062135c21704d50c4631884eb00ae18c433284e10646132c277882108962c5c5cf86cf0aee195c023878909821d9a02bc057086e09fc18884f5101e169227ac31705ba328400a873701cd10de1888b190896132c27a86d50c920c5c6b282db06f620ea02bc43700ae0c4419f84cb1e921ca4428443781ce0c44394843704fe328419f873a886f2c643948880862318c41888673163210da188c631062209fc21d84ea8ce705dc1bd88da89d70dec44443118c620c4458c872909d51996318865d8e52222a188c63104d20c443678b3706f61f5a32cc24b10a118a6039862388963dcc42345e184fe01cc40445df9d0621ca2edc4e31df9167e428816b107913de190826902d23acc7af84f68a5730cc66781488a33285c38b89da89ef196479f44b5820e31c21a5c4b308710126266804886870d2c49b8343129109ae122826a800b001434e4241862e090437b445b8af60b3c68340dd85ce0372228c4d11a11106618b851886930cfc1a441c9811607220a8c12102a105de090817685271064395411182220a4a13fc4f70a5636c413f8dad0cca1b3a13fc27f109e11442ed84cd0a56138413f884d096a0e3421f84f50d9e195c59b859e88a314ac2ed86c90d9e195c1dd84cd09c213bc228845b06522e7c6c980470aee020435845db89ee14ac6d8827f1035167e3bf804687c70f8c59f80208b3b2dfc117452b84fe214413f87290a5514e668e8d1e84fb0c7c0b5827c8a5701cc423451986763d1227bc4371b3a1c7c19f8073108e211436a864906c20b6c417427d85a209f21a4c34d069224da068c10701a113c6177810b027113ae13f8920898f0b6c3e54485859e29c223bc48501e1110e1778f0106aa11e4010443784fe212a207c4e109860fdc0b34383862e0e0a203c8f919ae23d21c1c2cf0d4508466428d3f1d4a3cb406c82f503ca07ec6c441dd864e188a0afc7410eb901ce1348073003d032e20780cb03b9053e1a38476800b195c597815502ba0012039c0030c52053c38f80730006053c0f2815f01ce132c19f8a83020621220f2c0d90666096c1aa88b713b1057e0a7871f029e0d6c001807301b207ec08884cb04aa215c1088776829f000c0398e2901b2053c31881fb01ce10dc1ac82f501b20ccc12d838313b214e42ed414f800601cc714814f03ca057c35e8311986a222a0f2c07301ce000c0af8923069a36644b38a830bce101c48c415f85ea03647ba8c851d4a3cb40af811f0bb1053e221800303ca01cc17a80d9066613ac12a84c71ab61394746814f061a0c44044808f0e92396c09c44eb800601cc08882f501b20ccc2778b511eea32141a885d9097212dc65d813d01ea0aec1888c47006208dc2c88c3d16fe112c22c817d085e228448544c78a322222221c00300e6044417a80d90666212c5a88f75190a0d442ec84b9096e32ec09e80f505760c4462382370b2230f442b443789e610d63668b2f1b8e21e2204c0f511d5101e07a850682871f9c309407384fe206c13f84cb00e6012619f832909e63c3c54186cf0092195c18281eb028501ce194827f099613cc3678657166e050430c80bd0ba21c8442580730efa21221b6c435093507ee17a8e550be61bb42cf859d041a07ec74a861286d317ac58d432598b206542a883ea81bb096c729875301b90c660298e8e85f734fc6428f2d1d4a047a104c2551cf9075e30985ff074507364ad8cd71289000e0018269003e2d64134801f0006) (ReplayFast.packedGroup 6 0x72a0c4c03b027a04ec0668341092a02e408f85910631060e024862f001a014c01d84df10d20604041810b910a229442b82cf06761d3a041c8910106042a0c0c36718a2144c1838ea518420822085ccd710f1014e024800d0c5e137c01d833502ca2ea40a580bd00a6013c0258143067e051405c8591046208e40c040b9836e1892029c0491752014c3b68bab0102059401d800d0c5e04ec02d8143067e02e411c81810e2211c44a540b981ea0c642c88c3d021602e20a1c049001a18bc0a1410b912e110444f40b9862e225c44f840b1149020e3838b3700ff3b3c3eb405380921dec5d48165001a18bc24a80630276016c05c810b0ad2237c24a80490c5e00345d4877b02ca018c09d805b00760cd402c87f900fe08e402984df029602f45d58013038e13e40418339028605140c0c38302e721fc290863a828b221429084511149050e00f88908217075c1f440b98c161e42041c237139a2e0403d8b7f04ce3b746248142803f21e400f883680ff071c0fe8edf06310156491895b0af61ff2006c03b009205cc0068c5105de036c09b80f50106137c5d4886906aa095402a85911879003602482ef09be00ec24a807f16323bbc0a2825503022f74711813d0276042c0068bbb0172344a0c0c2ef0c5e06240c881ab0616331a0a2c04900fe3bbc58c817305de137c1af8453030612fc0c08089173234545c48145037b0d0475681b78e0e1c3c59b86491a3e13b441e414584aa212c41b859511c501fe0b9804905de18bc26f803b00fe05142c688690a5609540c88ef91c462a540f386d1105e15fc41d419185de0d540c4822d04662e045bf8cd50bca184c15f81370276035c035414580fe05cc02482ef00760d5419a81c702ca063c0858f010276179c2b7804b047208dc2c886210e0e1c3c59b8649107e0c5c734407f82e60124177803b06aa18bc26f8495037a21a40a286d3198e035c0668309062a0f8c295825500fe17b4177809b07c6163454a81e70682064427e84bd042609040db85690c26179c6908707166e347c30d84d5113106de1778355036e0e8c0e883e7045204ac16042418be2173a109c60b0e39064621f864a80ff0d5403f822d046615cc0c841458092137c01d82ef037a21a40b983550c5e12547968ea5182a14ac12a80550fc216445c0807b16fe11b42f284c309f200ec1aa8255045a163424a8a9503ce0d043128707166e084c0a282b7056a27d468f859e842704f43f686ef04f209cc56f41e784aa20dc3fe884a837b05945d5877b010e004c1f140b989f21e1405c85cb0b0a11b20d5ceef011e01ac066813c83130d540c78c4f1ca5060e777835f07c612f406684b482e701240b984df05de18bc29582551122215c263884282e70bbc01d83550c5e125419a816517562c643bd80870026063c0858f0107c604ec3028ce108ae15bc0f78f870f0e2442024c00310ea00ec02483511b62060c17b81731715060e01d8779009105ce11c8003065e228c420885502d60c7c2eb84d11a3e15f433c86fb0dfa0c0c343867d050234c40f0404982e601cc001888306760b3c12c8323007605dc44e84e50092040c455835916322154125857d17ea10ac31d81bd0ba21a6c45181c1165e1a2c06d8157054e123c246809b03060e5c232820d046d05de001833b007613542bd8dd51a0e1bd411c824b165e2c94345885519ae071c45583590206055c76082a682e701cc0b9800300762c6442a81770ba2175c45180db091e0ed41cb84bd08ca18dc106862c82ef000c19f8bf505b621020b9c073000622746ea833f0e021924276884080e7000c44740498006233c441403b809200ec6a58859007618d4039803b1a960124435831d014a2324423803b1a96012458c8ee310dd01ce01d862f0092352c43b403b8006219401d80730c62000c441896711550546727861880e7000c024803b01ca12544478883020601cc42a823d00062154128857d190a0bec2c689fe80e7000c0818333163222741b388a308c219a201dc049007603940f381da80770124072833301b235bc4ec85d10076000c44788ab11460c74039403b86660364177825b1902287469f8c8500750396001887481bb0c1c6f340d19a3e228a030c003067a0c8c44e8883048a135422d404980c201245d4835b0425020e06d86d305de020a030c0d100c2219c29c886080c30374068804906460394452806116320bfc42840e59a3e1bd45928049067e0d6c072823b0c7635140d5885681cb118426f8335029602f44cd40dd8006034445188650f3622aa068c003009218bc4518865000618bc68f87010c920904420408381a20de409b40498106012431a885c8093020c31a804880c3229477188988093020c19180491dc60184444408380060c8c44788651b6218c445188ab0bae01ce2688cd91a89018658c823b04a202ac30f85a710ba16544e740498c5e224200fc2d103b1000e277801f009201cc00180dd0e7e18da024c049010601840b986228107020c072804980c2012440e40e5899a01841be886a8107018400f887680c30544072817700c2062426684f30d9a1b3c59286571abe09dc073892d010509de66b880a8313132c27986cf166e09dc2fd818884ef05440728061099613cc3668b2502ee012466b858f116101860a880e502ee0184024801f105905de0bb84cd0d92)) (q (ReplayFast.packedGroup 6 0x93c0a18327037e04340608239034e18c407281ab01ba05ac08581c10dea1bf4592867d1a52077a0e0c04916b636c408f41bf821a059c16882d901ca042c3188a8d01ba051c1a38d18834f0d44195825b116e0a420bdc133018204a41278143021a05ec072816b14fa06dc31880dd176e165453f417b865604cc06081290c6203740bd816704b61a0414886011d7905ee127814302f634bc08f417b849e050c1938cdb02f308fc0a34133849e04ca060c24f0286043417980e505da0bdc0b380c502160c7c0b5811f01821a1c37d8b5a8253093c11c812906d604cc1a882f302860c9c0b4817902f63bfc072800b0a0a047c17682f704ce059c08583130d120302094c24f025204ce2be8142825306fc086824f191a333c6658d33034e3cf410c823906de04a415a8133021506fe0b4824f06a208e40a1857d064e06fc08f8cdb028e134430d86fd0cfa07840ef808103820a0c7ba41bf849e050c0b482390afa0c9c5e686f50dfa2c9433e81df03821a040b38d2b037b18c406e4087810e1d2432841b78a0234f20d5c0e505be04320cbc78d140506465db89128313241c4868ecd11d103160b380e5065e0314085801f06ce050c0a385d7031215f430e41898df61a1c13e810c818b059c07280c5028e138c1a2863101ba33d4383867b166e3b3c5c781510102024c0a1810d0afa1a82094c12906e228d2094ca4312ea04a44ee41878af60542060c259018209ea0c1c57b0805060653781a312fd05de18e8d06815f0f8401b83a08007000c057417380061d320b3c00311050596001886482a3000c44e41478006228a0a2c00312a5050e0018854823f000c415410d80062102085c0031029037600188aa8097012c6f540c78c4e1c2438586430c8a0d2c24c40bf89ce0d7a050c30f0465021626f8db480eb136418e8d67133a083c5b1869b0d3a174c2ea85790af619fc0ae86571cae02fc06382710d2601d4042864f0c72071436b80a1048a164c0c340db8d361a7459782ca81933ab473180c8800b0cfc26c831b1ace0054002869a807b003407380ad09ce137c61c843f0c5e007c01e80dd01120d7c43180da81bb02b426f800d01ce30e421f862f003e00f4273845701ba034406dcd4f0215034615e83d9152d02b6001800d01ce034444e808911461344777801f10aa21d4125857d1dd21bd43808b250c923ab420c88ab11060bbc3d285f510c6229c1f180ad1d2e0a5a068c003003e215400680e700061354125857f093a11140ee88ab0d822192044c0db186e118c1b38c511d22035c184808901a204bc6a481670c061f4206ec01f001a039c61b8c511b660e54209835281af3bbc09a8c6f01121d22068c4e301b6118c62887a70ffe1f0c09b810d011d033620e8cb480c3245c0308af907962b9a030c3cf1c1d0156001889480a7000c4478855047a219200fc03b0c6a00ec3bc8631163202ac00f403b801a039c58c877b00aa0034073833506ce00ec2f385f3000621d445588a30eea2de201dc00d01ce00ec029833506ce018405cc77b066a052c0a387dd1025018605e800310ea223c44182cf00c1020e3a480210f7212ac09d83af0209014e3bd83350bf2043c2218813010e053201dc00d01ce00ec2fc877b1632014c02ac4df1872059400880130fa6115a01dc0ab001a039c3bd8335032e1d246ac8813029600ec718805480c3000c43a888308a2228a02ac00d01ce218c58c84571872014e001887510ca018444740498006034443a401f8b4e116400f403b81ae0334111401f8006219428d889c801b00ec006801f0e7e076c24a82fb0bb1007e001801f001a00ec0f28d4b10aa220c02488ab1176321444e4049801a00ec108801f8006003406c8df300760bd40f28d4b111e2274441831d09aa040c00f88ab02a21744677884104ae0b54154401f800600346a5803b111e079444180d91be6227418e83330b92095c42082d502ed00360248635001a012400f8b19122a18bc4358877108e00f42be84491a361654436870719322cdc2688bfd10e217445cb401f80a6003400f80490c5e21dc437857f108d007e024800d17560204437857b003d014e006886a807b21dc6a78846803f21bc3f48dd4801b012431a800d009218bc26f801f163200f406d836718a20c5402a860d026e04f407a804d011e119c04181430f2a014a041c891090a221202ac3b5091e12f420e84fc807b012400f8b19001a18bc08f8055007901fe2688f4880ab01241a0862f0171014e4248b2910f500f6024862f001a007c58c811f10f2393c41f401f801a012426f803b00a6183400f886904aa015406d836718a2123c1838ea5007a308473e40558092137c00f852b001a18bc02a807f068202e203fc0490c5e0034041405584aa042c2c68055121d007e0068ba9003e01fa05cc1b719ae216c1268172803f06f400f407f8092137c19a814b017a2ea4006862f028a2242029c049001a18bc24a80530172060c3b6818100fe037405e8a950311037606e86d283130624167838308a219620c4c1bf10fd01fe2c6807f0dea2c9466b81cd070e15ec574418381b6314406ecea501b906060248053001a18bc08fc10b1121037636981371e5a047a05cc04909be00ec0298869001a18bc0c0808304aa060c1a0818900c602e42c88191046203741174191832a1f9428685010ab6) (q (ReplayFast.packedGroup 6 0x78e1e4805483af0f1c02a41c3878a01520e0c3c300a906f61e08054832f0efc02a418b877a0152065c3cf00a902b605680ca830f135420640738a9e01ca0c2c933068502be29680ae808f1364023417b85c20b7416b890482f3214c0eb88b882e7137c3698033169905ae317801a81cb0394569416988c61e2c5a38109081d059e2f7846882cb13740ff8f790851054641d8843105e15fc41b414789a2301423d41438b2a210a088cc1f187104362ae805d09ce0ee2085c5950b32219a07bc3b3198a04ec75440f3827a047400140d98e6a03640cb40cb95ba2b542da8ab4817302e4065818a81cb23fc4d5406180c20fb402a40dd889a0152056c0dd015a2ac206ec5bd0b662b5a06cc125024e2582065c5bd0fb103060608a3514ae16f453240c1818216dc2dc8a2e818328cc2dd8a54817328cc3fa8a54815b16c455c409d81b6310a043c3a700a901ce1eb8bce80bf017c02a40538bfe3852024c3eb03ca015200ec7a900a9006e00e801b00920ba405680530f421f541088059184a012400d801d1ade051c056810b05d20274029821101ce134419980731a2e174471f80870de9014e06e8049003600746b78147013a01cc12d833309a2014c2e88e3f0dea2c946a2816506aa22da029c0dd013a01cc05c81430682012400e82e904b6006c1998e73052205a4060816500a6070c06585810102107c0a840cb813a01cc06581428183012400e82e900360ccc6b781470ea604441aa8c0901ce27b40c7846101ea03cc4db40b98092006c00e8b1902a22d640b2809d111a01ca056c01d0092006c10981c0813b06f4024801d05ca143c04e408789a2118407c8b2f0d76091c35f401d803a021c073401d8092007400d86310be601cc056810b01b207ec0b280c102a2061c6ea86fd0cfa02e469f81e30285030602480ad0216321400d40ad82ce007431884c900e5021e0b3801b001a042c04386310039021e0b58072803b03740b38049003600741798cdb028e134404e844f1a8a050c384808716321a34085815101ee3b8c17e8185021902760b98048803b03740398eed00e6059c04e801d0ee2042a00ec31d02ce0d1c024801b01b237cc0a88d3b0e02192400e810c813b01cc0b38143013a042c00d80490382050c2be831d1cde05e204ec07305ae0d1c39340498092027403980e5003602b408582dd062e2c646b28dd702a101260a1809d00e6012406e834101ca006c056817b021501260a1809d00e6039400d80ad02160b7418b8ca11aca039c34e8b3700921cdc50f409d8036027419780e519ca030431880dd064607ac6a28ee31eba1c1c0a880810cf62c640a1857d1a4d07ae00d809d065e3394060896b0091070600d81ab801a039a02bce1900ad062e51785b1146d015602a86350316221a06dc33f03aa036a0c5c18b112e18bc02a401586820ffc34d8b2505ba32845bc81ab0029062e0c58839049a1d1c4268b191c82208a0c5c8390396224a04ac2d706820c740c58094835703d42f3839901cd057616c893a81b70cfc06d4145867e0c7459983630d361a74597815d0cae054c6c9810103d500ee6a5803a80db31140368483056201640a28115064a19340f28054828b006c03682b109ce077c15d411f90f2222c4108c7f10d501b632981450906047c1f5806d0562016407a82cd0232361417b86071cf6298c0e08a5f035616544a541c186ea25720d5c5eb127e1cb44aa41458906047c1f5806d01ea0b343178631028a0c7400a413f86b2348a08fc2b1025e0462036c48305620eec03681e4818b019c037805107c90276062801a810f006c27f801f001a036469f808701cd025610782a5163e06ac5b185c50ada17a409f401b812a006c08f863100e611d410b833f02ca027407281c100e902761ac821702860cfc1948e1900ae059c086824d05aa38342048014812b006c08f80dd012a027431b41c185b6043204ec16505ee03041a88b77181e0dcc0a1830b1dca070204ac09d01b9006e08f810b044608940a88329045e037404a807307121fdc072816702be08f400d4095812a0394179809d02e705940608c0e813b05cc26c844f0139025626c80950ed23d3407a80f70caa039c0b38b25069e0bb42fc82c5061233942cd80c0845f18c4111810b00e60ca426c8f490316050c0728331045e059411f814704a2039c6cd88cb0cc21d740b342519caa1bb423185e3041908fe152823d85c20432117c17304d5089608f822500e6072c08642258c620fe406e4223867e0d340de80728377118468d81bb0e0e1c244e2864306d90846199825b06ae28742fe88a717660b142ab82111c21084e06c810f0ca107d635a810483cb3c5c0f281f51351073e11681cf046106ee69b8d1a836306c41098a7703762a1a109c1b5035a2b320d8cab715b606c453e4211844a2eca04ec5971a8a30f4595809d0e0d08262b9842883eb0f0c4d741e7942a15d4745898883cb0f3c46b41cb863a072a0f0c1f50625077e25c8c9c83bb2a8c555849713f1076e56c87f315a1075e4298c3111a107461838e348247276c4b8812313e107361918c988397282c62141c5897631aa0dfc813187106ae1a08dce81df118c23580ee834f17ac063417b85ba1c9a0afc2e904b61a6c0af869c82d73cd416b8b2f0d360972099c6051ae904a62d889f281830594094813302f6) (ReplayFast.packedGroup 6 0x29200ec3e90039009e00d808d0036007c0ad8c23008a0a6c0e987a300f63afc3058605029a30445318a61144a285c4b88a4d0a8e009a0a6c01b0c161e8c23780b1003e074c66e811705a612445238a17005e2e3203dc01b06aa007c19a81c709be066430984870902031427c8b19029a1acc261807b046d06661aa82b90625056e00d8045066a007c1638c570c0a039c13f846f1632000c0b6828b00fa01bc0c6826d03de074c0cc8a4702b6285a0ccc3d507be03e450389bd0862282203ec07d12e105b65d5801a82b700bc29382110d5618fc0b6876b05be3972022c01b0c5e0d5400f8335038e137c0cc827f062602cc156846f05560e64073814d08fe06e4022860d0c220a6c0e982070366298c52381a302b506e60e381ef0b3a05fa0adc6111a02285c017852702da19ac3388b430d52056c108898b03f62aa20d9c0450536081c037826d00a207bc4fa822f14b608940ee8525005e15040ad86750421068e29f8a5a8333006c00f833504fe006c58c81990a66150c5c181f71755066600d81c7066a0ab41aa831305560e6400f8611033201bc22b87130091066600d83931d660cd40e3820303fa0a041cc80e7003e137c0cc86c71501066600d82390732039c00184fd054a0032046c08d175505863cb801a82bf0584507815f132105860cc81b902c1066e308898704f2111c0dc81a3037a2a620afc19b0366260a093cc5912f901f651f812713e101de03e80771731044e299894e80eb0cfc40c80751065036e11f8818814b02941408888814b029441287390226036c12e4113822621f416a883a82270b9c052882506360cfc10b886f05d2057c1b18239022607b45ac820b10bd044e052882506360cfc173821710de057c1b1823905d2213c515830102250296173821710de0c7400d8d4b00061fdc43e825b05d20b645978ccd1d3e0d5405242d9842e21bc00d8d4b00061a6c12e82e11075085e16c800302d6227c140888900360b6c427820f042e209216dc889069a006c0e9803b104a01d416d883a85b30b64173c16b113d0b66191801b050222245a980151131083e6a5803c800b0014107887705b6210a107c31b06b6085c42b83310eba210c34e8db916b20b62002c31d06c2083c002869d0bae21dc3ae8331042e215a002c01b114a0c741b0869b0d3a2cbc0f480e705ce074c79a807500090b9e2888856814b029442f401f9a96007a172cead0b2a170a0bdc50d053105760bd815c85b31f7c4484213849a084a16bc4dd0de50b4e4b88a47037a2932168cae3135606f4577427984f22afa165cb8901710a5e280829700222ee2161c4d10e450b0618b892a857f016c612811c854b3cd418e82a4857707ac60d42b1974e04b667089b5198a2a22079c4e701e6118c09680968553139c62c82bb0e890a9e3088060854b2cbc34d8db880a732346608053195d0a5e281839707f50a4617486e0820b13ec0828a5a850717e440942818c6a006a13fc1c706aa2d643a5427d88220aba13dc16b102d09e64cb81bd157909de1838c4c84e3203c406426d86aa071c72d426b91362bfa0aec17902ba2424169890682bb30c40ae42678c22012212cc1450062386a12bc46106ed06ee14180f082af3ac437c410389ce2f02076c4610206021c0768156834f021c0d340f389ce136c2318f4f091614dc306860101e62d140dd422f845e2bda062c0c500c109466498c791afa2e520ddc39f18c61e9c079405786aa015a023cde51cc100360dd886b0646006c006888b04a2139c07384e9112212dc25e85951a361c1c3858b370c8a011c4108b19109615f430d861709621744244838d010e07ac21c4047803613a44488d1b0e0e003444584b7097a011a0ddc00d111612f46d281bb10410946444801b09d222442ca844509d213e457e8b7f0a8637720ddc01b001a222c2748891069a139c07384b7097a36546d1880d017a03e4625400d803613a4448859509ce039c23781bb101a003441084d308c21cbc1288b370c7a0fcc5968c3d16b609b2128c01b09d2151444841bb8036139c07380f909d222440dd888a848f096434b424389560f640df422f8f3e2c320a2c2f7002f051400b8b75025e088e07381f58c0e2a020f1c3311b6d076654080e6832f065c52d4105948e078c529401785de04bc00d80d518b201440b581310d1e0bd4273814504460b341178cd31726041462d843f1ae60b0c28084ad08ae38bc5b38cf70aee005c0fa8239023e306c3d9401784a6005c5fd883083ab021c5264197949a065c52341458486088c0a280e7059a0754123889105de0bd443c81d910d5091e166831b048e210c0a18b1e848f0c6c19f82cd049a0d7434d8b2f1b8e0bbc18d86a7110907561668819104220b412688dd05de207a0a2c24301ce088c00d813109d20d7c0a288251032072e0e58820828b0d7c123833f04a220ec12681d50289094619f82cd0dc9091e1af88890d2a1bd42bd84d707e2111420083850d7e355422f8c7b1115090e00d812f09ce035404b83d903bd08fe41b88fd108508f626d85dc845f139c0ef88d3037d08964038ae08447006c09781310da600c4006822301ce02fc74c80d48447006c09886d3006200ec097800d1d4a039c03580d507b20452109c83704862172108c3bb071501562b1805483f70f3402a41eb889201520f2c3cb00a9)))) (q (q (ReplayFast.packedGroup 6 0x180436c82950f0e062429080da835f08941c6838f028a01341f0810700af07140b5828100ae075c006405782d60a040558c1506aa085c0ee80570b0606bc30985e50b8e2e041d880b883bb095416541d7806e196c12882550dde29040894099905202640fe41cf87ea0fdc0b183af004101ae23181a303661e9c284806a8383095435b8252837f202c40b8369101902d602080b5169a3caa0d0c6110275062e1d9829900263c2a0c2ca5b0382294a092c4d9065230f46a081251ec905de1aa81ce82cb0fd42d0414f849a0b920a3cac5132e075c55f412f8e322fe2090c97114b607ec523411b92e2075c526410f82361c4c23181b30346130c14b839f04c2001c087411b97a20e6c4c0839d0a02363c02440af85a202bc4d3818b13510026140825504a61534084845703aa039c102808300120b4a084c1eb14a500260e383dd0aa2152c3748f1f1966002400381d11bfd02be16881c303ca2b82041c02b074a06cc0a682250022118c3d3827f028e0812008c01100560e94057811a802302bc008812b00560e940cb860b08e618140978109010600d414a851910e102be0a28281130205340d98207082237bc066803705920e8468880af0242051c09b801100423bc4027816b16fe053c783801f04aa250441b820f105d053e6598f2f1bfa08dc129816504762b1a099c1330089051e0d98749094201da090c037024104ce107888b0bae15f40a34121815e0b243094111803e083c1678848808b082400f8847041e21aa015c121022200ac529803f0b6e2972015c1b30242044401581df008a04cc0e2803f04ca02942228a54808b048408881c5005600fc132814f18b6011452a414f83be06cc2528605032d0486015804d00a2018c08dc11b032d04460a28a3f028a0444019813700ca218c01a8121149a31642518c5b142e276c52d8273036a2fc43378691144a05dc531411180d60f64526402b836600ac0ee8509192900ae01b802b0a76082c088402b8f7e284c01587bf028a28ea015c0af0f7e00dc0908af1029e278c0958279140e077c1ef8c95019a0b2402789b915ee00ac551414f8f7e02bc5788037028a02f470d83df007e2bbc2db8af28263324c5ed808b0549047e57d85b10b5a2c1a08dc60509550046004801100d5044e4218747105d043e0d1823d00121f8a082c375143e224203bc14d16d101d622280a480db02943d9811f068201d412683d0807f081c0ee806d0552077c01f8061026204ac1418077020a0a2c3c34105822a081c0a6816b01df029442183f9103100ae015829d023501de103806d03ba0aa401f8061029a14d4077403f840e05342c6816b00da077c0e281b30c2218140df84a50256043c03b81f1007e07e43e28749014a1eb404d8105106a053c4214105888a068203bc605037e043c036812b040e05343088561050215dc052816b03be0a2c24888370b7e210a036c0770c1604140368145022505de14f82e2822705ac09b80f51b02077c145878706ea210a082c0770a6201b4103814d01df35dc2a180b880ef01dc0368145026e081c0a681dd022606cc0ef84a7052a03bc01a8613094635ea077c1b301dd01de03681b303be01dc077c60518b6129203bc1dd040e05340368113020a01b40a28137040e05340ee811307ca128c30980ef046901b609a813d021e01b415382f503ba081c5df814d1df214cc16684c50aee0454140816b0b0e150c2b880770472094c11b833902ee047a03bc231023e061403b8176854f0a9c09e42a980822efa03bc24d048a240c48083f911cd006e03b801a841f083c00d42a585ae006a00fc01f00350a6e202801a85170aa400d4105820a006a079c0f3003509fe7ac801a8487090c00d425184a2006a13cc745003508f611e801a8207040c00d410d821a006a05fc0bf003505ce0b9801a802b005400d416582ca006a136cb950035099663c801a84b71eec00d403b8076006a08ac115003506fe0df801a8223044400d41df83be006a0e2c1c500350216042801a83d307a400d423f99f6006a117c399003508961af801a842f33a400d4205840a006a108c2650035082e7bc801a8413352c00d42079872006a101ccc7003507f6369801a83db1b9c00d41dd9876006a0decc2b003506e65cc801a8367139c00d41a389b6006a0ccc4e900350656229801a832313f400d418f89f6006a0b6c4f90035056e26f801a829b137400d414b86362c7a09fc13f003502ce00d855709ba2d7c1048162804b00942da85bd161100964dd87d9154a2c0401289ac8163165413d405d89a6233202cc01b09ba152c0c840278036137c19a814b00b2017401380b10566006c00f8c2501ce194c54040b18036007c02c83350502071c058814d06aa02ca077c5290a62184a059c0b30b4605b2058c01b00ba007c02c8c25066a039c01381c70ca6076c2ad82b70329016658c801b003e000c00d801f0502009c0c782f9009e016403e405d80360cd426f814b0036009c00f80b1000e017402c80ef0e8902c600d87b7004e004c23580b102b606542fc801b09ce12a20adc01b09ce156c2ae84ae804f006c0ad80270502007c0a68a3e82f333f400d415d81f2039a0adc01b003e0a0401382f88097012c60a414d82ba05e206ec05118f9023652d85bd04d5009e00d833509be009c0a5407b906e3284419404581ba) (q (ReplayFast.packedGroup 6 0x5d41098e110f02039a01fc0a9002e02bc2968605061e32b401f80b7018611b400c801308862f2a05bc281015b00341268a3081530a041298255043e09ba035c02b002e024403580ae812300ac0ca801705a60654035c52d0ad615440ac402b802e00ac0358049083a0072035c02b0502005c018814501de00840268259032a0f94210842d00d628c4129825503e6196c05b8bbd0f0d01ae11c87b10b7606c2015c017005605143c3806b002e06541f2838f00560514059809114621ec405681ad0de102460358017032a0f941c7802b00c60ea4140808301ce051412982550432086c10e865b025a1bbc2ad8a5b036a076c05b81e1042d01ae00b802b01de051405c8196805701240ca801d083600ac4be80490502094c10f801d083616aa015c281028e07fc47d401780d6032c1c787bf0056024400b819501ba04b414080a881bb01ac015809101961efc2ae801712f9032e035802b032a07140dc409187a60a8c0dc402b80d6024400b802b0502032a054c0a904aa04aa065c255044a04345fd4091850201ac015801704aa0244054c10d0449024662d861102bd00ae03580910056153c3fd81028057024400b806b032a0e9405480510d4a051401586530b1607dc454822481530244084806a81231efc00b806b07a60534048808b082e02a4329897c815306cc1d580a8802f005c06e8f6b00d6032c3df8cb90a2904b60a681630ff63db206ec01700d6032c3df8cb9032a085c6c18514802f01ac0658017032a03741d68061028a3bda081c19501b503760358195014e05340b1853500ad029e0a680a6819706540a6854f07a614bc0b180a787ea2c446be826c802f0a040358195074a040c02883d5006a3bdc015865301ba0ee4280817d0196005c10982310036029a081c06b032a018465c838f072226646488c8f042d032e0f881ef037901ce0b1826f02f901ae0358073019633dc090406b80e62e9c0358b7512f901ae03980cb02060046037806b0021040e09e806080e7032c7a18073019632a406d40cb982204cc3df8ba712fa04dc20880cb041614ec021817d04de058c2ac81030502331463982390f7e2e9c129812d027e05b40738411055e04d409181be826f032c09b81810a76060e648821683031efc5d3897c82cb053410341378f7e2e9c6c181eb03cd032e3df8ba7026e106c06541378b5e04ce09985030aaa05ac2d041339726001c00989b503660e840e78bc0819706940658ac48257079c4bc898d0b7a0602057c3e7015d049e16e82c08197265c0658ac08213065403040f387c2042200bc06107ca0a041d2802b002e194c3ce40ef8256008206fc1650851025e0f1825480db0104010813b026a01b404b80550f82037c0738a5b0c12304454040df804204ec17781a1024e0352036c021027601b406f80ef017e03ca077c02102760bbc073861112fa31640fa40df82d6008409a80df02760bd4658828719e62dfc2d5406d804204ec17782f5059a04d414080ef02d6068406a80bf18b225f466781d3003e01b2077c02102760bd409a80e703563c1c3038a810772194c28082870509025e010813b0c220482020c16b050204dc0738041017e06240774041826e039c0c18457004204d405e813b03660a040d0809705ea048422f846b08c60e143b0804101e20cd4099882e8307008409d815b8366077c04b4137804204ec025c495059a0bbc17a80cc8043061403280211912181412181d880430614025808301ce06540108a528097012c0a28281034604dc0ad81ab0412007c2fc852b04aa24942c54137828a04dc05e8281014a060c0e541a382d603bc1408189803e0542025c1850486051409b8613196e039c540804b07b2194c03a81890c6620d453189ef054228f2025c3d9009506160c283a500562dd20c4c145058d061608484570106039c0c286051501061608484570106039c5408145026e042422b8083031e05b40cb8411098609f469c4143829a0642066c0e7106a210c4198143048d01060a68041019a1044101847681c303840d182f51b2a1f6c5a483df0321046e08d8a5a81c31f6c07082f50171025602f82e9106e1c6c40c8843012a20d2087c061021e01220b3c50d0d86059a09ec13d00e7061430882d3174e01cc2484185810601ba09ec19702420e94083c02b00dd036e0e28264819f152455040c3882a0e8a016c02d1d5502e609e80371c3501e60c28a4c80af22a40c84053822a06aa010c495087e0084025805700a6030c5404057892a012c140816b038a06e413283e5085a1b6c34c87e5019d012e03181c507b60f541dc80dd03720994280850b0b1207dc05c4021887e0894032814500c612540e2802107b60f5408683b90ede06e413285010a160b1c0258589020e196a010c43f00ca018c24a81ab050205ac0e280570256041c0d78021037209941f2801b00f2022c36d8d7d0d320a4419b82b5019f297c118810a80af08940a28063092a10fc5408a3f0c0a1dbc3008a5b071e0e3453080571d66285c13a81b51065015e5408605026e1254067805681870f8452d816b139a16c452f4053825605140d5804d02d60f541f0838f071a06bc3c180b717ba030c75980530312297c2d38b5704422392061c28102d6036c309818914be2e042d38e7b0bca0a3c061825504ed06262d88f81149d036e140816b0bce) (ReplayFast.packedGroup 6 0x66425e86051632182c2e78009005500960d98702804706cc38c812f05a63c7c08d401982da06cc00c812f12e2294c00ec1c3149900660d984bd003a330c5d18018803b058403a816d14a500660d984b70e32330c37c80190131004e0cc8817101a003e18e86a7049a200a001c0750026000c0ad8025001e007428b802d01cd0076009815b000e0f94062810d006a0a040738ded00f5003e00380750026056c13482e905e6039c016810d07aa01445ce876f018a3bdc35284930c1a18540118a15003a067c007402d8c0e09aa012c0750026000c0ad80610092117408687c101ce079c01282e9106a03ec4f740258006039c140807a8027004c177814505ea056c16680610332012462c8eb312fa0332009c013028a0bbc0248c5905ea0184759807503ce056c166816b0199004e1128006801f003c016851f0cda1b7c2b2853f0a822a9a003c0070025007604b82f8800f001c0a2801d006e01a402680d5044500763088007032d004e00386110235001e00e861100de048414082cd0c22005c009801d00de00c401283b7198a0a6422b83b319c2140420e80070742376417c81a9040500c61db803102f60022018c6cb12f900960378cc50532115c1d98501000e0e84021816d04fa048a00ec0170026039c0b5829908ae1434004804a8027005c30882cd0062004c17782f502d60a6400e850d00120332009c6110062018400b83b70072004c13d8281136a00fc2bb842103d620340128c1a807f07ac57d40138c2200c40308039007e14cc0a6823f002e331414c83b30a16004c0038281008e1fbc074809512e1011e0f5845c807f005c30889b5023e297a01cc611021e00c65ba80178c22181c018801705ea063c21f8281074a041c0b581b308ae00e40b48047024210446f7803f026a1d840784047803e20dc4218d4f105d005e0188607074a041c30882cd0072048422b818f05020e9408381b3002e10742088043007e06cc254822f016a048a021c27b11721d5c456403f8366127c14d40398366059c0048456806306cc0a18611074a041c087402b822620da00ec457021d006e00180091005002e005803102e5005e20e820303fa0ccc13e829280130a0400e80090bee0034112400982d6006c00b801d032a01240b082810012053440b8891114a0934170856700561b6c06f803904aa024c023882c807300740ca801b002e01240b58009102e0a0444882e1049a1844516402b8036005c00e819500921f9c0b58009102e0a0444882e102c2229413782c310ad00760048281003a158400d802b00be203413d81eb029d00ae0f6816b1362184405889a105c21654448401d802e002400d8281009210fc00e880d049a0154172827a803b015400d805f135d006e004801d003600ac75886f90dd6010c0a681910422039c01c8281197e147412989c2807303e452d812913dd00ae004801d002e181475880e70df22a0200ec1b3001200aa00dc0091cf2002400d806f0086013c00e803900ae109c01f825480af053434c80568073002400e801b00de010c1278351038a06e413280311cee14a401c8c8b065e19dc0db8ba4809f005c00d804f0012010c03783e50752322c1c787871aee060a027c009009e010c0b2404f80123ac437c80e7002e07d200dc04f006e005c004801b008601bc6458067031a0e3c118804d041a0594073805d00b21e0202ec23101ce023402cc1770aa5013e00b80090036010c1f2800900dd006e021801d0035010e0ca806e803b0f84037401b803a006c02182310fca15441aa80a0808711f413684bf00570894037401d8a52109c23e86a5009e08c42b481ec8037083402c4009802e006c0048195003a0f9405387e6803b00240ca80530036005c29d80431d66324c1c68331003a0724032812d00d60124077806317d21fac6498eb3066200ac2e48b57050201cc3ad8a310aee093444588911042165402e407384422ef42af406b803614ec649800900ca06542b3812c80cb006c29d8c91029a00240ca8281146209340068190803b00241c6801b19263acc021853b032a005c5ee80ab038e0074024806502622d94035822b0ace01ca035c05305ea06ec09c40658012065400d8c93003a005c024803f8ace1fea00ec14d0012065400d8bdd071a0a040418063085a2cd42368bbb085201dc6c180ac8013006c00b803f14f6019400e852f18ca15ac0cd8009003900fe00d803f00cb3acc0708cb2807f006c00b802b00ca00fc00e852f18ca15ac004823080cb005c00d81ed003a00fe01a814501de386a015c28104a6084c518401b802e00fc04180e703aa00fc015806b0fca013c643855101de0a040ca80650036022c12a87fb0cb60d9425a408b807e00ac03587e5009e321c00d8065032a15440c9835501de28c406181c70ff6072432d823306ca1ed2035c03f00560a040358a310426030c0e3808b032a0f8400d823104ee08b402c830d0b91006e00d8b34811707b45b3823080d700fc015801700d6065404580090e09022e0ca8b67032a07b4140825501de070412c81d080d703cc140825501b607dc0e2826c807f00ac00b8091015e14b4302806b072205840b585670fce184414280a9016e0c3c01f86db016608a4113808b018602e2045c0531b7e022c22185df0649030e14088fa817300ac03587e7050a02a451840b78502))) (q (ReplayFast.packedGroup 6 0x3475685950e1e19240038f23049a200c40c812504b9001e001800d1d5a1c3c3248f23049a0dd407a80408007006c000c00d06b600140038001001a000c6e188570496002440b87151ade2212000c0030012205c00688770002092c1228857004e219a000c001001a000c3c981270d36039c5978beb02a6221407a85f9168d001e001800d000e336c3a3800b004e042c01282dd12d1002e4228015108d001e66d80090016001a004c0890355001e000800d06b609c440282250afa0082001c00d003200240038003003a003c008881110121dd47564011801a0d6c08a803d002e01140098851017a04442288848801f0074006800f0106211475685950e8e2c7c383885110360b3432b8010803b0034005800f010600347568707166e00744138d1f1039007675687070cae165418d814b18c20b3441e801189a6050405e8e0906e9003e408880101922022005c01f004e32fc5964003800e003400480110006007c00740038012001c001880100160dd2001c00d063600342ca8375163e318407a82cd0006200a008c00d0e8e20143908b2d06ea082475680a3013e206c1008706800f004400e8007147d00962d48b1f062e2162008c0090032007400887c906e9007605f801880132294006835b000a002403f8856801300644528009003720b40068755013a210a004c01f102e00345a988771caa00244214019800208940068019114a039c00d801d0136021c12b88850562293200ec0e7010e11841ad800501da22140aa86610cc6195c32184990936179c07a80f9102e06ac2838942803702ac08585a712ae274a00cc001001a039c0a681eb010e3ab42ca870b0c8a10e41f780190b4e130c0c58af48033039c2ca81eb010e0034756870b0c8a10e41f984b1004a1c1c1ad800507fa006418d830506363ab4383865701461d1c1ba8f27028203f401482f08033039c2ca81eb010e0034756870b0c8a10e425983ef0e12190c1ad8005029a00ac00d81ab0032031c24d881f000e179c07a8355058a11e400e401b8b2a07ac0438ead0e16191421c84b30e12190c00c849b1016001c07a83550f7a006a015c0e7001a3ab438686671e6900960438ead0b2a1c2c322843c801b0a0400680e702d622443978375165a346c08080f9013e1c1c4068b370356108c410400d829a0094006828102d60014448802b0b2a10fc4318d1b0e0e00b458c884b0afa17041248836805b195c40688211b5207a4445402b8002050a006c281001900960ca8206801b0034011c16b11210036011828110f216541a3872f0c4a0dd4595870701ea03fc04f800d104234bc1004023850221e42ca880d068e1894386866717d5008615d827a803b00042e64019868e069a00bc08301ad004e0688862801b082414081ab0076014c00180d5002e065454a8021026a333c15e8c59034205ac0a8858d033900161a6833f112100061408013033200041a4895702aa0034085821510cd0006000833f00190006006801d0026006401181b30002066407384b7097a1b8c43b800515262212011c1b3000206ac0cc801301ce1ecc5ac88850d3e0b54421401d8026066442b810501ea01b40004019836600040d58199105a004e1a68bc700020d340a9800b81ea01b2001c021027500060d984b7097a006400080130006016c612860d0919000e00c80010016004c00e816d000e362c001401d836612dc25e8f7f0c1a1222009c00b000200640d984b7097a004c5ba8f7f07b21e9c06240138016000400c801303660afc0d9801d0c2605b46708d8b00ea039200ec0d9090e05b4030400b8002006400981b3096e12f42a78c5b1e860f4c1dc848900b6183c03e40018032004c0d98001137e1c64019801c8003002c00080230032004c0d98025023a03dc75483b91742159c30940258016004c0d980e71b0a03aa011c16d0366006404280d3022e004c07189bf00fa066425e86070c22097c0018009163200aa000c00b0032004c0d98001010a034c144811700fa2dd41ec805102e201d40ae89ee8003002c00c80130366000438c8d8517de055c08e40018002048c144807c800309a408681b316ea316c7bf83d90ede2e74531853d0c1a296c6178a3f051a39b43b98bdd0dde147c2b286df0dba19b45a1816f000200bc067400b8026008c0058071004a18346174025804600640d9805b0049002e0118013005a002c306811c80170064028800b00cd00b6011801903661e64012c3b90a1a14042f24023803206cc01180250f320ee463e83b30ace05b452f8a530b62296a012c019002606cc25b84bd105205e40a48309004a048c05d8b7518b63dfc1ec8051011e1dbc0018612804b004c0d980e7097a04640128241001201ea011c019021a004c0d980e700e2007438c805b198a0ee40ab85010ace05fc4be807a803b06cc25f8123185e2dd462d8f7f07b2014400186a504d900660b6801d0032004c0d980e700462a043038605185e0f941d4804914a601d425b80671d623aa45a68b191bbe09540604023803206cc0738a810c0a01e200ec0190366039c0b684bd1502294c300860500ea3a1403c401982da006400e860b0046012200ec1b3097a096c6618a5300ea3a1400e8970803300640d9871900262fbc0b6802304ce0472011c1b302ad00660d981570032008c0d9871902da098c02481b30232) (q (ReplayFast.packedGroup 2 0x1c43580050b2a0004052857b09aa0732003c003000a000405280071116133c2bd83f910420ccc1018081030e1ab43578b250dfa2e4467a40078006001400080a519b60fe4410400580060a04011400382d6000c000865f0149000e0018005049a210a002c00107a20292001c35b000900060b580030002) (ReplayFast.packedGroup 0 0x2810006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20536 : (runProg 6 (evenMask 217) (s20536,get4 s20536 0) p20536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h44 h56 h62 h64 h72 h79 h80 h84 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u128 := (R (R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80) u108 108)
  have good : Claims4 f s20536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4733 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1145,Z7341,Z1145,Z1145⟩,Z1936,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z247,(R (R Z4843 u8 8) u72 72),Z247,Z247⟩,⟨Z1332,(R (R Z7532 u44 44) u108 108),Z1332,Z1332⟩,Z2172,Z3538⟩,⟨⟨(R u15 Z530 15),(R Z5331 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 Z1474 29),Z7804,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2506 113),Z3879⟩,⟨⟨Z934,Z6801,Z934,Z934⟩,(R u113 (R u65 Z1704 65) 113),(R u62 Z2754 62),Z4156⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4757 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1183,(R (R Z7412 u16 16) u80 80),Z1183,Z1183⟩,Z1969,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u15 Z317 15),(R (R Z4883 u8 8) u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1370,(R (R Z7590 u44 44) u108 108),Z1370,Z1370⟩,Z2231,Z3618⟩,⟨⟨Z565,Z5457,Z565,Z565⟩,(R u29 Z1506 29),(R u49 Z2527 49),(R (R Z3989 u8 8) u72 72)⟩,⟨⟨Z994,(R (R Z6832 u44 44) u108 108),Z994,Z994⟩,Z1762,(R (R Z2834 u103 103) u120 120),(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1206,(R (R Z7438 u16 16) u80 80),Z1206,Z1206⟩,(R u39 Z2031 39),Z3331⟩,⟨⟨Z471,Z4957,Z471,Z471⟩,⟨Z1407,(R (R Z7660 u44 44) u108 108),Z1407,Z1407⟩,(R u109 Z2322 109),Z3735⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5619,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u29 Z1557 29),(R u49 Z2579 49),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z1042,(R (R Z7069 u16 16) u80 80),Z1042,Z1042⟩,Z1822,(R (R u56 Z2864 56) u64 64),Z4418⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4819 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2084 45),Z3462⟩,⟨⟨Z501,Z5023,Z501,Z501⟩,⟨Z1430,(R (R Z7734 u44 44) u108 108),Z1430,Z1430⟩,(R u109 Z2360 109),Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6757 u44 44) u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1629 u16 16) u64 64),Z2628,Z4062⟩,⟨⟨Z1118,Z7243,Z1118,Z1118⟩,Z1860,(R u124 Z2988 124),Z4519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4738 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1154,(R (R Z7370 u44 44) u108 108),Z1154,Z1154⟩,Z1945,(R u124 Z3087 124)⟩,⟨⟨Z282,(R (R Z4850 u8 8) u72 72),Z282,Z282⟩,⟨Z1349,Z7553,Z1349,Z1349⟩,(R Z2183 u108 108),Z3568⟩,⟨⟨Z542,(R Z5352 u84 84),Z542,Z542⟩,⟨(R u93 Z1485 93),(R (R Z7819 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2510 113),Z3883⟩,⟨⟨Z959,Z6810,Z959,Z959⟩,Z1735,(R (R Z2782 u120 120) u126 126),Z4187⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4762 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,(R (R Z7418 u16 16) u80 80),Z1193,Z1193⟩,Z1974,(R u128 Z3245 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4893 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1383,(R (R Z7612 u44 44) u108 108),Z1383,Z1383⟩,(R Z2238 u108 108),Z3639⟩,⟨⟨Z579,Z5493,Z579,Z579⟩,(R u62 (R u29 Z1510 29) 62),(R u113 Z2549 113),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z998,(R (R Z6849 u44 44) u108 108),Z998,Z998⟩,Z1799,(R (R Z2838 u103 103) u120 120),Z4320⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4801 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u56 Z1214 56),(R (R Z7447 u16 16) u80 80),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u56 (R u39 Z2036 39) 56),Z3339⟩,⟨⟨Z478,Z4968,Z478,Z478⟩,⟨Z1411,(R (R Z7669 u44 44) u108 108),Z1411,Z1411⟩,(R u45 Z2331 45),Z3741⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5662,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u29 (R u15 Z1567 15) 29),(R u49 Z2590 49),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1830,(R u113 Z2927 113),Z4450⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4826 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1307,Z7489,Z1307,Z1307⟩,(R u109 Z2121 109),Z3467⟩,⟨⟨Z506,(R Z5077 u84 84),Z506,Z506⟩,⟨(R u124 Z1443 124),(R (R Z7749 u44 44) u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2411 109),Z3847⟩,⟨⟨Z883,(R (R Z6781 u16 16) u80 80),Z883,Z883⟩,(R u128 Z1641 128),(R u124 Z2668 124),Z4098⟩,⟨⟨Z1125,Z7284,Z1125,Z1125⟩,(R Z1868 u108 108),Z3017,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4744 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1170,(R (R Z7400 u16 16) u80 80),Z1170,Z1170⟩,Z1951,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z292,(R (R Z4858 u8 8) u72 72),Z292,Z292⟩,⟨Z1355,(R (R Z7571 u44 44) u108 108),Z1355,Z1355⟩,Z2187,Z3585⟩,⟨⟨Z554,(R Z5381 u84 84),Z554,Z554⟩,(R u93 Z1493 93),(R u113 Z2514 113),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z980,Z6818,Z980,Z980⟩,Z1751,Z2787,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1197,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z1197,Z1197⟩,(R u39 Z1984 39),(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u65 Z434 65),Z4909,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z7635,Z1394,Z1394⟩,(R u45 Z2299 45),Z3677⟩,⟨⟨Z605,Z5523,Z605,Z605⟩,(R u93 Z1531 93),(R u113 Z2553 113),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z1002,(R (R Z6865 u44 44) u108 108),Z1002,Z1002⟩,(R Z1812 u103 103),(R u56 Z2846 56),Z4342⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4806 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7457 u16 16) u80 80),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u56 Z2047 56),Z3417⟩,⟨⟨Z489,Z4980,Z489,Z489⟩,⟨Z1415,(R (R Z7698 u44 44) u108 108),Z1415,Z1415⟩,(R u62 (R u45 Z2335 45) 62),Z3762⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z5692,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,(R u93 Z1581 93),(R u113 Z2605 113),(R (R Z4031 u8 8) u72 72)⟩,⟨⟨(R u93 Z1088 93),Z7148,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1845,Z2946,Z4471⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4831 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1317,Z7496,Z1317,Z1317⟩,Z2145,Z3495⟩,⟨⟨Z510,Z5096,Z510,Z510⟩,⟨Z1451,(R (R Z7776 u44 44) u108 108),Z1451,Z1451⟩,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3866⟩,⟨⟨Z908,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z908,Z908⟩,(R u128 Z1650 128),(R u113 Z2714 113),(R Z4128 u84 84)⟩,⟨⟨Z1134,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z1134,Z1134⟩,(R u45 (R u39 Z1873 39) 45),(R u124 Z3029 124),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1175,(R (R Z7405 u16 16) u80 80),Z1175,Z1175⟩,Z1961,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R Z296 u72 72),(R (R Z4869 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1359,Z7579,Z1359,Z1359⟩,(R (R Z2210 u44 44) u47 47),Z3613⟩,⟨⟨(R Z561 u79 79),Z5443,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u29 Z1502 29),(R u113 Z2518 113),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z990,Z6823,Z990,Z990⟩,Z1756,(R u56 (R u39 Z2797 39) 56),(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,(R (R Z7434 u16 16) u80 80),Z1201,Z1201⟩,(R (R u39 Z1998 39) u47 47),Z3317⟩,⟨⟨(R u65 Z447 65),(R Z4941 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z7639,Z1402,Z1402⟩,(R u109 Z2314 109),Z3710⟩,⟨⟨(R Z615 u108 108),Z5558,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1553,(R u113 Z2557 113),(R (R Z4013 u8 8) u72 72)⟩,⟨⟨Z1006,(R (R Z7002 u44 44) u108 108),Z1006,Z1006⟩,(R Z1817 u103 103),(R u56 Z2853 56),Z4370⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4813 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R (R Z7464 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3454⟩,⟨⟨Z497,Z4995,Z497,Z497⟩,⟨Z1421,(R (R Z7716 u44 44) u108 108),Z1421,Z1421⟩,(R u62 (R u45 Z2339 45) 62),Z3767⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5719,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u93 Z1594 93),(R u113 Z2615 113),(R (R Z4047 u8 8) u72 72)⟩,⟨⟨Z1111,(R (R Z7192 u16 16) u80 80),Z1111,Z1111⟩,Z1851,(R Z2970 u60 60),Z4494⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4838 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,Z7508,Z1327,Z1327⟩,(R Z2159 u44 44),Z3527⟩,⟨⟨(R u15 Z519 15),Z5147,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1460 u84 84),(R (R Z7797 u44 44) u108 108),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u128 Z2469 128),Z3875⟩,⟨⟨(R Z930 u84 84),Z6794,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u49 (R u1 Z1678 1) 49),(R u62 (R u56 Z2736 56) 62),Z4144⟩,⟨⟨Z1140,(R (R Z7325 u44 44) u108 108),Z1140,Z1140⟩,(R u109 Z1917 109),(R u124 Z3035 124),Z4670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4735 u8 8) u72 72) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1146,(R (R Z7346 u44 44) u108 108),Z1146,Z1146⟩,Z1937,(R u124 Z3082 124)⟩,⟨⟨Z267,(R (R Z4844 u8 8) u72 72),Z267,Z267⟩,⟨Z1341,(R (R Z7546 u44 44) u108 108),Z1341,Z1341⟩,Z2179,Z3540⟩,⟨⟨(R u15 Z531 15),(R Z5339 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1477 29),Z7805,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2507 113),Z3880⟩,⟨⟨Z936,Z6806,Z936,Z936⟩,(R u113 (R u65 Z1705 65) 113),Z2770,Z4163⟩⟩,⟨⟨⟨Z35,(R (R Z4758 u8 8) u72 72),Z35,Z35⟩,⟨Z1184,(R (R Z7415 u16 16) u80 80),Z1184,Z1184⟩,Z1971,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z4884 u8 8) u72 72),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1376,(R (R Z7598 u44 44) u108 108),Z1376,Z1376⟩,Z2235,Z3619⟩,⟨⟨Z567,Z5463,Z567,Z567⟩,(R u62 (R u29 Z1507 29) 62),(R u49 Z2530 49),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z995,Z6833,Z995,Z995⟩,Z1763,(R Z2835 u120 120),Z4314⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1208 56),(R (R Z7439 u16 16) u80 80),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u39 Z2032 39),Z3333⟩,⟨⟨Z472,Z4959,Z472,Z472⟩,⟨Z1408,Z7661,Z1408,Z1408⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3737⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5653,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u29 Z1564 29),(R u49 Z2586 49),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7070 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1824,(R (R u56 Z2865 56) u64 64),Z4423⟩⟩,⟨⟨⟨Z176,(R (R Z4820 u8 8) u72 72),Z176,Z176⟩,⟨(R u93 Z1293 93),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2110 109),Z3463⟩,⟨⟨Z502,Z5024,Z502,Z502⟩,⟨(R Z1437 u60 60),(R (R Z7741 u44 44) u108 108),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 Z2362 109),Z3826⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6772 u44 44) u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1630 u16 16) u64 64),(R u56 Z2647 56),Z4074⟩,⟨⟨Z1119,(R (R Z7258 u44 44) u108 108),Z1119,Z1119⟩,Z1863,Z2992,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4739 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1155,(R (R Z7380 u44 44) u108 108),Z1155,Z1155⟩,Z1947,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z283,(R (R Z4852 u8 8) u72 72),Z283,Z283⟩,⟨Z1350,Z7567,Z1350,Z1350⟩,(R Z2184 u108 108),Z3572⟩,⟨⟨Z546,(R Z5362 u84 84),Z546,Z546⟩,⟨(R u93 Z1486 93),(R (R Z7823 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2511 113),Z3884⟩,⟨⟨Z960,(R (R Z6811 u44 44) u108 108),Z960,Z960⟩,Z1736,(R Z2783 u120 120),(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4763 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1194,(R (R Z7419 u16 16) u80 80),Z1194,Z1194⟩,Z1975,(R u128 Z3246 128)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4897 u8 8) u72 72),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1389,(R (R Z7616 u44 44) u108 108),Z1389,Z1389⟩,(R Z2239 u108 108),Z3641⟩,⟨⟨Z593,Z5510,Z593,Z593⟩,(R u93 Z1527 93),(R u113 Z2550 113),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z999,(R (R Z6856 u44 44) u108 108),Z999,Z999⟩,Z1800,(R u56 Z2841 56),Z4322⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4802 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 Z1216 56),(R (R Z7448 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u56 (R u39 Z2038 39) 56),Z3341⟩,⟨⟨Z483,Z4970,Z483,Z483⟩,⟨Z1412,(R (R Z7671 u44 44) u108 108),Z1412,Z1412⟩,(R u62 (R u45 Z2332 45) 62),Z3756⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5671,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u29 Z1568 29),(R u113 Z2602 113),(R (R Z4027 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),Z7089,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1831,(R u113 Z2933 113),Z4452⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4827 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1309,Z7490,Z1309,Z1309⟩,(R u109 Z2122 109),Z3488⟩,⟨⟨Z507,(R Z5079 u84 84),Z507,Z507⟩,⟨Z1445,(R (R Z7750 u44 44) u108 108),Z1445,Z1445⟩,(R u109 Z2420 109),Z3852⟩,⟨⟨Z894,(R (R Z6782 u16 16) u80 80),Z894,Z894⟩,Z1643,(R (R Z2677 u84 84) u120 120),Z4118⟩,⟨⟨Z1127,(R (R Z7296 u16 16) u80 80),Z1127,Z1127⟩,(R Z1869 u108 108),Z3018,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4745 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1171,(R (R Z7402 u16 16) u80 80),Z1171,Z1171⟩,Z1954,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z293,(R (R Z4859 u8 8) u72 72),Z293,Z293⟩,⟨Z1356,Z7572,Z1356,Z1356⟩,(R Z2188 u108 108),Z3589⟩,⟨⟨Z558,Z5420,Z558,Z558⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2515 113),(R (R Z3975 u8 8) u72 72)⟩,⟨⟨(R Z985 u84 84),Z6819,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1752,(R u56 Z2794 56),(R Z4263 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1198,(R (R Z7428 u16 16) u80 80),Z1198,Z1198⟩,(R u39 Z1987 39),(R u128 Z3300 128)⟩,⟨⟨(R u65 Z440 65),Z4910,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z7636 u44 44) u108 108),Z1395,Z1395⟩,(R u45 Z2306 45),Z3682⟩,⟨⟨(R Z612 u80 80),Z5531,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u93 Z1532 93),(R u113 Z2554 113),(R (R Z4007 u8 8) u72 72)⟩,⟨⟨Z1003,Z6869,Z1003,Z1003⟩,(R Z1813 u103 103),(R u56 Z2847 56),Z4347⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4807 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,Z2067,Z3430⟩,⟨⟨Z491,Z4985,Z491,Z491⟩,⟨Z1416,(R (R Z7705 u44 44) u108 108),Z1416,Z1416⟩,(R u45 Z2336 45),Z3763⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z5712,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,(R u93 Z1583 93),(R u113 Z2612 113),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z1095,(R (R Z7154 u44 44) u108 108),Z1095,Z1095⟩,Z1847,(R u62 Z2953 62),Z4479⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4832 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,Z7501,Z1321,Z1321⟩,Z2156,Z3496⟩,⟨⟨Z511,Z5101,Z511,Z511⟩,⟨(R u124 Z1452 124),(R (R Z7777 u44 44) u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3868⟩,⟨⟨Z926,(R (R Z6787 u16 16) u80 80),Z926,Z926⟩,(R Z1653 u80 80),(R u113 Z2719 113),Z4130⟩,⟨⟨Z1135,(R (R Z7303 u16 16) u80 80),Z1135,Z1135⟩,(R u45 (R u39 Z1886 39) 45),(R u124 Z3031 124),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4753 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1179,(R (R Z7406 u16 16) u80 80),Z1179,Z1179⟩,Z1962,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z300,(R (R Z4870 u8 8) u72 72),Z300,Z300⟩,⟨Z1360,Z7580,Z1360,Z1360⟩,(R (R Z2211 u44 44) u47 47),Z3614⟩,⟨⟨Z562,Z5447,Z562,Z562⟩,(R u29 Z1503 29),(R u113 Z2519 113),(R (R (R Z3985 u8 8) u72 72) u84 84)⟩,⟨⟨Z991,Z6824,Z991,Z991⟩,Z1759,(R u39 Z2807 39),(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1202,(R (R Z7435 u16 16) u80 80),Z1202,Z1202⟩,(R (R u39 Z2001 39) u47 47),Z3318⟩,⟨⟨(R Z455 u77 77),(R Z4947 u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1403,Z7641,Z1403,Z1403⟩,(R u109 Z2315 109),Z3716⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5587,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u29 Z1554 29),(R u113 Z2558 113),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z1007,(R (R Z7009 u44 44) u108 108),Z1007,Z1007⟩,Z1818,(R u56 Z2856 56),Z4374⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4814 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3456⟩,⟨⟨Z498,Z5003,Z498,Z498⟩,⟨Z1424,Z7718,Z1424,Z1424⟩,(R u109 Z2356 109),Z3771⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5724,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1606,(R u113 Z2616 113),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z1114,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z1114,Z1114⟩,Z1854,(R u124 Z2976 124),Z4496⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4839 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1328,Z7516,Z1328,Z1328⟩,Z2161,Z3528⟩,⟨⟨Z522,Z5156,Z522,Z522⟩,⟨(R u29 Z1468 29),(R (R Z7798 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u128 Z2475 128),Z3876⟩,⟨⟨(R Z931 u84 84),Z6795,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u49 (R u1 Z1679 1) 49),(R u62 (R u56 Z2748 56) 62),Z4147⟩,⟨⟨Z1142,Z7332,Z1142,Z1142⟩,(R Z1920 u103 103),Z3038,Z4690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4736 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1147,(R (R Z7355 u44 44) u108 108),Z1147,Z1147⟩,Z1940,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R Z270 u8 8),(R (R Z4848 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1345,(R (R Z7550 u44 44) u108 108),Z1345,Z1345⟩,Z2180,Z3543⟩,⟨⟨Z536,(R Z5340 u84 84),Z536,Z536⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7806,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2508 113),Z3881⟩,⟨⟨Z941,Z6807,Z941,Z941⟩,Z1712,Z2779,Z4167⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4759 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1187,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z1187,Z1187⟩,Z1972,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z4888 u8 8) u72 72),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1380,Z7606,Z1380,Z1380⟩,(R Z2236 u108 108),Z3620⟩,⟨⟨Z568,Z5480,Z568,Z568⟩,(R u29 Z1508 29),(R u49 Z2531 49),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z996,Z6834,Z996,Z996⟩,Z1765,(R (R Z2836 u103 103) u120 120),Z4318⟩⟩,⟨⟨⟨Z88,(R (R Z4799 u8 8) u72 72),Z88,Z88⟩,⟨(R u56 Z1210 56),(R (R Z7444 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u56 (R u39 Z2033 39) 56),Z3335⟩,⟨⟨Z475,Z4960,Z475,Z475⟩,⟨Z1409,(R (R Z7667 u44 44) u108 108),Z1409,Z1409⟩,Z2329,Z3738⟩,⟨⟨Z714,Z5654,Z714,Z714⟩,(R u29 (R u15 Z1565 15) 29),(R u49 Z2588 49),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z1065,(R (R Z7073 u16 16) u80 80),Z1065,Z1065⟩,Z1825,(R u49 Z2895 49),Z4436⟩⟩,⟨⟨⟨Z182,(R (R Z4821 u8 8) u72 72),Z182,Z182⟩,⟨(R u93 Z1299 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2115 109),Z3464⟩,⟨⟨Z503,Z5028,Z503,Z503⟩,⟨Z1440,Z7742,Z1440,Z1440⟩,(R u109 Z2364 109),Z3827⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6779 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1631 u16 16) u64 64),(R Z2652 u60 60),Z4087⟩,⟨⟨Z1121,(R (R Z7265 u44 44) u108 108),Z1121,Z1121⟩,(R Z1865 u108 108),(R Z2997 u126 126),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4740 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,(R (R Z7398 u16 16) u80 80),Z1158,Z1158⟩,Z1948,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z290,(R (R Z4853 u8 8) u72 72),Z290,Z290⟩,⟨Z1353,Z7568,Z1353,Z1353⟩,(R Z2185 u108 108),Z3575⟩,⟨⟨Z547,(R Z5366 u84 84),Z547,Z547⟩,⟨(R u93 Z1489 93),(R (R Z7830 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2512 113),Z3885⟩,⟨⟨Z962,Z6812,Z962,Z962⟩,Z1749,(R (R Z2784 u120 120) u126 126),(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4767 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1195,(R (R Z7423 u16 16) u80 80),Z1195,Z1195⟩,Z1976,(R Z3263 u125 125)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4905 u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1390,Z7618,Z1390,Z1390⟩,(R Z2240 u108 108),Z3671⟩,⟨⟨Z594,Z5512,Z594,Z594⟩,(R u93 Z1528 93),(R u113 Z2551 113),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z1000,Z6857,Z1000,Z1000⟩,Z1801,(R u56 Z2843 56),Z4326⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4803 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1219 56),(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u56 Z2042 56),Z3351⟩,⟨⟨Z486,Z4978,Z486,Z486⟩,⟨Z1413,Z7673,Z1413,Z1413⟩,(R u45 Z2333 45),Z3758⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5674,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u29 (R u15 Z1569 15) 29),(R u113 Z2603 113),(R (R Z4029 u8 8) u72 72)⟩,⟨⟨(R u93 Z1082 93),Z7091,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1834,(R u113 Z2939 113),Z4466⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4828 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1311,(R (R Z7494 u44 44) u108 108),Z1311,Z1311⟩,Z2133,Z3489⟩,⟨⟨Z508,Z5090,Z508,Z508⟩,⟨(R u124 Z1446 124),(R (R Z7752 u44 44) u108 108),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R (R Z2433 u79 79) u103 103),Z3857⟩,⟨⟨Z906,(R (R Z6783 u16 16) u80 80),Z906,Z906⟩,(R u128 Z1645 128),(R u49 Z2682 49),Z4119⟩,⟨⟨Z1132,(R (R Z7297 u16 16) u80 80),Z1132,Z1132⟩,(R Z1870 u108 108),(R Z3023 u60 60),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4746 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1172,(R (R Z7403 u16 16) u80 80),Z1172,Z1172⟩,Z1956,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R Z294 u72 72),(R (R Z4863 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1357,Z7576,Z1357,Z1357⟩,Z2189,Z3591⟩,⟨⟨(R Z559 u79 79),Z5432,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1500,(R u113 Z2516 113),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R Z986 u84 84),Z6821,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1753,(R u56 (R u39 Z2795 39) 56),(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1199,(R (R Z7429 u16 16) u80 80),Z1199,Z1199⟩,(R u39 Z1990 39),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u65 Z441 65),Z4915,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z7637,Z1400,Z1400⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3684⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5533,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u93 Z1534 93),(R u113 Z2555 113),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z1004,Z6907,Z1004,Z1004⟩,(R Z1814 u103 103),(R u56 Z2850 56),Z4350⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4808 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z7462 u16 16) u80 80),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R (R Z2078 u72 72) u103 103),Z3451⟩,⟨⟨Z492,Z4991,Z492,Z492⟩,⟨Z1418,Z7706,Z1418,Z1418⟩,(R u62 (R u45 Z2337 45) 62),Z3764⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z5716,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,(R u93 Z1590 93),(R u113 Z2613 113),(R (R Z4045 u8 8) u72 72)⟩,⟨⟨Z1101,(R (R Z7181 u44 44) u108 108),Z1101,Z1101⟩,Z1848,(R u62 Z2964 62),Z4480⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4833 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1322,Z7506,Z1322,Z1322⟩,(R Z2157 u44 44),Z3498⟩,⟨⟨Z512,Z5127,Z512,Z512⟩,⟨(R u124 Z1455 124),(R (R Z7778 u44 44) u108 108),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3873⟩,⟨⟨Z927,(R (R Z6788 u16 16) u80 80),Z927,Z927⟩,(R u49 (R u1 Z1669 1) 49),(R Z2731 u125 125),Z4132⟩,⟨⟨Z1136,(R (R Z7313 u44 44) u108 108),Z1136,Z1136⟩,(R u109 Z1905 109),(R u124 Z3032 124),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4755 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,(R (R Z7407 u16 16) u80 80),Z1180,Z1180⟩,Z1963,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u15 Z314 15),(R (R Z4871 u8 8) u72 72),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1368,Z7582,Z1368,Z1368⟩,(R (R Z2212 u44 44) u47 47),Z3615⟩,⟨⟨(R Z563 u79 79),Z5448,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u62 (R u29 Z1504 29) 62),(R u113 Z2521 113),(R (R (R Z3986 u8 8) u72 72) u84 84)⟩,⟨⟨Z992,Z6829,Z992,Z992⟩,Z1760,Z2828,(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,(R (R Z7436 u16 16) u80 80),Z1203,Z1203⟩,(R (R u39 Z2002 39) u47 47),Z3323⟩,⟨⟨Z459,Z4954,Z459,Z459⟩,⟨Z1404,(R (R Z7645 u44 44) u108 108),Z1404,Z1404⟩,(R u109 Z2318 109),Z3719⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5599,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u29 Z1555 29),Z2575,(R (R Z4015 u8 8) u72 72)⟩,⟨⟨Z1008,(R (R Z7061 u44 44) u108 108),Z1008,Z1008⟩,Z1819,(R u56 Z2859 56),Z4378⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4815 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2082 u72 72) u120 120),Z3458⟩,⟨⟨Z499,Z5007,Z499,Z499⟩,⟨Z1425,Z7719,Z1425,Z1425⟩,(R u109 Z2357 109),Z3793⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5778,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1627 u16 16),(R u113 Z2617 113),Z4051⟩,⟨⟨Z1116,(R (R Z7197 u16 16) u80 80),Z1116,Z1116⟩,Z1856,(R u124 Z2986 124),Z4510⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4840 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,Z7517,Z1329,Z1329⟩,Z2170,Z3531⟩,⟨⟨(R u15 Z525 15),Z5164,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1469 29),(R (R Z7799 u44 44) u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2483 u80 80) u108 108),Z3877⟩,⟨⟨(R Z932 u84 84),(R (R Z6799 u44 44) u108 108),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u113 (R u65 Z1695 65) 113),(R u62 (R u56 Z2749 56) 62),Z4148⟩,⟨⟨Z1143,(R (R Z7336 u44 44) u108 108),Z1143,Z1143⟩,Z1924,Z3044,Z4691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4737 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z7363 u44 44) u108 108),Z1148,Z1148⟩,Z1943,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z281,(R (R Z4849 u8 8) u72 72),Z281,Z281⟩,⟨Z1347,Z7552,Z1347,Z1347⟩,Z2182,Z3566⟩,⟨⟨Z541,(R Z5341 u84 84),Z541,Z541⟩,⟨(R u93 Z1484 93),(R (R Z7818 u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2509 113),Z3882⟩,⟨⟨Z955,Z6808,Z955,Z955⟩,Z1723,(R (R Z2781 u120 120) u126 126),Z4172⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4761 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1192,(R (R Z7417 u16 16) u80 80),Z1192,Z1192⟩,Z1973,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4889 u8 8) u72 72),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1381,Z7610,Z1381,Z1381⟩,(R Z2237 u108 108),Z3632⟩,⟨⟨Z573,Z5488,Z573,Z573⟩,(R u62 (R u29 Z1509 29) 62),(R u49 Z2532 49),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z997,(R (R Z6841 u44 44) u108 108),Z997,Z997⟩,(R u39 Z1770 39),(R (R Z2837 u103 103) u120 120),Z4319⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4800 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1212,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1212,Z1212⟩,(R u39 Z2035 39),Z3337⟩,⟨⟨Z476,Z4965,Z476,Z476⟩,⟨Z1410,(R (R Z7668 u44 44) u108 108),Z1410,Z1410⟩,(R u45 Z2330 45),Z3739⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5656,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u29 Z1566 29),(R u49 Z2589 49),(R (R Z4025 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1828,(R u113 Z2921 113),Z4447⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4825 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1304,(R (R Z7475 u16 16) u80 80),Z1304,Z1304⟩,(R u109 Z2116 109),Z3465⟩,⟨⟨Z504,(R Z5074 u84 84),Z504,Z504⟩,⟨Z1442,(R (R Z7748 u44 44) u108 108),Z1442,Z1442⟩,(R u109 Z2409 109),Z3830⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z1632 u16 16) u64 64),(R u124 Z2662 124),Z4095⟩,⟨⟨Z1122,Z7266,Z1122,Z1122⟩,(R Z1866 u108 108),Z2999,Z4531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4742 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R (R Z7399 u16 16) u80 80),Z1167,Z1167⟩,Z1950,(R u124 Z3093 124)⟩,⟨⟨Z291,(R (R Z4854 u8 8) u72 72),Z291,Z291⟩,⟨Z1354,Z7570,Z1354,Z1354⟩,(R Z2186 u108 108),Z3582⟩,⟨⟨Z548,(R Z5372 u84 84),Z548,Z548⟩,(R u93 Z1490 93),(R u113 Z2513 113),Z3886⟩,⟨⟨Z979,Z6813,Z979,Z979⟩,Z1750,(R (R Z2786 u120 120) u126 126),(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1196,(R (R Z7426 u16 16) u80 80),Z1196,Z1196⟩,(R u39 Z1983 39),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u1 Z408 1),Z4906,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,Z7633,Z1393,Z1393⟩,Z2241,Z3675⟩,⟨⟨Z599,Z5521,Z599,Z599⟩,(R u93 Z1529 93),(R u113 Z2552 113),(R (R Z4005 u8 8) u72 72)⟩,⟨⟨Z1001,(R (R Z6863 u44 44) u108 108),Z1001,Z1001⟩,Z1811,(R u56 Z2844 56),Z4336⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4804 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1229,(R (R Z7455 u16 16) u80 80),Z1229,Z1229⟩,(R u56 Z2044 56),Z3372⟩,⟨⟨Z488,Z4979,Z488,Z488⟩,⟨Z1414,Z7678,Z1414,Z1414⟩,(R u45 Z2334 45),Z3759⟩,⟨⟨(R Z722 u77 77),Z5679,(R Z722 u77 77),(R Z722 u77 77)⟩,(R u93 Z1580 93),(R u113 Z2604 113),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R u93 Z1083 93),Z7114,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1837,(R Z2942 u125 125),Z4467⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4829 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1316,Z7495,Z1316,Z1316⟩,Z2136,Z3493⟩,⟨⟨Z509,Z5091,Z509,Z509⟩,⟨(R u124 Z1449 124),(R (R Z7769 u44 44) u108 108),(R u124 Z1449 124),(R u124 Z1449 124)⟩,Z2435,Z3861⟩,⟨⟨Z907,(R (R Z6784 u16 16) u80 80),Z907,Z907⟩,(R u128 Z1647 128),(R u113 Z2708 113),(R Z4126 u84 84)⟩,⟨⟨Z1133,(R (R Z7299 u16 16) u80 80),Z1133,Z1133⟩,Z1871,(R u124 Z3028 124),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4750 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1173,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z1173,Z1173⟩,Z1957,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R Z295 u72 72),(R (R Z4867 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1358,Z7578,Z1358,Z1358⟩,Z2209,Z3596⟩,⟨⟨(R Z560 u79 79),Z5434,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u29 Z1501 29),(R u113 Z2517 113),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z988,(R (R Z6822 u44 44) u108 108),Z988,Z988⟩,Z1755,(R u56 Z2796 56),(R Z4267 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1200,(R (R Z7430 u16 16) u80 80),Z1200,Z1200⟩,(R u39 Z1996 39),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩,⟨⟨(R u65 Z446 65),(R Z4940 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z7638,Z1401,Z1401⟩,(R u109 Z2313 109),Z3688⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5541,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R Z1552 u126 126),(R u113 Z2556 113),(R (R Z4011 u8 8) u72 72)⟩,⟨⟨Z1005,(R (R Z6936 u16 16) u80 80),Z1005,Z1005⟩,Z1815,(R u56 Z2852 56),Z4366⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4812 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,(R (R Z7463 u16 16) u80 80),Z1254,Z1254⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3452⟩,⟨⟨Z496,Z4993,Z496,Z496⟩,⟨Z1419,Z7708,Z1419,Z1419⟩,(R u45 Z2338 45),Z3765⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5718,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,(R u93 Z1592 93),(R u113 Z2614 113),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z1107,(R (R Z7191 u16 16) u80 80),Z1107,Z1107⟩,Z1850,(R u62 Z2965 62),Z4490⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4837 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,Z7507,Z1323,Z1323⟩,(R Z2158 u44 44),Z3517⟩,⟨⟨(R u15 Z518 15),Z5137,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u124 Z1458 124),(R (R Z7779 u44 44) u108 108),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3874⟩,⟨⟨Z929,Z6793,Z929,Z929⟩,(R u49 (R u1 Z1675 1) 49),Z2734,Z4140⟩,⟨⟨Z1137,Z7320,Z1137,Z1137⟩,(R u109 Z1906 109),(R u124 Z3034 124),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4756 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,(R (R Z7411 u16 16) u80 80),Z1181,Z1181⟩,Z1967,Z3211⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z4875 u8 8) u72 72),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1369,Z7583,Z1369,Z1369⟩,Z2230,Z3617⟩,⟨⟨(R Z564 u79 79),Z5453,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u29 Z1505 29),(R u49 Z2526 49),(R (R (R Z3987 u8 8) u72 72) u84 84)⟩,⟨⟨Z993,Z6831,Z993,Z993⟩,Z1761,Z2831,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 Z1205 56),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2030,Z3328⟩,⟨⟨Z465,Z4955,Z465,Z465⟩,⟨Z1406,(R (R Z7653 u44 44) u108 108),Z1406,Z1406⟩,(R u109 Z2319 109),Z3733⟩,⟨⟨Z671,Z5616,Z671,Z671⟩,(R u29 (R u15 Z1556 15) 29),(R u49 Z2577 49),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z1009,(R (R Z7068 u16 16) u80 80),Z1009,Z1009⟩,Z1821,(R (R u56 Z2861 56) u64 64),Z4402⟩⟩,⟨⟨⟨Z161,(R (R Z4817 u8 8) u72 72),Z161,Z161⟩,⟨(R u93 Z1287 93),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2083,Z3460⟩,⟨⟨Z500,Z5022,Z500,Z500⟩,⟨Z1427,Z7724,Z1427,Z1427⟩,(R u109 Z2359 109),Z3794⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5806,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1628 u64 64),Z2626,Z4061⟩,⟨⟨Z1117,Z7210,Z1117,Z1117⟩,Z1857,(R u124 Z2987 124),Z4511⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z4842 u8 8) u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1330,Z7518,Z1330,Z1330⟩,Z2171,Z3536⟩,⟨⟨(R u15 Z529 15),(R Z5316 u84 84),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1470 29),(R (R Z7801 u44 44) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2505 49),Z3878⟩,⟨⟨(R Z933 u84 84),Z6800,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u113 (R u65 Z1701 65) 113),(R u56 Z2750 56),Z4155⟩,⟨⟨Z1144,Z7338,Z1144,Z1144⟩,Z1931,Z3051,Z4706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20536 ok20536)
