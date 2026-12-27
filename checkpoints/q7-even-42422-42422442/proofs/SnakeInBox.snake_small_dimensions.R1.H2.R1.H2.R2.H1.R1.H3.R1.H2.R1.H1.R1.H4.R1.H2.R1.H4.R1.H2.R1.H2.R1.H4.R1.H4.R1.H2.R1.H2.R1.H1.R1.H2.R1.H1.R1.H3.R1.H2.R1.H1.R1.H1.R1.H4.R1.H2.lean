import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s26017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172003) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 1008911876090298432) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 1107999867945271376) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576213) (lf 8560262136579375169606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 92918464454791) (lf 7822176178857304195102) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780147877691534) (lf 85221278351368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881991) (lf 1153030365385375752) (lf 122610110881991) (lf 122610110881991)) (lf 3219847)) (node (node (lf 26939175837705) (lf 8264925063722461151272) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543157) (lf 1071941932995690510) (lf 4362543157) (lf 4362543157)) (node (lf 794719) (lf 7305658333195195957270) (lf 794719) (lf 794719)) (lf 3375425)) (node (node (lf 1302683) (lf 138550008840236) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 972868789379727398) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 7969741127546529169444) (lf 7449927719) (lf 7449927719)) (lf 3359103))) (node (node (node (lf 1089541) (lf 756683907067609104) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 9298113881832055013440) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412361) (lf 1130534364192292972) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 8781695132953935151192) (lf 7986798679) (lf 7986798679))) (node (node (lf 3020005387) (lf 7895990176750040891422) (lf 3020005387) (lf 3020005387)) (node (lf 11215908654132681343016) (lf 1130537656016338952) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510288981) (lf 738667307924226060) (lf 6510288981) (lf 6510288981)) (lf 3195149)) (node (node (lf 3422740499) (lf 116559507521576) (lf 3422740499) (lf 3422740499)) (node (lf 417835) (lf 1130512368188047382) (lf 417835) (lf 417835)) (node (lf 1585320401323098192) (lf 130853024677926) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3178833)) (node (node (lf 8191210140077751713934) (lf 963865983540854830) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295867525) (lf 114359611818032) (lf 14295867525) (lf 14295867525)) (node (lf 13282128667113555558440) (lf 1153049058962374692) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1134993975838007326))) (node (node (node (lf 1351813) (lf 7822203192758487072784) (lf 1351813) (lf 1351813)) (node (lf 15772016811) (lf 8265105227498765598796) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 114358336749576) (lf 14430150867) (lf 14430150867)) (lf 1693418338057388088)) (node (node (lf 918828891648401546) (lf 954849988058873886) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64325255864357) (lf 828747552983023628) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 118756785979406) (lf 2056413) (lf 2056413)) (lf 3490077)) (node (node (lf 14295670933) (lf 810742496161595436) (lf 14295670933) (lf 14295670933)) (node (lf 2056347) (lf 15570526312) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 134152767569976) (lf 1925349) (lf 1925349)) (lf 3318163)) (node (node (lf 95119098552453) (lf 123156980039726) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200121478) (lf 1130517868027969592) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104127639757) (lf 1098979471933243440) (lf 139104127639757) (lf 139104127639757)) (lf 95668451000366))) (node (node (node (lf 10134610055) (lf 1008885487811231760) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 9298167937122211463254) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832803989) (lf 7969741112153366380552) (lf 14832803989) (lf 14832803989)) (lf 9335178535360133824700)) (node (node (lf 96217938927759) (lf 6420241649148895789096) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 1130538755796418572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794717) (lf 1153040261392826382) (lf 794717) (lf 794717)) (lf 3309863)) (node (node (lf 14429708439) (lf 11543314476) (lf 14429708439) (lf 14429708439)) (node (lf 12685058221) (lf 1044925283906158628) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 134154915053656) (lf 16443580645) (lf 16443580645)) (lf 3162479)) (node (node (lf 127005338443943) (lf 918833285265195060) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772262603) (lf 1130533262130511942) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 8560226100085774745656) (lf 131407344877742) (lf 131407344877742)) (lf 117653516124227)))) (node (node (node (node (lf 548875) (lf 6198817656675055681552) (lf 548875) (lf 548875)) (node (lf 57727649128485) (lf 7822338327135587500096) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556295) (lf 1130533263338471512) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664330421) (lf 9076770970644182138950) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11342520453) (lf 6420241643651337650206) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664227982) (lf 891797947497889800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 8781587002582412951560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3416479)) (node (node (lf 10035389090457605750796) (lf 7896071247040891846696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416622761) (lf 16845537300) (lf 12416622761) (lf 12416622761)) (node (lf 6376054815) (lf 101166076067876) (lf 6376054815) (lf 6376054815)) (lf 3522881)) (node (node (lf 156136825323532) (lf 7822230230848925761582) (lf 156136825323532) (lf 156136825323532)) (node (lf 1441187619047702576) (lf 1130533259983028262) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040927463) (lf 891802890870849572) (lf 16040927463) (lf 16040927463)) (lf 3473791))) (node (node (node (lf 1409392645) (lf 6641602564839673528336) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 9298167925027583557696) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388905489) (lf 1130538762373087342) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986913385) (lf 9076897081329353392216) (lf 7986913385) (lf 7986913385))) (node (node (lf 42334217707533) (lf 810734799177547806) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 140754333794312) (lf 1466419) (lf 1466419)) (node (lf 14564384981) (lf 8560117989505461846028) (lf 14564384981) (lf 14564384981)) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 9298167911833444024360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 1107970730551590934) (lf 1548459) (lf 1548459)) (node (lf 123709890961617) (lf 13959299120) (lf 123709890961617) (lf 123709890961617)) (lf 3375445)) (node (node (lf 417827) (lf 7822338317239982850094) (lf 417827) (lf 417827)) (node (lf 15302492292) (lf 127553751547952) (lf 15302492292) (lf 15302492292)) (node (lf 15638249640) (lf 7674737338654227218470) (lf 15638249640) (lf 15638249640)) (lf 783720897659125804))) (node (node (node (lf 2617319431) (lf 7084360451406527102992) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 963886874261880910) (lf 26941055131661) (lf 26941055131661)) (node (lf 1089988771796639890) (lf 6125057697579801018376) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2072701)) (node (node (lf 25840603766799) (lf 954849988058923038) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 936833944040112140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056415) (lf 8781388847497343172622) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 1252017190627065862) (lf 98967589650476) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4362575917) (lf 16846274670) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 118760544075846) (lf 1990887) (lf 1990887)) (lf 3473761)) (node (node (lf 125906229502117) (lf 7527136372163099492404) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 1130533261190987832) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127393965) (lf 1062958370958917680) (lf 139104127393965) (lf 139104127393965)) (lf 98961281540148))) (node (node (node (lf 13355901063) (lf 954842291477528592) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674252) (lf 1130480481410842632) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426915254343) (lf 936823494652854280) (lf 65426915254343) (lf 65426915254343)) (lf 210014103650366)) (node (node (lf 711647915559436422) (lf 7527046293573482151976) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12416508055) (lf 10403037198) (lf 12416508055) (lf 12416508055)) (node (lf 8389369933) (lf 127553281785876) (lf 8389369933) (lf 8389369933)) (lf 3408175)) (node (node (lf 14563860617) (lf 963864884029276204) (lf 14563860617) (lf 14563860617)) (node (lf 4362592303) (lf 1071946881670430756) (lf 4362592303) (lf 4362592303)) (node (lf 1941733) (lf 134155988795496) (lf 1941733) (lf 1941733)) (lf 3252619)) (node (node (lf 11745419399) (lf 963869282075787316) (lf 11745419399) (lf 11745419399)) (node (lf 59928820162573) (lf 1130537660177088582) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 9002983986652628320312) (lf 131407344877742) (lf 131407344877742)) (lf 138546787188803)))) (node (node (node (node (lf 1138821) (lf 711647910793822224) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 954868679756595264) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465414) (lf 1130538760896692312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135041812513849524) (lf 8560262142076933308496) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5033287691) (lf 774706002561171486) (lf 5033287691) (lf 5033287691)) (node (lf 26941189365777) (lf 972862740790706184) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061472918) (lf 8781623031379431981064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 114908697059465) (lf 92364211814440) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515689) (lf 1130512368053829652) (lf 1515689) (lf 1515689)) (node (lf 15101321431) (lf 127554355527716) (lf 15101321431) (lf 15101321431)) (lf 3293511)) (node (node (lf 1302559) (lf 864786790799114286) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 1130537658029604902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 8560118002699601379364) (lf 16577847527) (lf 16577847527)) (lf 864770297789153296))) (node (node (node (lf 10000343173) (lf 7822194185559232315408) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 639048) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085556881) (lf 9002641686692668473352) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986815033) (lf 1153052362060709992) (lf 7986815033) (lf 7986815033))) (node (node (lf 95117487743115) (lf 98966650126366) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466515) (lf 698140415009931276) (lf 1466515) (lf 1466515)) (node (lf 778333) (lf 8707836057283482812428) (lf 778333) (lf 778333)) (lf 3277077)) (node (node (lf 3556941829) (lf 783720898397323308) (lf 3556941829) (lf 3556941829)) (node (lf 1564843) (lf 1269808) (lf 1564843) (lf 1564843)) (node (lf 1013431976714764496) (lf 15972810800) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408215)) (node (node (lf 1466531) (lf 1008901980485697582) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 130852286480432) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 8560262118987189125158) (lf 16040960235) (lf 16040960235)) (lf 94568939323436))) (node (node (node (lf 4764852231) (lf 864770298124697616) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 15033172046) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632852) (lf 7969732104954111623176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088509751603462204)) (node (node (lf 25840603750407) (lf 1134993975838097438) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973625493) (lf 1130531059214909452) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728667) (lf 1153022669206519822) (lf 1728667) (lf 1728667)) (lf 3195173)) (node (node (lf 14429642899) (lf 7896071249239915102252) (lf 14429642899) (lf 14429642899)) (node (lf 499765) (lf 2097403) (lf 499765) (lf 499765)) (node (lf 1089999768121016482) (lf 17181491270) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3162467)) (node (node (lf 8412526037914533249156) (lf 105565196386356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333810761) (lf 1107986673805738040) (lf 57730333810761) (lf 57730333810761)) (node (lf 1135037413930401964) (lf 1062968266563715120) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 918839882200670272))) (node (node (node (lf 40134926016521) (lf 117657408552976) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189316623) (lf 698140414741495816) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426781003799) (lf 140746615554056) (lf 65426781003799) (lf 65426781003799)) (lf 17249042624)) (node (node (lf 783713206178758790) (lf 8264916056523206393896) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 855785096216887446) (lf 85221681004558) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15101305037) (lf 9002902902068126203924) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 14564139157) (lf 8265096202707324796972) (lf 14564139157) (lf 14564139157)) (node (lf 516143) (lf 140748495478820) (lf 516143) (lf 516143)) (node (lf 1876133) (lf 17181802604) (lf 1876133) (lf 1876133)) (lf 3219847)) (node (node (lf 26940786663461) (lf 116560312827956) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 1130522267685158992) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443662515) (lf 9076843020541638803512) (lf 16443662515) (lf 16443662515)) (lf 1135019264605519939)))) (node (node (node (node (lf 1204359) (lf 6346436645261274316816) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 1135012667535769664) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712209) (lf 1099005862830047336) (lf 1712209) (lf 1712209)) (node (lf 974963) (lf 8781695128555888640080) (lf 974963) (lf 974963))) (node (node (lf 13624270987) (lf 94568603549726) (lf 13624270987) (lf 13624270987)) (node (lf 35737416605737) (lf 1130533257969762312) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973401685) (lf 9395634188) (lf 5973401685) (lf 5973401685)) (lf 3227913)) (node (node (lf 114358941237388) (lf 8265060171711282511912) (lf 114358941237388) (lf 114358941237388)) (node (lf 12953526441) (lf 738675561106538518) (lf 12953526441) (lf 12953526441)) (node (lf 12986944728738600517712) (lf 17181212708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293515)) (node (node (lf 855771350710796430) (lf 8265006131814288850990) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 101165472088112) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 8560181053094384680996) (lf 16577781927) (lf 16577781927)) (lf 86866250981406))) (node (node (node (lf 11074117765) (lf 7084333429808762830864) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 1135024762163740744) (lf 11745468587) (lf 11745468587)) (node (lf 15034097808) (lf 7305586267904576503816) (lf 15034097808) (lf 15034097808)) (node (lf 7852466233) (lf 9003083094431732973676) (lf 7852466233) (lf 7852466233))) (node (node (lf 112711552868493) (lf 8265006123018195828766) (lf 112711552868493) (lf 112711552868493)) (node (lf 29140480991253) (lf 747682759690207244) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154291384394) (lf 90169483231246) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3277079)) (node (node (lf 12147925139) (lf 95669054717996) (lf 12147925139) (lf 12147925139)) (node (lf 1466523) (lf 16845946950) (lf 1466523) (lf 1466523)) (node (lf 1153045214430691536) (lf 108863999754296) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3391835)) (node (node (lf 88255274414894044227608610) (lf 116559910174766) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821735768159698950) (lf 17181925424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792429613) (lf 936849882931986480) (lf 68726792429613) (lf 68726792429613)) (lf 864786790463569966))) (node (node (node (lf 9597689991) (lf 9298023783451228373008) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307602444) (lf 123159530176596) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832836821) (lf 747672308155727880) (lf 14832836821) (lf 14832836821)) (lf 9445872513900345131228)) (node (node (lf 87420906365067) (lf 117658348077086) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 1130534357749841932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 7969930266636251168782) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 1237127) (lf 918828887084433452) (lf 1237127) (lf 1237127)) (node (lf 1024061) (lf 828752501791981604) (lf 1024061) (lf 1024061)) (node (lf 7047258149) (lf 135253889826896) (lf 7047258149) (lf 7047258149)) (lf 3309929)) (node (node (lf 10847144907794660253730) (lf 963869282075738164) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 99135754527527676485877768) (lf 972886381565771846) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927727) (lf 140753058463792) (lf 7449927727) (lf 7449927727)) (lf 1135012667535654947))) (node (node (node (lf 9740205152082650513412) (lf 6420223629252828135454) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 738675560167014408) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215052822) (lf 7969885227341442498568) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304157438144)) (node (node (lf 44531361898509) (lf 783718698971414568) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974287171734) (lf 1130517865209397262) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16980353229) (lf 118757322850326) (lf 16980353229) (lf 16980353229)) (lf 3359035)) (node (node (lf 118759605059732) (lf 117659287601196) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953575583) (lf 891803996086911014) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 17181868148) (lf 7047274567) (lf 7047274567)) (lf 3441021)) (node (node (lf 31339370061863) (lf 9298167918430513791028) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323533) (lf 1071971070926241872) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566549) (lf 8560226107782356140102) (lf 8389566549) (lf 8389566549)) (lf 963886874261880899))))) (node (node (node (node (node (lf 90119) (lf 15033720928) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 12885491776) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806791) (lf 1130538760359821392) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664576181) (lf 8707836089169320017990) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11342520455) (lf 7895963155152276619294) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 137997836484616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 7969930263337716285448) (lf 135804250415303) (lf 135804250415303)) (lf 3227907)) (node (node (lf 44531361882121) (lf 95668786282536) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639465) (lf 1130534357884059662) (lf 3825639465) (lf 3825639465)) (node (lf 6510338079) (lf 1153035863883120662) (lf 6510338079) (lf 6510338079)) (lf 3408193)) (node (node (lf 1269907) (lf 810743595270570030) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568176) (lf 1130522264866586662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 8560036937906308562980) (lf 7986798663) (lf 7986798663)) (lf 3383707))) (node (node (node (lf 872488965) (lf 92368640737296) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 8265105220901695832128) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523123217) (lf 1130537662727225452) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880279) (lf 9003056061838852423768) (lf 16577880279) (lf 16577880279))) (node (node (lf 5167489035) (lf 8264925058224903012382) (lf 5167489035) (lf 5167489035)) (node (lf 11215841098488869093392) (lf 1107970729612066824) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385289) (lf 7305649320498383061004) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 10134659219) (lf 9298113868637915480104) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371881738282) (lf 936833944711200790) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 123710025179345) (lf 135251071254566) (lf 123710025179345) (lf 123710025179345)) (lf 3244369)) (node (node (lf 303139) (lf 1008901980485648430) (lf 303139) (lf 303139)) (node (lf 15369674885) (lf 138002668585008) (lf 15369674885) (lf 15369674885)) (node (lf 15638249700) (lf 1044926379994775590) (lf 15638249700) (lf 15638249700)) (lf 11275624488))) (node (node (node (lf 1105927) (lf 7895990169053459496976) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 117661435084876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 127552476479496) (lf 14295916691) (lf 14295916691)) (lf 2072827)) (node (node (lf 918828891447050372) (lf 10603790366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864341) (lf 1130504670935449612) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 130851414065166) (lf 1810587) (lf 1810587)) (lf 3522845)) (node (node (lf 954862087049461892) (lf 7822230229749414133804) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150015983770) (lf 16846225512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 135252279214136) (lf 1990885) (lf 1990885)) (lf 3375457)) (node (node (lf 125905692598437) (lf 9298167915131978907694) (lf 125905692598437) (lf 125905692598437)) (node (lf 126458200121478) (lf 1130522266074546232) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104127639725) (lf 1107986671322202160) (lf 139104127639725) (lf 139104127639725)) (lf 11677319203))) (node (node (node (lf 11208351879) (lf 9664266256) (lf 11208351879) (lf 11208351879)) (node (lf 846771849111306380) (lf 138552827412566) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16443416725) (lf 8560036922513145774088) (lf 16443416725) (lf 16443416725)) (lf 210014640652382)) (node (node (lf 96217938911371) (lf 6641602578033813061672) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416606359) (lf 140747891376140) (lf 12416606359) (lf 12416606359)) (node (lf 6241820749) (lf 1153049057485979662) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 10134659209) (lf 1135001672419442732) (lf 10134659209) (lf 10134659209)) (node (lf 16980091061) (lf 1130531060825522212) (lf 16980091061) (lf 16980091061)) (node (lf 1908965) (lf 135254426697816) (lf 1908965) (lf 1908965)) (lf 3285391)) (node (node (lf 11342766215) (lf 7822338320538517733428) (lf 11342766215) (lf 11342766215)) (node (lf 13758980235) (lf 1071965573368102982) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 9076734934150581715000) (lf 131407344877742) (lf 131407344877742)) (lf 589859)))) (node (node (node (node (lf 548883) (lf 6346391609265000529936) (lf 548883) (lf 548883)) (node (lf 31338833158153) (lf 7896125303430559924288) (lf 31338833158153) (lf 31338833158153)) (node (lf 43435743043599) (lf 1130534362850115672) (lf 43435743043599) (lf 43435743043599)) (node (lf 134705544077493) (lf 8707908146763358076998) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11342585993) (lf 6641602572536254922782) (lf 11342585993) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 1130512367248523272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 1153035862943596552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3449251)) (node (node (lf 10035389090457605734408) (lf 8265006128515753967656) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1515701) (lf 738675560972320788) (lf 1515701) (lf 1515701)) (node (lf 778319) (lf 108862657576996) (lf 778319) (lf 778319)) (lf 3547567)) (node (node (lf 156136825651220) (lf 7896017207143898185774) (lf 156136825651220) (lf 156136825651220)) (node (lf 1441187619047669808) (lf 1071947981182058534) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577798375) (lf 1044925280483147812) (lf 16577798375) (lf 16577798375)) (lf 3506559))) (node (node (node (lf 2483134469) (lf 7084324422609508073488) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 138551351017536) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750395921) (lf 140753461534830) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913369) (lf 1153055659521900632) (lf 7986913369) (lf 7986913369))) (node (node (lf 5167489029) (lf 7822230222052832739358) (lf 5167489029) (lf 5167489029)) (node (lf 11289920812058490978322) (lf 698136016963354636) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 15101272279) (lf 8707691942095406694412) (lf 15101272279) (lf 15101272279)) (lf 3408145)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 11007123492) (lf 1548443) (lf 1548443)) (node (lf 141302345474257) (lf 14496235568) (lf 141302345474257) (lf 141302345474257)) (lf 3424597)) (node (node (lf 1351843) (lf 8265060175009817395246) (lf 1351843) (lf 1351843)) (node (lf 15302557828) (lf 138004279394352) (lf 15302557828) (lf 15302557828)) (node (lf 15638233256) (lf 7969885243834116915238) (lf 15638233256) (lf 15638233256)) (lf 810742494416699427))) (node (node (node (lf 4764803079) (lf 810727102596153360) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 14227767374) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 738665108900970504) (lf 1744981) (lf 1744981)) (lf 1711436585663037500)) (node (node (lf 43432789811215) (lf 963857187447881758) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 1130517865075179532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1826971) (lf 1153012773601722382) (lf 1826971) (lf 1826971)) (lf 3490079)) (node (node (lf 1252047976952643590) (lf 864785691287486508) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 532541) (lf 16510050422) (lf 532541) (lf 532541)) (node (lf 1892515) (lf 127556637229126) (lf 1892515) (lf 1892515)) (lf 3490145)) (node (node (lf 6641602578041397330052) (lf 864790089736650804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57730333745223) (lf 1130534360702631992) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135037413930598604) (lf 972891874627551280) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 963869282075697204))) (node (node (node (lf 13356032135) (lf 9664315408) (lf 13356032135) (lf 13356032135)) (node (lf 8707709974640019669132) (lf 698136016694919176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 972852292208689160) (lf 48934106488855) (lf 48934106488855)) (lf 1720439936224313406)) (node (node (lf 783705509597364358) (lf 774711500119310376) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16577405095) (lf 738675560569667598) (lf 16577405095) (lf 16577405095)) (node (lf 761933) (lf 135249863294996) (lf 761933) (lf 761933)) (lf 3457327)) (node (node (lf 14564139159) (lf 1008900880974069804) (lf 14564139159) (lf 14564139159)) (node (lf 4362592287) (lf 1130534359360454692) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 135255500439656) (lf 15906676901) (lf 15906676901)) (lf 3424633)) (node (node (lf 15503581351) (lf 1008905279020580916) (lf 15503581351) (lf 15503581351)) (node (lf 12249052440094493458444) (lf 1107994370387132486) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1990771) (lf 9076770962947600744504) (lf 1990771) (lf 1990771)) (lf 963882476215304259)))) (node (node (node (node (lf 1204357) (lf 7822131135164449013776) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 963875879145553984) (lf 57728186064937) (lf 57728186064937)) (node (lf 100948774286038799349235726) (lf 1130533264412213352) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1103514964915290292) (lf 8707836094666878156880) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9597722763) (lf 7822194193255813709854) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622121) (lf 1130522262853320712) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798001593970114710) (lf 8707908112678497615880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707)) (node (node (lf 114908697043081) (lf 963862685005971496) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115288703145) (lf 936833944576983060) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321375) (lf 129753378816036) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 1288081174635470870) (lf 7527136368864564609070) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 140750441922748) (lf 1107976778201088038) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911047) (lf 8707691955289546227748) (lf 16040911047) (lf 16040911047)) (lf 9663963152))) (node (node (node (lf 11074084997) (lf 94567664025616) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468488) (lf 138546787237960) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15034097868) (lf 78074452492296) (lf 15034097868) (lf 15034097868)) (node (lf 7986683961) (lf 9076897090125446414440) (lf 7986683961) (lf 7986683961))) (node (node (lf 112709673787531) (lf 7527136360068471586846) (lf 112709673787531) (lf 112709673787531)) (node (lf 1990835) (lf 10403020812) (lf 1990835) (lf 1990835)) (node (lf 761939) (lf 9002983962463372509196) (lf 761939) (lf 761939)) (lf 3162391)) (node (node (lf 5704425477) (lf 7822203208151649861676) (lf 5704425477) (lf 5704425477)) (node (lf 1564827) (lf 2056240) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 16375513136) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424599)) (node (node (lf 1351717) (lf 11677581358) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 138004682096688) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 8707836071577133973542) (lf 15906726059) (lf 15906726059)) (lf 918828892922937388))) (node (node (node (lf 2617434119) (lf 864770298527350800) (lf 2617434119) (lf 2617434119)) (node (lf 90671650296583557193433100) (lf 1135030259721961550) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564368595) (lf 8560027915313891016712) (lf 14564368595) (lf 14564368595)) (lf 141304224719085)) (node (node (lf 43432789794823) (lf 116558836432926) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702591025317) (lf 1062934733606715404) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056395) (lf 7674737325460087685134) (lf 2056395) (lf 2056395)) (lf 3227941)) (node (node (lf 10671546503) (lf 8265006130714777223212) (lf 10671546503) (lf 10671546503)) (node (lf 8389107765) (lf 747687708499165220) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 118761215164496) (lf 1876069) (lf 1876069)) (lf 3228003)) (node (node (lf 8412526040113556504708) (lf 918833285130944564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 1130538758749208632) (lf 48933703852041) (lf 48933703852041)) (node (lf 9298226494919463764140) (lf 1108004263508508720) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 105558351306816))) (node (node (node (lf 9740061023700435124228) (lf 123154966773776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 61026184060967) (lf 1130485978969063432) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426780905495) (lf 8560117987306438590472) (lf 65426780905495) (lf 65426780905495)) (lf 141304157438144)) (node (node (lf 1187857) (lf 94569274638376) (lf 1187857) (lf 1187857)) (node (lf 1107989974287270054) (lf 891797947900542990) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16980386013) (lf 90170020102166) (lf 16980386013) (lf 16980386013)) (lf 3309873)) (node (node (lf 14564139145) (lf 116559775957036) (lf 14564139145) (lf 14564139145)) (node (lf 516127) (lf 91269867372582) (lf 516127) (lf 516127)) (node (lf 1892455) (lf 135255903092846) (lf 1892455) (lf 1892455)) (lf 3375485)) (node (node (lf 31338833174565) (lf 8265105214304626065460) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980237) (lf 1044949473161969744) (lf 13758980237) (lf 13758980237)) (node (lf 16577880275) (lf 9076897063737167347768) (lf 16577880275) (lf 16577880275)) (lf 116553870327875)))) (node (node (node (node (lf 1335431) (lf 6420223621556246741008) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 7896161332227578953792) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 1130537662458789992) (lf 44535523156041) (lf 44535523156041)) (node (lf 974951) (lf 9076843033735778336848) (lf 974951) (lf 974951))) (node (node (lf 7453250302387237781643) (lf 9297933719155262193694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055115281) (lf 1071941932593037320) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332287348809) (lf 129751768203276) (lf 53332287348809) (lf 53332287348809)) (lf 3293449)) (node (node (lf 114358941237384) (lf 112161460944936) (lf 114358941237384) (lf 114358941237384)) (node (lf 516157) (lf 747682760361295894) (lf 516157) (lf 516157)) (node (lf 1585320401457348696) (lf 11140464678) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457357)) (node (node (lf 999886538786652302) (lf 105564793733166) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 138001057775664) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 8707755005684329529380) (lf 15503777959) (lf 15503777959)) (lf 954849988058832926))) (node (node (node (lf 1155205) (lf 783705504831881232) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 1135030259721961544) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 91268592222216) (lf 1728595) (lf 1728595)) (node (lf 7047159865) (lf 1153056760912593012) (lf 7047159865) (lf 7047159865))) (node (node (lf 112711552835717) (lf 105563719991326) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412517) (lf 1130494775330652172) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 91268994875406) (lf 1827037) (lf 1827037)) (lf 3375389)) (node (node (lf 14295408787) (lf 7084360466799689891884) (lf 14295408787) (lf 14295408787)) (node (lf 2056371) (lf 13959913552) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 118759604551736) (lf 843877) (lf 843877)) (lf 3440987)) (node (node (lf 88255274378863047984037892) (lf 9298113871936450363438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15436792007) (lf 891813891691561016) (lf 15436792007) (lf 15436792007)) (node (lf 68726792233005) (lf 972878680487821360) (lf 68726792233005) (lf 68726792233005)) (lf 95668450951214))) (node (node (node (lf 10134560903) (lf 79170072281104) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 9298167936022699835476) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443449557) (lf 6789149491433807593480) (lf 16443449557) (lf 16443449557)) (lf 9445872513900345131196)) (node (node (lf 96216999387275) (lf 123155906297886) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 1098963530625744908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321749) (lf 8560226076996030562318) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 14429642887) (lf 954857684640268332) (lf 14429642887) (lf 14429642887)) (node (lf 12953559221) (lf 891802896575283236) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 17181573200) (lf 7315693605) (lf 7315693605)) (lf 3342697)) (node (node (lf 88859811084653856798556166) (lf 1008905279020531764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1130522267014070342) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 140753461166128) (lf 7449731119) (lf 7449731119)) (lf 112155286896707))) (node (node (node (lf 9740205152083120300038) (lf 6641584558137745408030) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 91277957943850287122169870) (lf 1130493675550572552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038389123694614) (lf 8560181037701221892104) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162371)) (node (node (lf 26939175854089) (lf 783718699374067752) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989973884518550) (lf 972862741193359374) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1826911) (lf 127553416003606) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 972878684649324680) (lf 9298122878036193493036) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564847) (lf 1130512369261789222) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 17181884534) (lf 7047274535) (lf 7047274535)) (lf 3473789)) (node (node (lf 26940786663433) (lf 138550545711156) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738445) (lf 1130534362313244752) (lf 14832738445) (lf 14832738445)) (node (lf 8389566517) (lf 8707800060372300988486) (lf 8389566517) (lf 8389566517)) (lf 14227767363))))) (node (node (node (node (node (lf 548871) (lf 15033172035) (lf 548871) (lf 548871)) (node (lf 31339370061861) (lf 1135012667535720512) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523106831) (lf 1044953871208480856) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664461525) (lf 8781623065464292442182) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731907717) (lf 92369580261406) (lf 9731907717) (lf 9731907717)) (node (lf 1071952929991475342) (lf 828747552714588168) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 8560226073697495678984) (lf 119311441649815) (lf 119311441649815)) (lf 3260675)) (node (node (lf 44533509398541) (lf 8264952085320225423400) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543145) (lf 1098963530759962638) (lf 4362543145) (lf 4362543145)) (node (lf 6376054863) (lf 91270471270436) (lf 6376054863) (lf 6376054863)) (lf 3473729)) (node (node (lf 1269899) (lf 7527082325669036064814) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 1044926383417786406) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798631) (lf 1153012775078117412) (lf 7986798631) (lf 7986798631)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 9297915697060171284496) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 117660629778496) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412305) (lf 1130537662861443182) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781975) (lf 9076843038133824847960) (lf 16577781975) (lf 16577781975))) (node (node (lf 3020038157) (lf 95668115193886) (lf 3020038157) (lf 3020038157)) (node (lf 11215908654132681310224) (lf 1130538755527983112) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510288969) (lf 7674584201973245181964) (lf 6510288969) (lf 6510288969)) (lf 3293453)) (node (node (lf 14161191059) (lf 117659019165736) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 1044920335768289302) (lf 1564861) (lf 1564861)) (node (lf 141302345490649) (lf 12348489776) (lf 141302345490649) (lf 141302345490649)) (lf 3277139)) (node (node (lf 319523) (lf 11677532206) (lf 319523) (lf 319523)) (node (lf 15302557900) (lf 118757658394672) (lf 15302557900) (lf 15302557900)) (node (lf 128108541542568) (lf 140748628820006) (lf 128108541542568) (lf 128108541542568)) (lf 783720896249823267))) (node (node (node (lf 1006706695) (lf 95667175669776) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 16309215443) (lf 135249057988616) (lf 16309215443) (lf 16309215443)) (lf 2056435)) (node (node (lf 918828891648401540) (lf 1134993975838048286) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987297813) (lf 891797947766325260) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 135249460641806) (lf 1827027) (lf 1827027)) (lf 3359007)) (node (node (lf 1237015) (lf 7896017206044386557996) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 15838961772) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 17181376568) (lf 1876131) (lf 1876131)) (lf 3408225)) (node (node (lf 99517145063557) (lf 138550143057966) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933703852103) (lf 1044936279022436408) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127590605) (lf 936857579513495600) (lf 139104127590605) (lf 139104127590605)) (lf 11677491246))) (node (node (node (lf 13355835527) (lf 1134986279256653840) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674276) (lf 138553498501216) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406036) (lf 1153012773199069192) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 210014640652350)) (node (node (lf 96217938911367) (lf 7084324435803647606824) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819308695) (lf 698139315632504846) (lf 12819308695) (lf 12819308695)) (node (lf 8389369941) (lf 1153052356020912142) (lf 8389369941) (lf 8389369941)) (lf 3391789)) (node (node (lf 12416376981) (lf 112161729380396) (lf 12416376981) (lf 12416376981)) (node (lf 16980091053) (lf 1062939682415673380) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 17181638744) (lf 15638241445) (lf 15638241445)) (lf 3309935)) (node (node (lf 15503532199) (lf 8265060178308352278580) (lf 15503532199) (lf 15503532199)) (node (lf 128656552321162) (lf 1130534361642156102) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040935598) (lf 8560262128882793775160) (lf 16040935598) (lf 16040935598)) (lf 1335368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6641539514444890226704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 8265060184905422045248) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197556239) (lf 1130537661385048152) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135041812513980628) (lf 8781695123058330501190) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 756683911430455428) (lf 7084324430306089467934) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189365801) (lf 936833943771676680) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061571222) (lf 8560262102494514708488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3482023)) (node (node (lf 79724190736521) (lf 105564391079976) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526441) (lf 747682760227078164) (lf 12953526441) (lf 12953526441)) (node (lf 6375989279) (lf 114360215797796) (lf 6375989279) (lf 6375989279)) (lf 3162439)) (node (node (lf 156136825651212) (lf 8264952088618760306734) (lf 156136825651212) (lf 156136825651212)) (node (lf 1441187618913452080) (lf 1130534359494672422) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257863) (lf 1062939679261065252) (lf 15638257863) (lf 15638257863)) (lf 3539327))) (node (node (node (lf 2483200005) (lf 774698305577123856) (lf 2483200005) (lf 2483200005)) (node (lf 828755251310133384) (lf 13690830920) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750363153) (lf 1108019659154571380) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913337) (lf 1153056759033544792) (lf 7986913337) (lf 7986913337))) (node (node (lf 5167751181) (lf 7896017198347805163550) (lf 5167751181) (lf 5167751181)) (node (lf 1482931) (lf 698139315498287116) (lf 1482931) (lf 1482931)) (node (lf 15101272277) (lf 8707754992490189996044) (lf 15101272277) (lf 15101272277)) (lf 3457297)) (node (node (lf 3556941843) (lf 6641611587432091074604) (lf 3556941843) (lf 3556941843)) (node (lf 2056381) (lf 11141341222) (lf 2056381) (lf 2056381)) (node (lf 141302345441489) (lf 15570108464) (lf 141302345441489) (lf 141302345441489)) (lf 3539285)) (node (node (lf 1368227) (lf 112161863598126) (lf 1368227) (lf 1368227)) (node (lf 125358554316932) (lf 129752774836272) (lf 125358554316932) (lf 125358554316932)) (node (lf 7449976939) (lf 7969930279830390702118) (lf 7449976939) (lf 7449976939)) (lf 810742501865848876))) (node (node (node (lf 1543626759) (lf 810727102998806544) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 1008923970718318670) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327403610133) (lf 6789140484234552836104) (lf 64327403610133) (lf 64327403610133)) (lf 1711436585662906428)) (node (node (lf 43433863553039) (lf 1008893184392675358) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973740197) (lf 972862741059141644) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728715) (lf 1071934784022118414) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 10671546515) (lf 864785691690139692) (lf 10671546515) (lf 10671546515)) (node (lf 8389140541) (lf 16846340214) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 134153707094086) (lf 1990891) (lf 1990891)) (lf 3514795)) (node (node (lf 8412526040113757855906) (lf 7896071253637961613364) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933166964745) (lf 1098979474550980664) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135037413930598572) (lf 1044949469739221040) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 12080021539))) (node (node (node (lf 7305658333200028598407) (lf 1134986279256702992) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 1130481580922486792) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254295) (lf 1044909887320358920) (lf 65426915254295) (lf 65426915254295)) (lf 141304224555201)) (node (node (lf 783713206245908618) (lf 7822194198753371848744) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16577405079) (lf 1130493675953225742) (lf 16577405079) (lf 16577405079)) (node (lf 1024093) (lf 7305739396888977145876) (lf 1024093) (lf 1024093)) (lf 3178801)) (node (node (lf 12416360585) (lf 11543363628) (lf 12416360585) (lf 12416360585)) (node (lf 532543) (lf 1098968479434702884) (lf 532543) (lf 532543)) (node (lf 2007269) (lf 17181769832) (lf 2007269) (lf 2007269)) (lf 3449251)) (node (node (lf 8486285992611741450374) (lf 12080234548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 1130538759688732742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986896979) (lf 8707908139066776682552) (lf 7986896979) (lf 7986896979)) (lf 13690830883)))) (node (node (node (node (lf 1335429) (lf 86871082516496) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 1008911876090347584) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 1071984265065775208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041811574325428) (lf 8781623070961850581072) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 11476770955) (lf 7895981169550786134046) (lf 11476770955) (lf 11476770955)) (node (lf 26941189333009) (lf 1044920334828765192) (lf 26941189333009) (lf 26941189333009)) (node (lf 1777753) (lf 1153049057083326472) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 79724123619464) (lf 1008898681950765096) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526453) (lf 1044920335634071572) (lf 12953526453) (lf 12953526453)) (node (lf 14967038111) (lf 134151425392676) (lf 14967038111) (lf 14967038111)) (lf 3457353)) (node (node (lf 1288081174635470862) (lf 864786791201767470) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 140750441922744) (lf 1130538757541249062) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911015) (lf 9002839860469435924516) (lf 16040911015) (lf 16040911015)) (lf 9664225296))) (node (node (node (lf 1122437) (lf 9297933711458680799248) (lf 1122437) (lf 1122437)) (node (lf 1044936279962452104) (lf 14227767368) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027423888) (lf 6124958618387998687240) (lf 14027423888) (lf 14027423888)) (node (lf 7852597337) (lf 1153055660595642472) (lf 7852597337) (lf 7852597337))) (node (node (lf 95117487743109) (lf 7822284265248361283614) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 738675560435449868) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 8707908114877520871436) (lf 761931) (lf 761931)) (lf 3211543)) (node (node (lf 5704687637) (lf 7895990184446622285868) (lf 5704687637) (lf 5704687637)) (node (lf 2056383) (lf 12349300792) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942032) (lf 16509747248) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490135)) (node (node (lf 29140078370853) (lf 7896161322331974303790) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 138005084799024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 1153049059096592422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 94568939372588))) (node (node (node (lf 4764917767) (lf 7822284257551779889168) (lf 4764917767) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 16912449614) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16443416787) (lf 8707601867903835865096) (lf 16443416787) (lf 16443416787)) (lf 141304224719037)) (node (node (lf 43433863667727) (lf 9298113863140357341214) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 1130533258238197772) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 7969885230639977381902) (lf 1663131) (lf 1663131)) (lf 3260709)) (node (node (lf 1302679) (lf 105564659515436) (lf 1302679) (lf 1302679)) (node (lf 499757) (lf 1130494776941264932) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 127557308317776) (lf 7315726437) (lf 7315726437)) (lf 3178857)) (node (node (lf 1368103) (lf 98961281581108) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 936857584546742342) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413527748780) (lf 1062977062656868400) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 12885426211))) (node (node (node (lf 9740205138888510980100) (lf 138548129792016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060943) (lf 10402988040) (lf 61026184060943) (lf 61026184060943)) (node (lf 103367511432038939215151174) (lf 8707691939896383438856) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304157438144)) (node (node (lf 9346855575561) (lf 9297933724652820332584) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287270038) (lf 1130512367651176462) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14832804045) (lf 108861718052886) (lf 14832804045) (lf 14832804045)) (lf 3195187)) (node (node (lf 101165137297544) (lf 9298113870836938735660) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581247) (lf 137999849750566) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 17181818990) (lf 7449944167) (lf 7449944167)) (lf 3391869)) (node (node (lf 22542605918217) (lf 117659824472116) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906513101) (lf 1130531063778312272) (lf 15906513101) (lf 15906513101)) (node (lf 9224480056519836713138) (lf 1153055657374416952) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 639043)))) (node (node (node (node (lf 1204363) (lf 6641584550441164013584) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 8265096213702441074752) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412365) (lf 1108013062084804712) (lf 53331750412365) (lf 53331750412365)) (node (lf 974935) (lf 1153049061915164752) (lf 974935) (lf 974935))) (node (node (lf 1155085) (lf 7084333437505344225310) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 1130534357481406472) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288983) (lf 135249326424076) (lf 6510288983) (lf 6510288983)) (lf 3326217)) (node (node (lf 114358941221000) (lf 1008898681950814248) (lf 114358941221000) (lf 114358941221000)) (node (lf 499755) (lf 85222217875478) (lf 499755) (lf 499755)) (node (lf 1585320401457348688) (lf 118758396592166) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359055)) (node (node (lf 999903581552459926) (lf 9298023799943902789678) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 108862053597232) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 8560262117887677497380) (lf 1908841) (lf 1908841)) (lf 963857187447791646))) (node (node (node (lf 11074183301) (lf 7527055287578597376016) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 16912449608) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 9127198728) (lf 5839167571) (lf 5839167571)) (lf 1693418338862825560)) (node (node (lf 918813498284261508) (lf 9298023791147809767454) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 85221546786828) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810643) (lf 9529851918) (lf 1810643) (lf 1810643)) (lf 3391773)) (node (node (lf 12147925125) (lf 810742495758942252) (lf 12147925125) (lf 12147925125)) (node (lf 1400987) (lf 14496784472) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 127555697705016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490139)) (node (node (lf 88255274414891845003001860) (lf 8265105211006091182126) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14362927238) (lf 1130512370469748792) (lf 14362927238) (lf 14362927238)) (node (lf 13429788191944845590572) (lf 1044936275599491120) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 918829986595848227))) (node (node (node (lf 11208302727) (lf 954842291477479440) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 138552693194836) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564368533) (lf 7305658325498614562824) (lf 14564368533) (lf 14564368533)) (lf 9445872513900345000124)) (node (node (lf 87420906365063) (lf 9298167906335885885470) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002839869819446395028) (lf 1130537656284774412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321741) (lf 8560262105793049591822) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 1761431) (lf 963864884029227052) (lf 1761431) (lf 1761431)) (node (lf 12953559213) (lf 1130512369127571492) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 127557845188696) (lf 7852564517) (lf 7852564517)) (lf 3195245)) (node (node (lf 10847144904496058220550) (lf 12080185396) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 1044943975603830854) (lf 5302231115) (lf 5302231115)) (node (lf 13503516619794991923246) (lf 140753863868464) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 5235081283))) (node (node (node (lf 9740205152083120300036) (lf 7084306415907579953182) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 91277957943849737030778894) (lf 747682759421771784) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748167) (lf 8707754990291166740488) (lf 119311441748167) (lf 119311441748167)) (lf 3187075)) (node (node (lf 44531361898505) (lf 7822203205952626606120) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 1044920335231418382) (lf 1515577) (lf 1515577)) (node (lf 6510338135) (lf 135249997512726) (lf 6510338135) (lf 6510338135)) (lf 3522875)) (node (node (lf 118759605059720) (lf 123156845821996) (lf 118759605059720) (lf 118759605059720)) (node (lf 1564831) (lf 936839992360697894) (lf 1564831) (lf 1564831)) (node (lf 7986864231) (lf 747687701318516772) (lf 7986864231) (lf 7986864231)) (lf 3506557)) (node (node (lf 57727649128487) (lf 105558351347776) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480269) (lf 1098992668690514000) (lf 15906480269) (lf 15906480269)) (node (lf 7852433461) (lf 8781587036667273412678) (lf 7852433461) (lf 7852433461)) (lf 14362001475))))) (node (node (node (node (node (lf 155659) (lf 16912449603) (lf 155659) (lf 155659)) (node (lf 26940786647049) (lf 918839882334961728) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 1130531064315183192) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461493) (lf 9002983994349209714758) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 92918464454789) (lf 9297915704756752678942) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260750) (lf 1130504670667014152) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 8707800026287440527368) (lf 135804116066455) (lf 135804116066455)) (lf 3326211)) (node (node (lf 44533509398537) (lf 98967321215016) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953526453) (lf 1107970730014720014) (lf 12953526453) (lf 12953526453)) (node (lf 778327) (lf 11006246948) (lf 778327) (lf 778327)) (lf 3506497)) (node (node (lf 156134677839884) (lf 810743595673223214) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047702584) (lf 1130531060959739942) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 828752495148138532) (lf 6912794663) (lf 6912794663)) (lf 3441023))) (node (node (node (lf 2483101701) (lf 6420241635954756255760) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 123158187999296) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750395977) (lf 1108016360619688046) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805928259798) (lf 1153049062452035672) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5167521805) (lf 7084360459103108497438) (lf 5167521805) (lf 5167521805)) (node (lf 11215908654132547092496) (lf 140747891343368) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709622509781) (lf 891789696731316236) (lf 123709622509781) (lf 123709622509781)) (lf 3162383)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 1071941933532561430) (lf 1548467) (lf 1548467)) (node (lf 141302345490641) (lf 13288128560) (lf 141302345490641) (lf 141302345490641)) (lf 3342675)) (node (node (lf 352291) (lf 1135002771931070510) (lf 352291) (lf 352291)) (node (lf 14228750468) (lf 138003205521456) (lf 14228750468) (lf 14228750468)) (node (lf 128108541542568) (lf 8560118003799113007142) (lf 128108541542568) (lf 128108541542568)) (lf 783720904101576748))) (node (node (node (lf 1543577607) (lf 9297942718657935556624) (lf 1543577607) (lf 1543577607)) (node (lf 26941055131685) (lf 138552156323916) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 17180983304) (lf 14430134419) (lf 14430134419)) (lf 2056427)) (node (node (lf 1171471) (lf 112160789856286) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1130512367516958732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827019) (lf 17181032462) (lf 1827019) (lf 1827019)) (lf 3408159)) (node (node (lf 47830836371475) (lf 8264952087519248678956) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575925) (lf 15973179502) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 114362497499206) (lf 1925351) (lf 1925351)) (lf 3440993)) (node (node (lf 99517413499013) (lf 864790089333997620) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 1130531062167699512) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590573) (lf 972886377069330480) (lf 139104127590573) (lf 139104127590573)) (lf 98960878886964))) (node (node (node (lf 11208417415) (lf 112159850332176) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 698134917183275016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 891787497708060680) (lf 1761367) (lf 1761367)) (lf 210014640521278)) (node (node (lf 6420178585566483398790) (lf 774711499716657192) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577454265) (lf 698140415144149006) (lf 16577454265) (lf 16577454265)) (node (lf 761941) (lf 90169885884436) (lf 761941) (lf 761941)) (lf 3457325)) (node (node (lf 12416376969) (lf 954857684640317484) (lf 12416376969) (lf 12416376969)) (node (lf 1564735) (lf 1130533259848810532) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 130857453863016) (lf 16443613413) (lf 16443613413)) (lf 3482023)) (node (node (lf 127004935774343) (lf 112162266251316) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679437) (lf 1098987171132375110) (lf 1679437) (lf 1679437)) (node (lf 16040902830) (lf 8707836081472738623544) (lf 16040902830) (lf 16040902830)) (lf 589891)))) (node (node (node (node (lf 1106053) (lf 7084261372214724771856) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 112163071557696) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197523471) (lf 1108004265991782488) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041812513980596) (lf 1153049061244076102) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1006739467) (lf 774706002158518302) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 1130517864806744072) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076770979996205891734) (lf 8707836055084459556872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795)) (node (node (lf 114908697059469) (lf 9298023796645367906344) (lf 114908697059469) (lf 114908697059469)) (node (lf 1581241) (lf 891797948303196180) (lf 1581241) (lf 1581241)) (node (lf 778271) (lf 118758262374436) (lf 778271) (lf 778271)) (lf 3227975)) (node (node (lf 1279072875734794252) (lf 98967723868206) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 106115624304824) (lf 1098969578946330662) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 140748494602276) (lf 15638257831) (lf 15638257831)) (lf 774708755769425936))) (node (node (node (lf 9463472261) (lf 774698305979777040) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468516) (lf 117653516173384) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12396576851988690042896) (lf 1130538762775740532) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986815065) (lf 1153051262549065832) (lf 7986815065) (lf 7986815065))) (node (node (lf 81000834017446539126980612) (lf 8264952079822667284510) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 1130484879725854732) (lf 12148170899) (lf 12148170899)) (node (lf 123159866687700) (lf 9002902897670079692812) (lf 123159866687700) (lf 123159866687700)) (lf 3195157)) (node (node (lf 5704425491) (lf 7084333445201925619756) (lf 5704425491) (lf 5704425491)) (node (lf 1564851) (lf 16845684774) (lf 1564851) (lf 1564851)) (node (lf 9445746397716005191888) (lf 15838576688) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359063)) (node (node (lf 1400995) (lf 963865983540903982) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 138004547862576) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1153035864956862502) (lf 7449960523) (lf 7449960523)) (lf 810742495423397932))) (node (node (node (lf 2617368583) (lf 98965710602256) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 14362001486) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308438262711230546) (lf 7305649318299359805448) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1711436585126035516)) (node (node (lf 43432789794827) (lf 10603839518) (lf 43432789794827) (lf 43432789794827)) (node (lf 103916265447589) (lf 1044920335097200652) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056403) (lf 140747018207246) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 1237139) (lf 7822284272944942678060) (lf 1237139) (lf 1237139)) (node (lf 4094074925) (lf 2097307) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 135253218738246) (lf 1925283) (lf 1925283)) (lf 3539297)) (node (node (lf 8412490009117514285188) (lf 8265006135112823734324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259986953) (lf 1130537659237564472) (lf 57729259986953) (lf 57729259986953)) (node (lf 1067481769849749676) (lf 1044953867785797680) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 12080144436))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 698139315229851656) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 1062924286098276360) (lf 47834326425623) (lf 47834326425623)) (lf 17249042656)) (node (node (lf 783713206245908614) (lf 7895981175048344272936) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16577257623) (lf 747682759824424974) (lf 16577257623) (lf 16577257623)) (node (lf 15101305045) (lf 8560181044298291658772) (lf 15101305045) (lf 15101305045)) (lf 3211569)) (node (node (lf 14563844233) (lf 7896161321232462676012) (lf 14563844233) (lf 14563844233)) (node (lf 4228243487) (lf 1107975678689460260) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 135255768875116) (lf 16443547813) (lf 16443547813)) (lf 3187075)) (node (node (lf 1384489) (lf 8265096207105371308084) (lf 1384489) (lf 1384489)) (node (lf 14027432139) (lf 972891879123910736) (lf 14027432139) (lf 14027432139)) (node (lf 16577896691) (lf 9003056044246666379320) (lf 16577896691) (lf 16577896691)) (lf 13690830915)))) (node (node (node (node (lf 1138823) (lf 9297870661063897497616) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 12885540928) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644899552838074382) (lf 1130534363923857512) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023543) (lf 9076770976141740277840) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 8264916051025648255006) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622097) (lf 1130531058946473992) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332287348821) (lf 90169349013516) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 936828446616682632) (lf 11274879016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416622761) (lf 1130533258775068692) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 135250937036836) (lf 1843297) (lf 1843297)) (lf 3244363)) (node (node (lf 10551960982613777367054) (lf 7896071250339426730030) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140750441906360) (lf 140748629696550) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781959) (lf 7969885242734605287460) (lf 16577781959) (lf 16577781959)) (lf 864777994370547742))) (node (node (node (lf 10000375941) (lf 6641611572038928285712) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 14362001480) (lf 3154485291) (lf 3154485291)) (node (lf 123159329734800) (lf 6124994647185017716744) (lf 123159329734800) (lf 123159329734800)) (node (lf 7852597305) (lf 1153056760107286632) (lf 7852597305) (lf 7852597305))) (node (node (lf 112709673787525) (lf 7896071241543333707806) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 1130493675819008012) (lf 31339638579221) (lf 31339638579221)) (node (lf 680011) (lf 9003074034455920082956) (lf 680011) (lf 680011)) (lf 3227927)) (node (node (lf 10182981059645083369476) (lf 8264925065921484406828) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466539) (lf 13288824902) (lf 1466539) (lf 1466539)) (node (lf 1153045214564909264) (lf 2097200) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359067)) (node (node (lf 88253503491431971867082756) (lf 8265096203806836424750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 138005219033136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 1153052357631524902) (lf 1941613) (lf 1941613)) (lf 11543273516))) (node (node (node (lf 4765048839) (lf 105562780467216) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 117661971955796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916693) (lf 1153011673687425032) (lf 14295916693) (lf 14295916693)) (lf 141304224653533)) (node (node (lf 81605370723237347941498886) (lf 8265105202209998159902) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 6936804533563976614036) (lf 1071941932861472780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956932425629850) (lf 8560181040999756775438) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309861)) (node (node (lf 14429708439) (lf 9298023798844391161900) (lf 14429708439) (lf 14429708439)) (node (lf 8389107757) (lf 90170355744804) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 130855843250256) (lf 7852597349) (lf 7852597349)) (lf 3211625)) (node (node (lf 10846892702916925472774) (lf 954862082686779444) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57730333745161) (lf 1130517868967493702) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1108013059601662000) (lf 1957999) (lf 1957999)) (lf 12885450816))) (node (node (node (lf 79791760605864921497911300) (lf 6346436652957855711262) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810447) (lf 16845438984) (lf 61026049810447) (lf 61026049810447)) (node (lf 103367511432038939215151126) (lf 7674737322161552801800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248813248)) (node (node (lf 26939175854093) (lf 7084333443002902364200) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107986675349635222) (lf 936833944174329870) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16980353237) (lf 114359276273686) (lf 16980353237) (lf 16980353237)) (lf 3424565)) (node (node (lf 118757323341960) (lf 8265105209906579554348) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953575599) (lf 1130504672680280102) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 135256305746036) (lf 7986815079) (lf 7986815079)) (lf 3416479)) (node (node (lf 57727112241189) (lf 123157382692916) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027432077) (lf 1130533262801600592) (lf 14027432077) (lf 14027432077)) (node (lf 2007157) (lf 7969930297422576746566) (lf 2007157) (lf 2007157)) (lf 138546787237955)))) (node (node (node (node (lf 729663413244969092) (lf 7084306408210998558736) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 101716168335497) (lf 116561118134336) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523155985) (lf 1130538761970434152) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986896983) (lf 8707908156658962727000) (lf 7986896983) (lf 7986896983))) (node (node (lf 1140957195) (lf 783713201413275678) (lf 1140957195) (lf 1140957195)) (node (lf 35737416572945) (lf 1098963530357309448) (lf 35737416572945) (lf 35737416572945)) (node (lf 5973401673) (lf 17181016076) (lf 5973401673) (lf 5973401673)) (lf 3178765)) (node (node (lf 1543675923) (lf 11274928168) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 891797948437413910) (lf 516147) (lf 516147)) (node (lf 1585320401457315920) (lf 127554489745446) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457359)) (node (node (lf 999903581552459918) (lf 95662746697774) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15369674957) (lf 138001997414448) (lf 15369674957) (lf 15369674957)) (node (lf 7047028777) (lf 8707908128071660404772) (lf 7047028777) (lf 7047028777)) (lf 10603749406))) (node (node (node (lf 1220741) (lf 783705505234534416) (lf 1220741) (lf 1220741)) (node (lf 11745452171) (lf 13690847308) (lf 11745452171) (lf 11745452171)) (node (lf 102158438002440724053245970) (lf 108860778528776) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1693418338862694456)) (node (node (lf 7527046280383705464964) (lf 86866653675550) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 137998104920076) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 114358739402766) (lf 1810635) (lf 1810635)) (lf 3473693)) (node (node (lf 14295408773) (lf 7527082324569524437036) (lf 14295408773) (lf 14295408773)) (node (lf 2056363) (lf 16846094424) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 130854232637496) (lf 1892581) (lf 1892581)) (lf 3539291)) (node (node (lf 99517413531813) (lf 117659421818926) (lf 99517413531813) (lf 99517413531813)) (node (lf 15436669062) (lf 936849887965347896) (lf 15436669062) (lf 15436669062)) (node (lf 13429720636300764741676) (lf 1062950674377408560) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 918829986596020270))) (node (node (node (lf 13355786375) (lf 963849490866438160) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 123159664394326) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443482325) (lf 7674593206973476683784) (lf 16443482325) (lf 16443482325)) (lf 9445872513899808129212)) (node (node (lf 96216999387271) (lf 138549069316126) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 1107970729880502284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 8707836058382994440206) (lf 8389402717) (lf 8389402717)) (lf 3260711)) (node (node (lf 10671546503) (lf 1008900880974020652) (lf 10671546503) (lf 10671546503)) (node (lf 16980123837) (lf 972867689868099620) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 130856380121176) (lf 15906709733) (lf 15906709733)) (lf 3244397)) (node (node (lf 11745435815) (lf 1135006070465953844) (lf 11745435815) (lf 11745435815)) (node (lf 99740291179273090748661770) (lf 1130531063107223622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040935654) (lf 7969930289725995352120) (lf 16040935654) (lf 16040935654)) (lf 116553870278723))) (node (node (node (lf 9731907719) (lf 756691603649003550) (lf 9731907719) (lf 9731907719)) (node (lf 131403384938639) (lf 1130494775062216712) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 8781541966586139164680) (lf 119311441748119) (lf 119311441748119)) (lf 3195139)) (node (node (lf 44533509398543) (lf 7895990182247599030312) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737953542185) (lf 1130531059349127182) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338127) (lf 17181098006) (lf 6510338127) (lf 6510338127)) (lf 3350935)) (node (node (lf 118759605043336) (lf 9298167914032467279916) (lf 118759605043336) (lf 118759605043336)) (node (lf 12819226783) (lf 1130517866820010022) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 6789149506826970382372) (lf 7449927751) (lf 7449927751)) (lf 3539325)) (node (node (lf 31338833174537) (lf 963875879145504832) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 1130537660848177232) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329169461) (lf 1153035867104346182) (lf 68727329169461) (lf 68727329169461)) (lf 1135024762163740739))))))
set_option maxRecDepth 524288 in
private def p26017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbc23adc6ff0eb506ee0d1802b04a206ea05fc093017d14e632186728a6f14e425d85368dfb0c8c38586fc9e570bb42454f298a2614c2793c093017936f604980e89b7736ec6de470d80961c32714c377071d37ce2c383b587320ed26f5cdf30c6e18d46f54df39be618ec7144f258b26177a791c39900ae0eda790c2ad06853c7e316862b1bc93c76195833d04c53c6e0ee847f8bce1a52093c12708fe1122780c3c91e013c6610f859500ba07b278bc26f0bc93c5603b86d18da21dc434b46f18ed21bc2789c5a103b6179c3aa4f118ede1bb2780cf011e2201da386c399076a01dc3868f118ede1a52787cbb50c522eda786cbff1e1718a46014f0987aa0f1c5454f07880a216a395c44f0ef21db43954f05806a0eaa781c5510c8a17cc26b4f01834a1b640ee4e5f8ace194c2e583fd1cbe17323bac5890b491dae1b483848d131dd434487450a351a2e345876a9dff1dbc3864efd9dfa3bfc68f81f11a213bfe10481fd1a093bf66838d2d03ee346a77dc1a30375192e1a9864a9df316242d14ef7835a16542a84ef5820e218a779cb4b167a18bc5a04ef18d461b4a72fc67106ba17947428e5f1d4608e430782d304c50316304865c8183030400880c49cdb0df47364ee59dca146a777c36f01aa0652776c6050c021542775c61d0cc53ba61ab85bb0c9d3b9e28e8ee587123afe3a5874d0e0d06760c0819c8cbf13e432f4397835600cc2b782d3044a07421cac397064a0e52340c03f074d19fe00686810cfd121e03484869baf14746e9c6691b8739243a14487890e3afa6decdcf1b7a18cc6eb4dbb9b8636ec3188dd29b8718ec3178dc29dc7158c1d24edf8096040476f8d269dc315640dd4edf820201240218ec71a353b7617a848d055a11040a1445f88aa117c26b4e1b85660d0a70bc4f507fd378e15682f29bbf385c6ef8de10c5e378a70bce171c2218cc70d4e178c7618c470b4edb8356010400f4ed98882135a76bc23904c51abe3b886ae8ec31dbc3b04b0196062c0426b4ed58ae201041d44ed38ee21b42768c48507793b3e2c683be9d9b12141e0409b830a026a765c59b05053b160e0801e8d8b3b143624e698bae0a1a364c4130d1a1b2238fce690e3d3b262d885de9d8f166c1df4ec58f061d0a761c13b027e007a760c239050d3afe2cb83c29d7b166c1e146a38ed21a8a38ec7830e391ac63b186b08ebf1da43af4ebb8c86197a75cc7430e5f1e0c3974eb78d7a1d12346c68d0e3d1b963bb86e49d6b395c3a247358e9a1cd2349c68b0e65067e0c0818501d103be218841901de067c34947818bca34c2375c36d06e22642349c86314622694066850b06e2176c33487810f121a4c34687010ee61bac38f8415096a3ad4501829704f60c741c44eb58cda28f47598e4313b93ace2fd83530c993ac637b876d0ef13abe2c885de9d5b08e41414e998b16168a74bc5610c1e15242d145ab8b5618d431b8d3a8b5734f431c8d5c8b5316a429f85aa9a4b35046b0863b1ad1067e692866d01de10c4296852709e2067a742c5490a9a177a3f2c53f0a82177a365c38d0ef91b060c6864f013a16dc750468f8b1216a20cfc863146228f42858359033e3a644618373032a1b1436586930d1e1dcc3c58e711d16199c4ee83071d2d067e1ac84ed030206740cf80e31d0a1f943be868f0d82063404e80a512c20d741fa8ea08fcb0d643f28e710bee17e451a83a1003e049c09184649d57199c754ce490ee53a9e3c28ea59cae3a2a751c35d071d3a2e1a88e8a9d3f0d7474dc319071d390e18a8e429d270bec19b828a836306bc0d883429a4b280c0778431069634947498e9b047228c448b850b06da0fe44ee8301070e1c0434987810cd2175c74ec1df050534ce74e83869a4b13c4296843101de19c46928d330caa194c4318e9f013a02944b08ea1847209a274fc3f719313a7671f86689a4b17dc7488e9b1a4a18d46954e9b90c60a744b04d259a4a34b274cc8631462032c4614e978c5a18ac69d4e9587c6135a692c5f70c8634ac31c862b1a4a34d42c585a90b4608842a0855f0bbe198419482829d270a7c4314e918c860d942e486609d1f18ac3148d5c9d1b0164046801101d13a2e27685fb0c993a2638186bd8eee1af21fcc361047206fc74383f904c93a1e0df836104c53a16072819e9d07126421e84509d030e8400f4e7f8316193409585f708c939f61568e7b84720d841a14e7989da062a73bce570e0539d642d80d5102139ce188817c9ce313b43264e6f828205fa736c18102aa0672735c56d0755179e3b786d881df10c4431837d01dd17962f285470bcd03be1b38a311186032c28681950d961a3c3c580ee8ea30a5c1c440ef86ce19a42ed837b134903b6076801701dd1c263c683850d231a44384467d8cfa1d4429e4e698ece1e22733c311010605640be4e658cd209ec3c48e638ece1baa730c50f0cd1397e1bb86709cbb048c00f4e5b8302067a72cc44108c9395e3bb87749cab0654729c7011ca31e0c3624e4f832a39363c58e4b8e9a1b2a724c7830f01391e1c7832705e539161898e4386b60e3a720c3891c7f1e043c187008d570da41a5828f07120294383818d071b1a3c3604109814a063408486bd0eee1aaa1c5c4ff0a390c6e1c6831b071538f6270834b03151486281836b0325147e29084b10a3d16d62da833d09ad) (q (ReplayFast.packedGroup 6 0x3ef47df808b1a1224447758d109f7f01740288d0d080a02340f78d111a0e15e407f8fb49f7b05cc7de4eeb8426341a679ccb91cbe1d4c7758cf31a193ef66868d091a223414100857b009e077437087111f62342a7ddc22300ba02327dcc2b102511a0e35486829a1f131c2984cf399e6342c687840508d628ba650cca11971345636684b899cf27546848ce705863452650ce5f19413c1e289819a99433434650875302323c1a7dbc11f00523c6e047867e9e0f3c1c6854ee188c639aa72fc05f07791d4e7708eeb0ea6020c02e8e5f02e63dc42c582f69cbf1d4c02f8e5f1a191d4e7708f671dc2158c775875302e63a6417b47539dc234343a98e5e9dc3343478d805f1dc13ece5ad8b5d09ad3a4e1bd8e92994332e407f80f919413bae7758fb29f6b0ed43878eff0e461d5421785a107ce154c1d44fb382ce342278dcf1b1a193e8e2bc83b49e97013c138857b03b53c7e2c983c29dd7016c1de8eeb1e963c7a7bbcdf31ebf3d6c7b04f4b85fa343465c8d0b080a3d347b182dd1a2a339c16189ec9e3f3c7c6864f478abe168a15bc249056e0c8a78fceeb00b60ef46878cb91cbe342c2028a2f08d2345c78f891105de341479ac1f91a0d3c7e0f782231e253bae0b48eea9e370ef47704f139972342c6828d0700a2161c13886e38dc637ca780c56907513bae687863b1a213b8668883c71a15397e68783c51a15396e7d8858704e21b8a692ce850c4d33263f28ef88f073a147d147778a26396a3b8c7e50b451dbe2c48ec88edb10142018cc88ed3035c7a381da8dc71c4c37181da8ecf16540f647638d6200323a9c58d078516162c28f008e9b07fc78d410986aa04223a5c57b1e251d062c88f348e7f16c472f45b58c8e16d22d5c5ab1a491cf60248f5e8e73015c7bb473787323d2a393c6291e3d1c960d18ee0818b190c062470b8a0e3baa0dcc1a3037106de0d181b6837b068c0de41d7834a075a0edc1a503b507660d281d887670e641d943b987320ee2366c70b0d991b0e38586c28e2f1d3438b46ff8e9a1d2a343c6ff0d0d1a7637f869c8d0b1d0434247118e821c42352c7410d491c6e3b3871a8e2b1d9c38a46ad8ece1ab237bc76d0ded1bee3bb86fa86471ddc19147198f061c6237ac7630de90f7e3b483de8e471da439142ab8ee20aaa350c7710d4119ee3b7867a8a7b1d4c29e44b98e7e12e238cc73709711c5e39e84b88df71ce425c443f8e4e10fa37ac725087d0f7e38b83de8d0b1c641ef43238df60c8a155c6f505550036342800c8d071a0c006467b8cf60032343c68700193ec62c38057080a0ed27c2c0511f093cfe2538f3e9ec3015c7b04f3783563cda78cc1ad1e3106ee2ad81ba9be7015c6f9465f8c86197a777c50d1ddd3a8e1bb8ea29da301a47684129830604a22fac6450be9090e0d7824283db06b40f641d38356074a0e8c1ab03a107360d581cc839f06ac0e7465d8c86197232dc6430cb519663218658839706ac0e5419b8302066a0d0c181034106660c081988cc3190c3304e7186b239c2748c4f91d213ebe1fb83a89f5b0cdc19882f284db053400f426784ce0ca41364fab825605e2789c1fd1e253ea602f8fa78b260efa17cc48305f13e962d885ca87f715a41fd4e7d86f639f2371c6ff0dc53e8e2c886269e2706941398f129baf14046eb4f579eae16827d0ce8907050ede1cc83b69f3f01a475e4f9d80d63af27acc12509ad3cd67ac862688c3118479a41dd834a07727cdc1a50af6077207ac0f500ed3dae2b38f6a8e7700fc00f43b788d60eda248c1a509211cce25c87330eda1cea7ccc10100ed3e5e2f785990c4d1d6e34e875b0b413e563ad869c9f2711fc039469b8d360a8c3a086f29d9b01a47664f9189ea1192003c00701ad3e3e2c68f8d80be0efa3aec7710eb91a9e3b786a68db31b641514f8b81e209bc15142a5834a0a927b1c56308ba3d8a37cc7830df20c8a7c4c58d1e753d7e0d281fb1ebd3e1e2af807c9f0b15fc20783b48b07015c2c14f8381ae1aa43874f118b161692152c1db054a1b6678886d89f03169c2a186269eff0dd41788327071d3d9e2c782231ee11ace3b786b28b07160c7ad8f668b7f16b42df4f7d823e052a766c58d1d993dee2a5801e9ef309bc0754f7787323d2c7b08f5b9eb61c427bac55f07f700ec1fe83a887e70fec1f984d69ee705740be4f718ac6169a7b7c7110bba1d043b2407d8b62173a03dc07b000201f27b6c5890bc53dae2f786530c193da635e86c69ecf06942c281dc9ecb17bc3134f63807e0eaa7b0c1a50b0e077278dc1a51e3601ea7afc27103b53d7613780f08b070e642c18469076d3d6e3a086e09eb315342f44f579dfe1d52248c27303b5123e24784c509213d560358ec69ea712a47a8c44109193d3e2f7856d0aa13d362b6845b1e093296013802319493d2e2c18473076d0f063a0869a85f3165c02f83c085ef0bdc19782f89e9300bc08680be8ac315842d34f45834a3d127a3c6dd0d531da43544f458af6014c0ee46b98ec61ae2170c065077d0b76170832705b93d0e3338f419c9a064a79fc4ef0a2214c279ec1570a2a123279dc5630b4518560d58039039518461b585031dc9175630a85430c2117462ea85410ba11b9e3b386e69e7319c429b4f378ae2074a79ac45709ad3cce2d885e09e6317bc2b6860e9e5f13cc3384f2d86f6) (ReplayFast.packedGroup 6 0x7d46d1472d8d861cb2833c61d0ccd419628680d5032d0b2616486f70ef21932654c35d1951418e220848a8c7f17f431f50618bee0b6a82fc2a50a6d417628884ab0a65343e68783fea0b70d64327505982820b6a82bc063003d41562728eb2a0a7144c736505186e20dcc44f504f86be32a2659c37f1965393e24e851e8e3f0dcc727866688231c7c208504d8a160f7420a504b813a16dc13450498bb619a2823cdb31ae9411648f85db12051056334871f082940f627285f90c9940e62fc8e709d2f3aa43264de78d161e1a6e8c7170f1536ce51885db134932a61bb839288f30ddc14342bb876211e212bc2bb04ad0fae2888ca887b70f6c1f54cdf826a063a659c0e10eed32c625684ef0a6532a625385329863038414342a5854a14b471c43db8e361afa152c41908620dd4618900f19521ddc71c866d0a56149c187838f064e0cac196835d065240f41ed85d1070203cc74b90390ee632cc2dd8de71c3e374466f82130c620a946b78db3015a32c4177811302f940d6045811499673924728896d113214341b98cb30cd239a481a503989d23ba475989489d2f295446f8a3d0a1a0dcc74b814502ba298c1d8861d0cce11e439ac7350f153a5e0be8d5d01163a5a1edc3db207228f424f84a314c629740ae844109160bd4821c17d2083165c7c65039a07225844a48899093e3a2c1b9850f12f21dcc0ae8e4905ea40ee30b866687b70f6c1ee84d71462127c2518a4f0882292a818c56f039934961f284d6995310c40878e390cda32a41ae8cab1daa15a4680c263047a172a65bc465196b00fc780454d8ace183c2a685ca99573b541334ca9886230c408781111a4a38e4293852d201e32a41868ed5046932a671c866d0ba2031c1ba8e6d061e05f41c7815d064e32a481d8cab0606167c4a48d0113f532ae479892b124a02b42dd849f196132a62e88cb5195223cc655892a996b258451e8cab815a16ec6554ca986ea167c65a9031196e32a281dc9170606277274bc59f125534966928e39861e0e52692c4310cda149c52384ed061e28fc28580c706ea0e3c193835b13ce34947594c3186ea10c481b8395071e14b433685270b520c9c1a2832906b60d7481d80c7021e044436f8c31147e291c4f38e8b0a1634963b98e511c9232cc73688c699670dcc6594c31818e3a5c2e88d25186240cc65bc50d015a26044a48e8b06e61dcc7288e491967065c3338caf828a185c17a4c31996e38e42dd8961129217ec6598c31079a32ba71cca550a1a13ac1b9817d02fe051409581971ed2063a65bccab196218e465b4d259d2e349473688b09a4b174471c81df05e20bcc141815d0b16349271cce6d0bca22944678e39113140ee2189005207538e646f85db0b7617ec71c503f83be0a0281ec8c7147e291c4f3850d1d160dcc3b98e490cd2175c2ed8287135940ee65c8114a07316ec2748ee90ef61c6c05683eca06f0c342d44cb59132231c05690370b3e231c44c8c3706be174465a88dea06f231c44c866d0ba2237c2cf8cb4a06b24e406a896ca06725b40568a3ea06317444b68a3f14aa34060568cb58b7632d261cc069077930de1ba830f072101566808c3900ae015461b4c399a0231740298c389a03011c024804b1a0140be01981cea05b011407d8072a0571a54814c5e71ec139760308e5ca04f161c0ed4fed9fda040478a50258126030a811c02702023c548084edf80f23b7c03d50218ab2168280fc0651f4d40762b88fae8ecf018c3b3501b857e06da803c571200d4066103855d058a01cc80bc6d10379400e01e9002a02b15c40208fd2a02700ec1d350118ab23fb2807c3751c8540362bc83cf004e1564240500b8ab215d47eb8fec81eb008c02280f4a013121475e500780820eaa240c75b00ed11f6240847d09ad1b5636a81bc9eaf15d42018f56a00b158c7d74fd580823f52770c03f1dc13ebe01d8fae9fab08747ea44918b021242801c2270aca400616881d09fff01ac7674ffd8afe008c08184030e193fee15682f48dbf163417046d58daa04da358c6b10dbd3fe62c0804901fa09e47fbc0771feb11fc0ed4ff383de16a27f8c58f0b4d3fbe1e385a09eaf3d5c1da4f7980b204340498f789fdb00ac1258efa9fd70afc0de4fe9890a397a7f3c56f03a13f96156837b05e93f8e25d848c9fc30d847504fdf828239627eec15102513f6e1bb8e449faf3b4c7eb4fd9898a14c27ebc7570b410a9602782710af60a927eac58f0aca3f4e0f681d11cfa073a7e8c57103a13f3e1ae838f066209a27e6c571039d3f2e01981ca9f93017c04646d58d621b527e3c03501193f1617e81789f870bf417b4fc18af6080c0ed46e38b0e015c13984030dc53de62c380570bce3de40ed4fb58af20f1c7da476784fe1d9a7dfc37d05e90ede02a83b684bb0c3c1c7409584ba16cc04a4fbd8a361bec3a24f8380a23e1413a8f829f770ab416b4f778b3207b279ac2410aa1090e2a385ca812b02541214f138b123bae2af85a48cb313cc32c4e5b8ad20eb2685c7190d7534160278e5a99e716c47a74ce784e2076a341c68301ad32e601a8ca18ac60ea23a9ccb919e605cc0b78e5f0ea632840178d0d1dd63ddc0458d0b080a34142c7856105ba339a682cd0d080a34246828f351e253dde0b98d0d1f76342c2028d091a0a3cd47bb4eeb82e600bc6868d0b080a))) (q (q (ReplayFast.packedGroup 6 0x130c2688fb32046402c0248045008e2f8c5bc8af3163e1d9c17482348f5f008c10a87aea01b060c0c28edb1ed53e0e083810115913dae55a8ac51d03012c8064c2781f604045554bcd823a067a5cbc0570e952e3e04780f7081e3e0a5b8c48307852b8e1049010954f2cc400a833d03060cac0c28ae314ce15a476d826314f208248058a9b0b6218d454f8aa70ca6173203ec3f500f92b8e5988215002a0cf40c1832b030a18ec31a862f1db6098c0748ae315b62f345b6902300920bac5c740e9842a2b7c5b79023201601240228c27172603a45834ae3830a060c76d82151d023dac5718b712046402c0248b969d0306140c18edb042a3a045718b7100461ebe3d790109d03194c7404edf80f63b7c0838ac89d0315a40c181850b9a17442a78e80985730ac2ca8591172530ae613859917152e5e2b385ef1ed630ac5cb90df8b623bda86ec049008e2dcc1748b1ca1b715a486ac3f507514346025820b00f13dee0c181851ef53af619e8333030a06042c4858f175b0a0c078416b86660ce40b582f28eb7158c7f84015966200545a241a3808e01ca010c08f01ee02ba00acbad002a00d453a4015956600545d680210202068c75e804b0eb6120457e90d704de09fc5c281fb0b0e076c36d8ed3037601045b044818096155410a83cf0af212023adc04b020200843ad804116c2081c0dd90c58dae0f04039475b8aaa08541e785790eb603d275ec0211f4e04041278bdd042a3af434b86ef054609bc86b902d15e53af626a81830996130c26881851da606ec76d8fb295a70f5480f8bdc8f5f1b5c1e08ede8bb317645ea83d317b117661e483cd17dd068e664801481d306140c0827f01e1005626184d5175a132c26885b5067a0ccc0d1828301d207bc3d78207042a084400a833909a201045b085d916b11ebe07481ef067a0ccc0d182830986132c26a84d10b6a2eb400a833921a21ebc1048205152a2a142ecc58f0ac60bac2a885610be903a619e833303460a1c1378bad030a06042ec80e915a600d45334b659da61bba569c24f05461bbc76981bb0f5f010401a8a788bb30cf419981a305060a1c1378bad0042431c56985d90ab63bec36986f105460cf419990c5050d03a607980e88bd7166c17045d98042135426584c309a22b4c55a81010bb20a8c37983c100e6012c2f541a3a18e068c595467d8a060c722f5c2e11f6517662b9859b0b1e2d6c5b0804b0aaa0f3c24041a3a1a2431c0d181ef219a081c10481ed0b1e2a520d1c1a3218e2d1c56981bb0da61bc48648185030203c457441a3a1a20cac19e8269175a431c5a38ad30986132c26a84d10b6a008455a8a670ab6081c77d86cf0bce2d940d18ab9009212420d1c5ad156a156c01082071df63b4c3ab86cf0d663af4567858f04422b0455a81a3002a0cac19c803f0ac62ab416b8551057e17ac3d7892d0bb219f275ec5750b420f3c1eb8ac5159a00fc8048ebd155a2ac423380471ef92d96195833d04d206140c08b6511c1434601a8baca19309d407b82a2a18f06140c18eda975b060c0c28edb17592d9613a80f115552b4e5b290c715a52eb65d690d106560cf413481830666061400f81ad0506435c86c90c916ca43545694b658496093c5b250d9a1b209d41388b8aa1b3135426584c309a22bbc1398b00a1af06140c080f0975b4344195833d04d2060c199818503022eb455e8bb116ae094400f81ad05062dcc864827901e22bc286acab915562ad4138824d2191434e0c1818521a53fde0c2818101e2067c13780f31fed434e0d5801ea1a3060c0c2801f0a96153c2ef50cf86d60e1a866d0cd03e2081c53e50cd96a607ec53c50cb8a9615142d150c9830606143d3801ea18f093455a50c581e6067a861c185030201ec81680f301d22aaa062c4f706c6031280ac59b00d64052860c0ad031942fe0d781ad050142f628084e10df542ee11f82868c0f180c30385509ccb08dc0668e64a1730df485750b78a9214fc30950b589c23ac2859c37d02aa0662858c51502ae066a857c51502ae0672732c29106e2176c732415f86fa057c0cc50ad89c23ac475b851aa157109427f90a989c23ac475b851c863b065412cc6c50a35095612c831d04a93ac61aa80a503190b2e0ef828485133ac416541e38622078c116428585120cc4142507f8a1241fa853c43d0e3142960ef82f6a147077c7d6cfad050542862b281d28c7f199c6f383010c7d11de30e847684f7176c13d50318a2212ac2984dc19b8240c46c3508f89e6423a84fc3770505427626f8eb2a1370ddc74d509986be19b461b509786be19b41c9509585061e0c1794e6186e63982849c4ad0a6d41860959060a1230ddc721508f8cda3aea092c1250be717cc2244e69818e39a21f5c4ef07d50c8619082c68c9717ec32545e18b2217820e6c1cd0ade15ac3304ee989d23ba2123c321048e0b1a1f6c3dd07d911de21e849908ed42360f48f2ca117021408e508986da419e2839066a10f17dc73850858c3a420e1b686668ed70bfc3b5425d86ea0972840c5091c9241fe1b990669d5714241b9861d1d5640e283ec1451f5541ee21884f10a6141d605a9074a0f306fc16b50778b1e168a83ac0b1003d41ce21880b90b92343a838c569075541be30b814505ed39de73b864e85930d4c164506d895614da835c56d075141a622181289b47) (ReplayFast.packedGroup 6 0x6b434d86d104c63434125856104421cec5df8b130de7431480d45619a1a092c5ea869b0b1e132c268856105d20bac2498b23180211cc47745619a1a092c1958339177e15845fe82d90ddf0b0447146d1966215dc0738a91153e163c039833d066608740f68bcd050d1a6e0c18185040e3b6c686441b83f6161c3864047808e1bbc47587b508362cc42bb8f8307ce039c5488a9f002a135419e81830656132c26184d1030a3b6c1318f870f1e1a6c7d98be3040e092c36886f307823b7a34dc4d50996130c26881850302012c201840516d22c04103824b01e201dc137869a8f1f1e3c56248eb8306061476d80e88f6b1bbc54887b5158a0f2459885771f06005447585730afe3b2456b48eb80962d641da47b5808e0f9c19e81830656061476d826320651bbe02383e71662039c2bb8a91153e005419e8183065606145338a891db6098c53c8f8704962a6c201896c808f060c0c280470dde3b6c53c46ef9662011c5338a911512039c2bb8a9f002a0cf419584cb09a206cc12582630dde07bc10290cd150a0ba41758a7109262a8c2398f1312d2100c54d46ef86560cf40d98263008e299c598824b002a039c2bb8a91153e157c3778a6f1df22a240c181851536100c3da873a8ddf0cac19e81b304c6299c598824b020a2a4454480e70aee2a7c1998185030204ac0398a9b080623ac4178a6b175a045a039cb31002a039c2bb8a910ede2a7a023c0151662039c2bb8a91153e157c26a81830996130c26881851f06011c1e48ac51db63ecc103824b00e61b4477c8be28da306140c090c905463d74579407380461bbc37986a100070f04057800300e5011e59885771f0600540738a91153e157c0238ac50da207bc0fd8ff115711e3e2018ad68da3060c0c286d11db62ad2368c04b002a157c01380770d321c8c5538ef915ad011e0238b3115ca081c195833d0366098c473895906560cf40d98263166215dc7c18183030a1b4400f811d0f1d1b46195833d0366098c5988207004615dc7c18a91007e0e84416895b022e2c2c587813500f61b440db4b0b840e008c0c2818100963fb403b853b0d2e3b4c0db80f11fee04d40ef8b0c95cb008c59885771f06039c5488a9f002a135426584c309a2431c7d9804b161608445728b598e261a7403a4b0b8abe3ff45854b198abe3fc2553c403085d011e0118b311522060c0c2824b008e1a5477f8aa71db62b9626a84cb098613447d98b5900962b9417482eb16321cdc5b74ae5809643345724aa79662092c2bb801501ce2a4454f855f04222a9c7fe90c716173be45b44ae596a63ec42c38ff715d52a9e1258183030a3b6c5ad4047966215dc7c18a91154e012c024804716f22c7c1748bbb042201ea553cb31004615dc7c18074953f2b3c54a8bf317ba3e0c02583c90046060c0c281811db62d84103824b00ee3fb434c853b0de21c342028f8b15f92a460738ecf168129ae537832b0672088454282d7057e25224c2c0491f2612422bbc0e70aee2d02419c211178915de00a833d0656157c2bb82630b463dec0e085a88f7f2ae45c58b79171e2bba3dec28321ad15de2bb80148f5f211442b87a9851e20ca3d2c57f0e1915de2af83f50b9e151c79d419f9de202ba074c02700462ad2073c015067a060c195818501ce03a476d826300f903a600a80e70b6203a4598833d03060cac19c84d1030a15a476d8263033e299c53c8a8d049600ac1049011078e0f4408286d315122a443518593203e3c7c5358117090600843c783e70aa20e942e986010be9067e0c2818301d23b6c0738b31042a0f541e78ac9194a34345ea9011203e1b5c57b83c12059039e0c181851db6067c0748b31030a06042bb8a67153629e4546824b0412404408286d30de243241518a6b04de0474073457787ae08541ea83cf1f062fbc5648ca517f234345ea824b20221b4c36b86f107820a8c1398b7d2012154e0d18b22833f03a45988015067a0cac86382630aee0f5c1e7819f159a2ad456280270ad20fd465a83a50aa62ab422d8c2715562b6c0229018833f1d9c5a38553042a067c5af87a515f5067e2a9821506560ce42b490db07ea00fc1d2845b05be067c5858ae50f4b092c8088b652191067e19e83330aa60a1c0808023042a1e941258aeb011e011413a80ad130a067c056812d0f7a1efc33f47a5804608543d78ed315c62bac047804504ea1e943d4892d025a19fa3d7c10100461a5c37781a321920a8c573900921b11d9e0808023042a135426584c309a23ecc5f18bd9049640442b483f5074a1b4c36b845b0de20f045f382a3034618a41398b1f17d60bbc5bc457786560cf4863826301d22cc400a833914ce2a6c53c824b0412404436986f1219229ac2a98a8907962a442b490db07ea00fc1d28a6f08b62a7c16f82c51291154e19e8333030a06040788ecb05c1067e34b807281d3060c0c28edb01d101f62b4807c81d303a45988a75042a2a9c2ce8015033e008c08085530ece245c76382308aa715e40258e8100ee2d7c1e087590b42154c2ab8b6d07ea116c1d2419f9662085455a8559004e15dc7b580f3033e309a2bbcb31042a3e9c56b85750b423e5486140e9966229d410a8aa71f061ebc566900d218e2ad42ac802721860f043ac85a10ae615dc5b880e88f5f06140c18edb166229d43d78b2a8ecf08542ce84d50996)) (q (ReplayFast.packedGroup 6 0x9d45f187138b2a3cca2f7caf3173a01d45628b450bea03d434a85e71e962de400a800f163217ba2fac3d509262f522f7caf314ce1c4c5ea401b968a079c03580150086003c02380750e7a0f3c2bc87670bea008c03b870d0d2a0f0477f87590f7e006c86d84c28037010c0338ae70e6e2c1c2bc8b450ad601d42eb85b100363bdc2f78fee8f7f00540338b45080a103c00d8b19164d006e021801b0e6e20cc0ea8c2b168a2fe460085b11e9e2ff431b82eb177d17d62bc83cf00ea2d1455585f50d2a3bfc1da84050f7d1d9e1e78015001e01d45a2876700462af45558ab91a0a1efe86d8ac88ecf00541e78043008e01d403b86950bce1d9c7b08aee8ecf0f3c00a8043008e01d403b86950bce0ccc19e82810ece3d845b9476780ea0f3c7a585e50f7d1cf600a8043001e011c03a8b4517522b3c57e8023156601dc34a85e70ece2c940338b850b0e1cf23b3cba915fa2b3c00a806b00de05143b3806c953f09bc7994767968a003c5598b8f182a16542f1cec91689079e03580150086011c03a8b45067a0ccc074876700ee1a5c76985e303ce24460f482808bc72f745ce869b0e4a2d6a0f3c0150bc601bc11881e7008e010c03a80e9168a01ac3b380770d2a3bfc4888ae51d022a7a572cf331689244600a806f0462079c0338047008601d40748b4500d61d9c03b86951dfe006c5d48b61159e2bf45928fed171e1cdc2ae8c15183a33cc60c47679e3a005400789110ece0f3c559d0db07922fca3b3cbdd158a0f541eb8bd500fa1d9a54fcaeb1f0a2da22f1c075008e01bc08a882280d7011c00a806f00ea01ac03285e304622a7c08b8822953f0054419c00f0e27436c5a245e3968a124c00a806b00ca01a402180470bc61c4c4198afd07aa2bda419c075153e0f545918ac916fa008c1388832953f2b3c5928b850eda008c419ca9f0d2a068a389c06500d6010c03a8713159e2bf45c2876d15c9075e57b8b7d0bea09c40eb471380ca01a4035804300ea1c4c5778ae71556008c03b86950bce3d122f7c5570bde2c12389c06b00ea17d434a85e71e962cb22fac0f51565178e199801500ca0cf4035828100ea2d145b98af117522af45d0802307aa3fe40398bb089270fd476a42878b26178a043cb7d04e22bda03acb4503de3fcc04387bd0e26158400a806b03de3fcc04387130ac2005441987bd00c6019c19e84cb0666134403a821517ba2c9457e8b350bea0bac1438c150926307413a8b00966b2f742078b19182901d67f980870f7a07bc3898561002a018c5ce8af100ea103c5d88b198b2a3b22389c7131752083c5ab4713842a081c5b04087810e29d22fac5b11fe607bc19c84d10f7a20cc03a8215040e2d842b58561002a003c77b81d105a60bac2fa469d87ce3b5203acff3106607bc4888b9d17524374107857916ae0ed42b08713008e2af434e802300e920ce4198217042a2e62419c83317512c563df8b728ac300e42b04b0fa19a2dcc5ab81f51501001e003814a8f8305740bc45618ad609840e74087961e2cb402e87c1166215840434b0f8f822cd40fc8b308f8307bc0b987c105d62c647794b0b821a00523e0cb0f03de1f0458580851ef63baa585cb0b01192c3e0b381ef00ba1f0419983390abe3c4417d4b0d801e2c2e01780148f4f060c0c287a6960311cc4d746d58aba0b1436a4ae583ae03d256bc1fb04e240b40ebc47f03ad2b4e089802f01192ad60c18185035a01ac00f4aa39e2a3bea3b4c1f500ed0b4616884648b0309e42c084070ed12a7e2f381d6953712ac1dd4a918a1e0652546c3c915a52a2600780f0950b155410185a094f32e845fc849116f929c6276905a94df394c1c3491197520f3c5ce487f922223e406a887e94d7130c533c407080a2f8a26ac4ed0c9d130e26a84cb0986134457b8b0108062bca475c40511f51f065988b4103fa2cb23dec7bd16e608545c247bd83f6080c5d447b595c61ec65b282a28f5f0f247fe46d984e61b6424847638ec604da039c5931e65011e00a8b31156603dc0808ae900b229d200ac015008e1e3c03947ad871e1eba3d3c545003d1e3e2b4803521a91cee57185591fad01ce0238073035a15da2b0c03321a5021e5958205166901ce2b080730ac2021c80f8b368d37135426584c309a22b141258fb28ac3021c19e90c7008e2cc400a83330502158434d90d90da21cec015824b0eda2b8c36986a30ad200d41d483e70042039c579476d95fa09c45c2473b96a609c457546d18b623db234dcb310ac20ccc19e8281010e0cac86382630d36152c3d3824b077e2d6a34dc0470aef060c0c28035003d15860438047158a039e01a8f7b077d021e8638b3b008e2cc419e81830666061407382810ac22ae45558ab503e203fc202827111f61f0441f8087003d158619e80e70656431c1318b3b008e2cc4199833d0502060c0c280351ef6007c2a785e321b21e9c3e0824b0ed9039e195833d218e098c59d80471662005455980e70306061401a801f0ac21ec41258b2a8ac30cac19c83c7078a41c45b08c0508b611741258c19162a0b7c16287ac81cf00542af8ebd0b4501ce19e83330f79011e598833d066606140c085771522011c5468bd51f0601cc5fc80e705062df40788273022e2bdc207883e81cf15dc0238a8d15222f5402588eb16623e0c56480e7153e0cf40c1832b030a) (ReplayFast.packedGroup 6 0x17c56948eb80ae409a43fc1fd1e951dde1bc877690bf103c2bf82750b5a1772421cdeb0c5218c43178de881d315ac074483380823f323dfc35f211d1eee0208f368edf0dcc7288e490edd1eb61bc90ae8edf143c34d81930c2e051424643218642094a3b6c4eb21811d9e2758fa121811d8e28984ad0a651cf627583871d124302386ced507f6098a34dc3730ccd1a661ac84ed0d7a395c0c590611ce117be1b181410c120b6a2f1c1df1e5917861a4829d070517662738eb081eb13ac07a45818a02146a2a9c4fd0997138428d44c3811e00a43b144638a360b566e18666858b0dec81f41e782aa0df417841d7869a40f20e9c4ed031906f62e4865e81eb029c0c640e9807209840e940e78ace437a043c0491f81020616281bc80eb003c1df406b80c203c200dc01b14ea01ac03a8059161501d6199833d168a039c03580f500ba0a04040805f00ea021c5ec8ba515f62e043c7827111d62fba043cb4500d603a407a805d0102016c02f80f30f1e132c26880e709160ccc19e828100ea2d141fd81d717aa021c591846b11fd075e0218075168a0f141e88af3158a2de45ee808f0ede16045f140e980d62c340c1818500fe007c5988ae9066606b485f87bb04e22cb2035c0e700ea2d1419e84cb066613442f08015008e017c02e805900b60a04245806b01d2079c5d48b9d163a2e940eb846b10bd079e03a80e70bc20054023833300ba0cf402c828101d201ac02f8b450eda075c041882083af1e3c04383c707a22f62074c083103501ae2f0801500be132c26880e700b6122c199805d067a0164140804700ea2d143b7806b21b203a4114881a80d70ccc02e833d00b20a0402f806b16e503a600a805f00b20ccc02e833d0502011c86c84631076210c41f83b10d35039e0eb80e900be039a08bc08d02e608ba074c01b14ea2d1407a8117161a03a403a8b4506560ce402e805903ce0b545bc8bd515e63d2c13880ff0dba1bc415185691e9a3c141fd82450d3611740e781d3044a0b6a16ac05915d201d4074811703ce0ccc02e833d00b20a0402d8043168a060426182d507f6011a261c39900ea2d141e38b7d164615a478283fb034a3d2c22e8ac90db63edc58942d590fe020473a883a83cf0ccc02e833d00b20a040c08b9d17422bc41e3840510fe267c45f80810192216a08bc78f168903a60748b40810f021c5d040e9968a157c83b8b450abe3be45a2855f003601d419e8333050603a408b81d700b243642f082d503ce118e023833d0656209c40d822904c50b56023832b066609142d4808104561eb20f3c0810b51075e00d8a74822f2d1407ac3fb002903a619e833305062a045b9806b002a00bc7bd85a280d72e745d8805915e2103c13c808311f5006e5a2801b10662d1400d876f168a1d9c07480f503ce01ac59881d704e6045a035cb79079201aa0f3d0db0bb1045e5a2876701d203d40eb833d06660a0c598801b00de01d40f383fb1ec60054023804305aa045c03084c30dc20f042318023004a2ab2261c49114f20f245bc44638aa60f240d18b1e85ab0604076883f14d6130c2078bd483cf2d143b390da83af2f8c1e490db17f103d65a2873d003503a65a2876721b603a400d8f75168903a60748b310ece2d1400d855f00ea00540eb80f50751075e0218bd5156a01940eb40f587ce006c7c480150086011c0748b31003601d45a28ac50ede008c03b86950d32179c391804317c612442178b7900c629aa074c7670036060c07a8023004a079c0748aad1ec6400c5668ac108c6050c16a85e288c7006c0f380f5004600945568f63159a03a48018ac108c6178e31c8ada83cf03d40138b2b168a1d9c0c281e681eb1d9c5a290db0bc62aac02583af16621d9c00d8075168a1c343df8a8d0bde01dc34a8eff01ea130c5358f8517f103d6025807500ee2d140c28a67048a03d2546c1ad0306061482b47bf843a1582386c04b067a0ccc0c082830e1a03b407980770d2a179c546470d95620ebc2f7870d098629ac3df8b7c8bdf041c2f745e3803616242f14ab18afe161c5c54aab968a006c3b7804b00ea011c03b86950bce2cc42af8aab20ee0ebc58a90d9204d2aae025804700ee1a542f3801500c62a365a384911659299e34b86951da63bfc1da853b0afe3bec5b447a588061e92419c58f1e8d1efe02481d501f601dc34a85e71dfe124453c8fb117c51d9e007803b00291cf62c68f468e731014386473781f601da2f7c0fb15ed006e00d85e187f62d120f3c3fd04c2030a07ac3fd018501ae86d8b7c8037006c0358015067a0ccc0318283001e01bc5a2818101da436c08e406b802a20cc5a285b1002a006c030806300d601d40f385ef01ea2f745c28b250e72178460e40f580d6006c0f3804700ea03d437085f5878201ea07ac07500d6006c0f385ef168a16c400a806100c63ccc2f080f516f23d1458f40f5802a006c03080630086003c02380f48bdf005406f804710c5079e5468bf3079e2f5207ac075168a03d401181e715662e1459287391839079e2b983cf1d0201dc34a83c11dfe1d642d0855703ce2c6c59185851651079e2b98737076e2dbc5c98c0f185a1d3422d8bd105a642da07acacf15622ae456f83cf0e71006e03580150086011c03a8b4503ce006c5ee8b9d15e62b1404785f501ea1a542f386a71e962de42f780d704de)))) (q (q (q (ReplayFast.packedGroup 6 0x2c02788c30112a539d61ac8e751d0f0db4652cea50e0631261808386964b0d64743495f8562178a25bcb9d096e0c3462489c303be329225bcb9d096e0c341bc83ed15821aec7248e6914d626340ef895f0c2e2c944f54a6b94d627aa592c50b0cc6175c1418329071d257e0ef83791c8d12de18683ed128e13b41a88eb30ee61df438e872f071a39e409590b30f5a055473680c712ee05e427d849512be25ac59283b10c3a12dc23a4ca582aa3dfa5cecca511e124768598155173a079a13dc27b12393bce15883429de315940e84eeb9d1622ba76fc7731d153b667288e4916ae0cdc5ac4ecf84721b043c286c716b13b2e1f68947115e2b041b986bb1ca22ba44f54ec99d163aa48334ec78d861dfc7454ebd9d4a1b1a743c6bd1cae39e41618e709d03185c7a94ca592520fb448285fb194939ee1a884e7026a062a73ace6912a51b061ac84ed0d7a395c3604b5986e62d62734c5fb1639399629f860e9bd71af40c54de980823f42328c4ed06b219440e94dc384d209945ecc0391fcd2e965d28bd912010b5e01c803705ad368e07e8c3c9b1730ec3804b0586c62c143304b6596ca29126bec50f06e6064a698c3630c1213dc3304a9186e62a4268fcd1f1451073e0e7803305ad347e14e8b349a372d5c35d4b01960230b2679c35b1c51339e2dd8a4495cf2b9c5134caf8bae031c14241af835e06b414141cf85ae315c0e74ca5963a24a2636c927053625f2632c4f51db103ae00780ea98c71cd423a4c5b86920e22624cc4912fd2d5e287837316ad31664bf829113852d5e7288e4916ad315e16b856f05b531265358a5295f72bec6248998960b0b642b58b048cd71e2c3354c4b86e62ba2624c2970522254a61dce490d3530b61b6838893632ba44d84b71846e0d5437c83230d761b1c5608b709857179c0ee4afd95822bf2613ca1504f70dc4066827a983b0a444be4b1d963a2b0260cc3791c8519463618650973b2e7417a4c15814a25fa607cc5b189208346314c0597763ddc17a4c018d762ff61b88e5115e52fe65fc8291052a23c25fcc901053624da5f9ce89070d2fbe33b8eba95b72b6c5134be397c6362c6d18c6c97c72f8c101820f1af91056285841497d7016402e828087db403c1f68a2697cf05648464be3989607dc62c4bdd8c2e05147a14189814e06225ecc29513812f561ac80f497a3187438f4bcd86b239e25e2c3730a1e3d047304bbf992a082462b4b8186e62e025ddc2ad05e119463bf86509763346c65e82791a612eb65d48a8704262a5a5d4ca831736085c5d54ba5852a249a5b9cb7318c92e867248664973b166403181ec97332e6410081ff18852e6668f821718752e4e1b89066971f19bc1c84b8b8bb629425c2c6371acd2d161ac8b44970308e41408ead018e175c5488e4d1cc12df65a38a5296f313a41f4864e96e7315c0fb8c9496e32bcc46e4b1382562dc256fc34b071125c61a6864c8e3714e45a843ed87da2b9c5b943ed96e625c45898adb15be08e42db85c906963a1c522809d01ea13ac35f871b07da29425b9c6771a6d2dc604e818696df142c3334b5382820b7257ec5d914b525c657e834b06da2d4c4bf829d07121c043818e490d7a419c4b885d914c2296c5b6c4a916d30c2c3e04b538ce62bf45a78b6916a6270a5b4c34b06da0a5c1c487011ca23924579906711ba29840ab8b690c2e0ab41858fbe96d3199c2858a5296cb107c5284b1b963603d25b0cf6901e925c609581410316061c27380a512e12d7e1a580f495fb192457e83170ce62b6c69b4b478a16412259dc36b15d12ca656b878c964f3d542474afd968e2cec1a6836d055a0dec5938389053a2bf40ef85e305e6079c0a28617112e143c7a14b2786f61c043818e511c921af45938b290a1e2d5e34d8caf03252c9e38186bd0e0239241bd815516ae2c9a5adc6bd053a2cb25a3cb3b04720d345a3864916692d667308e6915212d5e17a850b20752d4e5a88e7c968f2b6c56f8e870b6e13b404e864f0d96074a5a2ce570d7a0d84276869903a6193c19b904a967719245898b358cea34da579c50f15e509b60a9826c966301640464b2d8e060e22595c42313612ca65608896964f2b044b54b2588460ec42094b2386de065258fc183055e39ea586c4ed06b22c740c540e581ca2c3258ec6cb1ce12c6e74483889633394c1c44b1590660b72589c29713812c36071801e961704e400f4b079a8a35b431d8d64960b0b6416d803d039d2c0638186bd15812bf614f829d11e106c60d88f3506852bee14b829d126d2bde744831a95e703240ca426b84d60b7a578c0f512312bbe01d83ac95d710dc6ad4ae9819614340ca4ae7853a25f2572c1c704cd0b36166834295bf0d8414b8adb138206fc55c4adb853e249a1f6c41f07d92b5e3488386959f14240ca4acd8e062b2635e80f4958b08fc1624ac189da3ac2135c33704d52af61568fbe957308e41324ab3840e3fb2558c02d203126160fd8984955b012456b4a858af62a12555c3cd21a1091e1a78246951b13cc8394a79878e3d5a53ac5791fdd1d36024874c8103157404047a9852e1ea20f1c08303c529ae2858e64834700940d1471f8a1e1c7a533c20f1d01013e0278ce68deb0e7437a443f873a10fa155c1a905550f7e1cd83de8d0b0e6c342476d86aa1db234dc50f0d35074e1ac81d291f7) (ReplayFast.packedGroup 6 0x2172415c92f10562224472492f925e23dc14d883890372bcc40d48d58a9214fc306487d89422352146c87d113a0a344464b598a060dac595c51d0d8a065258dc87d111a0a6c4074afb804604042404ae794de0652444c28d0522207a43cc88910f20a3c43b488985260a64444431d8a060dac18e48278dfe147a40dcae7104e0a6440d4af3853a0a5c14f88e095e30d241a6883495cf0a3c149881890570a54146882a95bf39247288adb84720dec5ac47098032003c0a144d586da1c24833410b86b21af472b81d309aa02740854acd9d52193a514c5d504f637722b7c56f0c1d09ee514827b13f128a62fd8a28943b3384671863b19a103ae00880ea838b0c5c0e280890459257e1a884e719bd24160a7895e81770fb405d89f685730d741bb8ece8177287405d81bd01e6241205dc0bb159a2b6c51382b914c92b3650e80bb1a6e32a45d24a6b86e22bca529c5151ea129061bd8ed8945317e44f74a1d817631b469b4a15836a341a4e7c2791b4902ee0f780ba936f0d3432749ab8b2e3c0a4ccc237069e0c8a4c6c37b03be0dcc28785e317ba0bca4bfc7e51f49242e5328ce712f906f61b281bc920b10dc5b28d5a919b2d8457448b986ca0d0a0f3c1df0622079a457c35119490ae6752870306020c6a13dc5fd14b5042e2db8266817709ec05d82b907da24141a8810b047222bc48585f115e23a2437248af8216200e1b2825c8be30d942e48dc31d210ae605d892907da24141a882b91d0e242a15cc10b0ea209ea05dc27b021617c405d83ed096e153c2eb88af11720d441b682b9070e1c0472486690a162332159c2b305e5153e0ef837b170112de0ef837b1d5906061b68d32817709ec08585f103020d9433a81af017603cc69b8c9f020a078621c8d5a835f08e416240bb8be209ec0858181064e0d9433a80e3035e0dfc07981df1d5a42e43c182fb04da02ec0178437131906be1bf854b0a9e177c0d74181821609ec11c818104c607040d585f10cee25fa0c0c18104f60dfc08582391006190c1a185f107da19dc0de84b70b860784079803b1e4d263669b8c47020e356a401c5f10ce609ec085880306fe077c75687e512fe070405d8fa5157125fe11c898d12fd078676081e10501263611c82c5056203920f0c1e10bbd25fe1bf818116a20d0a00ec01d002602f22f8c27b0be2042a32dce511c922d622f8c35d213512de55c865b1d76070c2f884b692d7141c2858a4c8ea319bc654427b84f6249a382c3470dc909ee4e0827b02160fb41b8870515e63944380896b0ea2273c14b8ade8ea30d445798e4b0f1639443808b470ea228524b5c36511451c1638288da91470dd474d427b8e0a0fb44b5898d1386228c745837304f525ae4bf837107da22bc5798e4b0f1625aa4bfc37112fe23745798e4b0f162df24bfc37112fe3af4579497f86e20fb477587731c9225fa13dc27b0ee525fe5a388cc8e0b1c1433b870502160fb44bf8365037a26dc4c6899913560d4456686e4936f1c1408589b712fd283614b8d36936f0dc41b281bd07da26dc4e789e513d70a5c1a58b1a936f0dc41b281bd06a226dc14b83890e021c0c72486bd01ea2e4c85c8a40936f0d441b281bd141a03d435d8e49172642e4511497f8e0a0fb44bf898d1332270c4d8c34b1d0d25fe4bf829706e20fb41a583890e0239244d88b93217227ca4d8c97f06e20a5c1a583890e061c047248b471cae3a2c529497f87da273c51483511d1625fc3b9877d143a39241c68b9301ea39e45118a0d0256110425484f508ca3cc479e497f9cf61b2c82a496b968e27aa4a9cb2515ad251e0d581ad045d1c163828926926f2e2c4e04897805e02f2382c10b06f23a7a374c2b105e90af63b986bb06a239e415e8e7087270de41ae83928dcb0db462446ad8e02178672490668b1b39447248a911cc2031c2c6410b821619dc0858ae71a6d16362eb828a85730c0445c410b924e0ae4085835f2135042e085897c84f739444d8410b821630744e0410b87da27dc08589c084a716342a8410b846e042c1b882530d8e2bcc46d410b87da09ec57d810b128e24dc4a9835106d225ac2f08f11070517863808e4906d22d1a085c27b15f61b94480899907da2634180810a830f0c9c17a410b86da02941aa85e10e021c0c3828e490d7a1ab42ec8187136e04ac374831102aa05ec037810b1656268a374c36d0952419c4de46e58dca0fb453546e584f62bec1b886e9046e094c38183550dc91ba613d8afb046e0dc412986e9184d1b96180838284a70294129427b84f625f225bc4f70c2509ee1f680a5096e24144808bf9046e0dc412986e904f512de15c835f06f23a6a129c3550d7a1b94129832285732e7425b88970572347c4bf42b9982a0ae458088dc857325fc1f689f911ba270c62c836f046e0d545798b710d8e1af43728253830e0ae41294b0186f6077c1868b011c961e2c34d8e610c2e175c7d64b01861a0dcc2878a910326031c0a28afd95fa0b1244bc4b71602225c1f6894706b239d41b58ca49ceb12dc580889707da251c5ce895306ea0c3473a8ed91dbd39d65808937096e225c1f689471d4a1b1c777896a960312dc5608ec71d952bf619b85e2896f12dc580897f14520db414e8c5b0e021c0c72486bd20ce2bf47588a61096214540b08e8121052c0625b83ed06b239d44e78947053a)) (q (ReplayFast.packedGroup 6 0xd0426484c103563c2c2ab8be9181a26ac3178c2e9ebf3d5c2f387550dc20f047a9857b1e8207bc0d5856f0ae23d7c78583091ed53d7e02485550aae3d7c5da8c2307aa3a6c1fd8adc9e173c2c1ea85a09e17191c2698341099213045eb8bff13563c2a57ccba310fe124457c4f6b9e961eea57ccbfb17ae407c57c4f4b80820cfc1968f4a9ebf15542ab8c2309262ffa2b7c6450c8615ba5dcc6430aae18a431a8bb7174e16445dc8bb30cde29e42968ba29eaf3d4c0f78f569ebb16847ca8e889eaf01247cd456f85a615ba7a9cf41044e2d0a7a5d01d21b609a27a3c2451e3a15c40248bab0b26305c7a38ad11f5e2fd408386d89e8f3c742c98c17048a01245d581010db13a1e322862708ce3a1a7a0cf4103b208ca7a1c61d1d0f3d7c7434f419e3a0cd419d858b05e5094e323864504a52abe0118025155d18362b886450c861832791c59115392f3e22d900691ab190c3148f23179e116c46a4c1b8c5a18cc60d8c070c1b116c3064f3797b6302c2c98f1c9e67190c1c7867083b3086c11281d91e652f0e5e183cb17793cce19d833505e13c562468e5e9dbf12ac72f41d983b23b4411281d9090e3b7c78181d9044a121c7888ede83b308940ec8f151dbd3c967928b389e073c0c5e14f1582d23c54792c3cb167d3c565de863b17b53b7e1148b4283b308a40ec8edf1e2a2f7a76fc1d9045207bc76f85e704363d845c34f158436089478a41d9844a086c19a833b03b20bc20eec59705c107660ec85731e3907660f78edf0bce07640ee821b165d07660ec848704363cca0ecc21b044a07647928f1300ae3cd63188bec9e672ce402b8b2e9e4b2ef402b8b7685f3191c79241d9843607bc76f85e705f2076459742f983de086c1128edf05f2191c1378f33172a09cc1438c289e6708947f48f238c6218bc5e142f98bce2dd45cd8631176e18ec5d382f91ec22e7a76fc22504523b7c5d58b9b0c6e2ed431d8f4d174d3b7e114821b03de08943aa8edf16853c7e29f86269e3b191c32281ab0ae2154278ac64709a60d04264833509820cec0d585711dd726ac1794edf8c8e134c1a084c9098206ac76f857113563baa76fcedf0c8e19140d585710aa216447754f138c622e52775ceeb1e2318ec3178bd29dd73bac5e18bd31e9a18a45e74eeb8c6e3bac781c63118213bae7a68631185d3b7e19f833505063b7c5de86370c762fa47a68bda9dbf3b7c5e58637184a3d3431d8c0a9dbf15e42d085571dbe09cc4d24c0998121e3c5f84edf96ee2e4431d8f4d170537761af8ddc9db3017410f808c9d9f093477d4ecb80ba00cc10d808c9d8f15b46e94ebd8b121654118466b8a1e0dc477785db1c9619aa6d2c36d09be3692752c4a109b6160274fc36b0a063b9a5ecc51306f2067219cc2d317b10cce19c833305e1008602780210d461b7274dc02303f63e623b4c0270ed13a2602481fb00ed3a1e2c38f229d03125c2a948899112420a73cc51120c5219e73a8863084e219a73ac42d085628b272cc2110416363216ac50105a937de02e81ec9bbb19b432e4dd389de129c72c4da79ed2064a6d2c34d0b02118c3a2874f1cae1a444b8862d070d368e156830b20b136761ae825c9b23145c33b4d838a3e3afc37244d586021352624c3471891360628b8d7f8cee06f2699c4fd093a146a694c3510315065e1b981969a430dc4231418989d60622555c02715552eb61a58bac920b0c44482496b8a0225aa5a3c371168d1d8e2778762810300b40404d1f867a006c2db832b04d10c861a7832099cf05147e1458580ae161231fc36d0c7d2fce1a58bf291ef0db41b888f699c714046e9851a99c30d540c64cdf864a0bd25d6c3551759030e00b800f01852fce5f9818c855f04e41574b2388b60b6a365c6cb1dd10f0e0648b2280d301a41e14c338b3615425d2c5030d761af47288745032a03fc28e4aef87fa2bba12cc259174a30cc0838cbe84d709ac1d34cd186963b9a652c53f0785327e26684bf08c931ce1b18660911322243c542d585aa1472636c5012105318647a829d10490b66197832505b13166280836d1dcd2f8e14984d483ef2f8c0fb8bab1506080c5ba4ba986da375a58dcb1b17512eb61ac89568e7b0d5439e4b1b975a084410a8bc693530d2c0c6487789ba136c4d4480b963621dc14f880a989b0d34616487790ee2022223c145091d0abe22382ae977705745dd4c279daa0e94340856d05b930762b183aa86270c4c3394c159ca6316a135c04104d51d9e1aa82990ecd118e2808462981f0d2c8674bf9828a085a5eec4a513fd02de05b801e855f0abc7ee4ba584b203ec07f8c409327264c07a88389017202c14c8b1a961700dc5854b9d8d7a1db25c5cdf71c220f3c6414b818ad20e92577c56915dd21e60188b0a851b21e414642cf802a135a166c05f0066023212cccbd1b4634a210bc50304b2064a0ffc36b1ca907de16782cc83e707cc10b81ff03ee083c607421783e6085c1008c0e83ff31341018d7e83e707fc5c081f30416303a5c0cda703ea31ca0ffcd911b0607fc6294b7d96fa2e040fb820f18c12e0662882031b012df66ce8c8d03ea36c2135c361007600fc1354b71866e0ca416f4b65855e04e40944b6180c2018c5dd4877853a21da415c291132d206e40d882a87b3167c1ec492f84ea09c469048898dfe147242ec4a1094a) (ReplayFast.packedGroup 6 0xb3616882cd05da2a0c53f8a9d03fa1b8a176c59d034203a46f482d1009607dc176902b020601dc01188eb0ac22e445d74103834203a40838103175e158455f48eb957e1b8c56c42ed834203a45c48b8d0ac21ebc55d42cd8b3a3c740748de90b220b340fb88eb16ea2e54176863116ed23ae0748de90b3a07dc78e859103422a1c59982d1020e23ac7444a878b3a15c40748025067215846b78b170c6223e45e448eb8d2a179c78b88ea867315c40748023155e23e455442cd9e3a16440748de9154a18c454382d31645068678e857101d206ac5498ac303420ce41668a8a86732a0c54b833f066a189c2c98a7f153a0a0c0fe8c1a859b0b4478e8a931586068454b8555150615cc1668a7f03fa16848148754859b2b0c54981a1152e03a441985b7067e0cb41348f1d0ae2191c3228ef70b322a745528403123e2c6c19c8b22834303a441985b7067e0cb413481a1059a2f6a0d0c0e9106616dc19f832d04d206841668ae117850b360748de900820cec26781ab1605068607488330b6e0cfc1968269059a06845f242cd81d220cc16680b91da906862db80e910660cfc19681a104d12c0e02c810d012636f476d826d161604a20d0c0e910663b5405c82cd03412b0e07488330b6e0cfc196826915263c742b9804105a20cd419d82530b12162c2c78ac3197202e4046805b05f52b86202840316052b0e5458a83153a29fc2d6840304e63dbc6f94aa995a22b843188ac295272a4c03785b7083203a441982451e3a30cc46a8c2f0992133c2c4858b0b1e12246058aa917062e9c5cf8bb7080611a45274b838092041c6ef4aa98992133c2448b7b1706100c5548a4e9d3701246efc1fb0db1302e26484cf09122ecc5f28c2918162e340fd8469124930ce549806f0b6e10642ce8c2f8ae20b4407484d30982133c76a9007122e0ffc58d8339161323e47c84af591f211920fbc06f067e0d0419a8b1b042a07da549c06f0b6e10640748de90ae220cc168833f09a60d04196833509820cec0d58ed5200e0ffc22e845b01720b6c54982530c4e3bd40fb8916952703a426985b708323b5441984c107fe02e41688a931dea2e7c5d9840314612a4e803845d1e3a0b442c4859516862cbc5848b330aaa009444fc2030af6041c7ae448384e6308a145caa104f318a431a8aa509062a4a0d0c0330bae0b44074833f09920cd47658b31011a2dec57a828b00b609e44cf883b0342032c44f4c2584e6021a611c1fb020201247fa8e88982307f45974c0985a203a448b4bdb8c8e0cfc19a85df0bca16541404bc385a228c2028c051080a3e8a56ec0e91846158456e4b918dc63082554c46917291026204871894ef012c012807891f715bc5a848f9807a400243cc27311f10b4616880e90b5115be29686430cdd0b465a1856f05a22ce41e78a7690373c2454783cf17ad0b4607482d11bd11596139840313650b4643c833500b6017419d856505a20bf417842d1865a0cec554856f0982133c5e19007072e0b422b2c879066a016c02e833b0aca2d0c2c582fa8acb0cd419f887900b20174140807f01d2191c32281ab0aa215940e48bab1c86206a43cc0e90066023419f84d3065a0cec43c8b9111f62aa46f44b9195a6044404d487981d200cc19f832d0676133c0d5801f184a23ec5698c2f10f204a40b381cf0f1e09a247dc0e9006602342b784d3098220cc76a80b907fe16a42db88fb17222f5c1e58bf497230f441e28bde91f72f6c60383c7181115be2b78b9101d200cc02f82cd067e134c0d58c1111f6044404d801f185e0abc72f4c2f81d20cfc19681cb03a215ac1344c2582d205bc0944c118ade2e4453980e904a60ebc32384d306820cb4264833509820cec26781ab106615c46f48f1d1e0a189c4d5859302823ab45548465072e377c1e88ba71e6e2e0c6088c1b84e6240a554cf4d1551304610081fd17462e6c1e88173174d15be2b788d584a606ac2b88627170e03a44198bab03f63d1a2b7c3d501d220cc78e8c110c6218a446a856f1e962ffa608c4c90356130432384d3068215c44d580e910663d2c6014bd38c8e134c1a084c9098206ac2b890071356116c5dccc290c5230925c8c1ab0ae21324260864709a60d044d58aa504a62a5c5c88afb151d2e4680383d11526116c591c62915412bee0748f4b10652aa60b78a8582e60b6a539cb4304a706ac2b2825294db16645de8f3517bd189e3238645186518362ca8647080a17a413f8a6c8beb401c22e8b2281d315c42fa80e9043a08645e386450c863c742cc8c1b183d17d60748f1d0b3217d431b863b0c6230443068c2e8beb03a478e8599043223545e944838c8a120a189c4c9035615c4260864709a60d044d58b950ade18a45c840e981d22cba176c57105da2dfc7d7849315762bec5c442ed8ade2e442ab83cf14ea041c0ecc5f50eb103a618987550bce07647a080e91ea607bc2b78aa10c522a941768f4514e50c4e0ec8f4101d23d4c2bd81ef0c8e134c1a084c90982190c0d585710ade2a842ab86290c6a16845528a93155226ac7848a8f0a5a0c4c7b544838b2e120c31340e99ea63d7c0248f4103de3c742b780e917722ed2074cf411ea63d5c37083c10bce1d547af83cf0ade012474d8a851ea607bc07483091e8103a67b58f6d14ea155c56e80e918453db65fb80e9159530362b8864709a6))) (q (q (ReplayFast.packedGroup 6 0x63435e8ba5165909a6134826501263b1216bc37b04720ab473e8b1f030a347c16b801f16c224422b2c24d0ac92ede02088331fc23f423dac20904961ed212ac1b504a902de05980b68ad715ac86f42e382fe0b8c0bb46cb8a0614743a78691069e1b2a5dacb471c9a3bba5d9c30116452ec61a38d82975f0c2c7f24bab85fa29025d3c30517470a7c18d4b9f9c7a2c840958fc4973711cc6a44b95853a316a5c8c4e1171b16043a18e4921092e261be815506163fea31fc61d0c7d2e0e07090b28813141c21e84db0a321d0c724872f0cc6102423a4b7b8e02433a585cd571616351a591c4e116452dde1bf8c3096eb0c74308827519c52c8e2c0874f0d222c861a585849637031c58d43938cde0e4a58bc375162d273e66789cf1bb52c6e4978bb091f3140447c4b17860e3fea588cb111b1a364c1088c5496232c4463a82071b7d2c4672c820518dd07d65b981f5041e36d2585c40f197d2c0e3a28580830f061c12e4afb8a0242b257ac3710bb6033420a4ae18d12193a56ec0231a1a09345d14abb867e2aea56cc0cb17a12b5e7548ee8959b0c3c7514ac7959a3982561c09d02312afe1b483889577008c1324ab586aa093c0c64aaf80460cfc1968264955313841a58e9e954f0a6462d4aa39d7e0e1a13cc41d0a39094e13c8252821313840844391860e0e42550c0231fa52a4e1be81551ff5169e11485a6950f139c2fe8e82950b062c35e87030b09114673d872d08a10b2618085fb069a3acc164877f063e2b5a541c3031a111ab61b686ac8dcb0d8c16d46ad868e1ab43724a738cee02ea536c61d1d4e1a6a4d5c2ad060e0dd417848f988561472475c30517c523561da8cf88f5f1444245474d9b9236241288ca68e47156c767470f8cde356a365c301219d1a76156836120f11916365876c8c1f0c2c5dd45f587b62f52191c1a703520c8a2cece49168d0f6e05383da8b0b0db41c345838a7e151c2e745738096009c55145658ab61d7476985bd0372192415a860e8ac318246d14483806a39aa234c26712c10b4e1698d5d1aa60f1c6a4445d8b3e22121dac3b519ea11b46a743b588d611a467e433ba0d6119219ccd5d1a56084c69d4279841209e2189cd390c6e3532176ced5017220ca169c2d31aaa0f2c6a342d387a20f146a542d189de14c2166c395071e0d7c337427984a608346dc42539bc208146e642018ab2082453a41f78b0e0f24083874c820713cc6ee40e98082008c55a90148047040c0118afb17e23c740748de904022f041698bff0c6a18ac0fb42018c6618ec0fbcc030b162fd20d0c0ef0a65040e0748de9065a0cec2fa80231e3a03a46f482d3020616640d08afb1e19068678e81030b1e008c07488331e962fd2081c02301d220cc7a581030b522fd2081c103004603a44198f4b180637a4169862917fd040e0748de905a63c742c8858b0b2e008c074883305a23d2c5d18bd717fe2dfc5fa8bfb0aae2e5a011c0e91bd20cb419d802303ee040c7a6845d1509040e0818f1d04a609e42cc8c0903422dd41008b9a84f3040c1298f1102063c0c129c1f7004615c407484c1099e0e5c57a41f78ae23c1401141a183fa084c5bb4103804629cc78e80e91bd20b4419a833b200e040c0d08bdf0b16163c17941a182820cb419d82db1e9a16a45e38bab180e06845c385990c66307a0d0c1f90b061b8c60f8591182d040e8038ed5004603a42b884cf072e23e40b98f90804706842b880e9059a008c47c82530206235478e857305a203a45f08bdf162215842c4858f004a2b1c5cf8be509062dea081c25301d215c401188f91bd20b4c16684191e3a15cc16881ab03ee2fa45888557004a040c5cf8215113e3c2c5bd87590782068c1748b2083ef06ac2b8862700460c4c78e859301d237a412981ab0ae2189c2ce81f702061324260864709a60d044d5802305a60b340d084190ae620cc12282d100922a1c03b83c10eb230342d0855717a61b645da425381d237a401182d3059a2a2c550825304f22a5a011c2cd0ae2191c269834109920cd4260833b0356008c54586271dd5008e1668f1d0046163c2cd8a6c8047040c16680e91066091478e802311aa2f7c5cf8bbd16f6162410880490db22f92011c103059a068478e857305a203a42ce8b1b05da158419c8ac7173e2ef45bd8023184618c41398bed0b222f9219cc59d02063c742b980e9106609142b882d10c8e134c1a084c9098206ac4d5859315520ce41da8b9b1796120c5bb43b59e2601243188bb70db230a2176c0e91066091478e8be1175e2e242c980490db23082166c2ed1e3a0b342cc86470c8a15c477b858f076a2c6c2b28585185218c45e5458581d2100c48f4565834203a46098c170ac21ebc56843b581d237a416982cd1e3a16642c78b431e1e0bb478e82cd0b32191c32285711dee08545dc804b03421ebc53c855715b90bb620c86470c8a15c41668ef7034203a454c8a83153a15842018a69020a047443542cd9e3a0b4416682ed02060ed45d58b750b122ecc2018df30e1e1c8c34e842e876b3c7416682ed0206068407483b50b1216446098b87183e15840fd83390b090ed6081804b1e3a15cc1688565171a100c1da870f0e461a7455345658206068478e80e905a207ec3718c21182e15842c588eb1852008c2c242ed867e0cd45418a7f152e162414185651539) (ReplayFast.packedGroup 6 0x350c01681b919d60b045bfcee11aed2dae0f886e31ae6161c39d8cc91ad500ae2c381f10226044464e8cc5049600ac02780210db60f9c7698cb90e4a35aa2e9c05f036607547c78d6b011a15643a5822f02ce014c67e447f88d211fc2e941d98aea041c1ea81d90b412d9e7cf84851ac52d8e31b8d4296bb18ec6b14b5b8c76350a584c397044a2c2239dc2090e752d560c190751a3d063e095818e84a7094c686473786f608e414081e90c860d9439b907503063bca39bc3650c860dec11c8d1f1c361cda5a8c34b1dc92d261a588b8821310940844a6f895229ba5a1c50121092a1e09a8a86967f008c80a4b3980463f52297c4ef0a5d174e02485d28ac30d8c2b04051878e01420cbc50f032d2cce0ea8ce684d72e041354ab380562aca597c4a517612c6e840874295470dac5ca48b99546146a2a2c54519ca09c46db47a38c8622e20d6c7a3062206b254cca99219d2c6654882751cc12bfe2ed8d74833f00ac0cf8efa95ab2c6c56a4af980a612447a28d6695ef13ac5f941ad835a1e8a576c34b06d6140c554838901f23952570c4e10696316256ec4e10e712b5665d8cc304e632f2084c291019a0422568c35101e91d9e18287669597032453f4ab7869613ac0c5454b8bee152a552c10b0d8d25661848958952f10c454b4a9d8a26067254cc7011ca239244a34a8f9d6a34ca53dca7b193609461288a8f192d273e26f8970928f2a446578e608bbf12842ef452f8a22129c29745a589be146a2a5c12b1ba515162eb89cf04ea09cc66541ada196251a0d5c1ef0a9615140d681ab0b4a3bf254bc4f11a1d2a3e1268c98951718b46a24a858e06313253fc1ff063529ee1288d13049634ba128c251049e341a53cc089038208b2537c6091fbd29a643189e3885a1084435495983be378a4a1c3ed10c1062635d8188817b005c00780bc91d30de484b48e794de064a0cdc017001e066a43cc2ad06160b6a40dcd431a7618bc69e47b386d60a5c58c83c28ed30dac1a587850f161e3435e8e4b0d22063454880f707111b16216851e89ab0dfc070819884db0d1c26a419b8a2609b406e819a8cc7312c362838a8803100420186fb0f0a198a3afc34d1cee0e2239cc34b014a2d6c670456b847215aa39bc2391d8215ae1408ea10ad6098a323c34b1509189e72885208c371af472b8e7e8c1b0db4231445189ce04d422845d383f61242057c24f015d00de04980371cb916c614e8af71d61039e07385b10c02174a022c0450e6d17a603283bc855721fc23f902c8243048415586b50295177e26d851a89872f3426181d28b9b053c0ac80b6817f043c05f43ad80762bbc1d6856d0cc102ee33780ba86270c4c6a5459182222cc207ec0fd0e7115be26f850115c114e6496894101aa222a1ffc035074d0cd6820848a85f3250c05689e2854f27ec4a485bb13cd0a2e2c7822d0b510a1e19a8b51050e0cb47994287850e2ef45a14287850e2ef45a8802316660ffc17c806f046214e4145856f0c8e177c2c882a68517304419f833505060a2a29cc56f07ae2cfa234c0490ed10be62348bbd16660ffc17c8539067e0cd41418c11004629fc1188c1b153914e626484cf2082059c0b98f1488d311a45a882870ade3c92234cb3307fe0a1c2348b39165e2ccc1ff8c111e8511a6608802308d229fc53d8aa5151615647438b971e4511a66088023169a2cbc23485590aaa1e3c5b3446996723a1c5cb859116910ffe5a8828705d615bc153cb4d0c5e2cfa143c28716650a2e597887916910a1e5a88287065a132426081730a62097429c428795762ef40118287054e2f2c1ff8d0d16c60a2c53d43ff80460ffc40d82090ab2239c11884690eae1d547698eff0e4a00040138a8f151629e47d1860d153911a6104846917ae15ce2bc902088d3082410090210c360bac5f643ff97ea304c54b8bdf020e156c10383e9879215ca153cabb0c8e190c2e68023054e0ffc08383e916ce304c5338be087d30ffc0838ad50076008c1268b6316ba08542aa8a750af2012c3aa8a791f6a2dac2028aed07d230ac5aa43e98c8e165413f85e8850f2ef45a8802317960a1c1ff83e916c6093460943ff804629ec1268a9887d32d445de8bcb050e0a9c1ea821500463d541188916854f2b745fb4287875e008c14382a71a1a2a3c104802715f21c92153c28700462aec1458a7b041223cc7aa823085170f544b0428785162f2c011864716c62fd46098a970ab6041c10380271df61b4c36b875f0de20f0415382a3070209bc1f483e70b7e0a1c60b43e980762aec1d383e9204a2bfa1f4c02316c6009c1038107008a09c403b8b8707a63e7460384a70a710a2e5e58abb09a613041ff8ad505162fd46098ad107d22592145cbcb15aa130426983ff1576008c5658959041211a454c8a6907d20a2c47487b30ada189c118446987aa11a2145cad5004611a41ea828a92b3008c5b38a7b156e0fa41ea895895ab008c56a8bc716cd2b56126824b15a92b2e1d780231a1a2a3c565820915c62be636785e715f22dfc0d686270ada2f2257cc04915f12f2e55d86470c8617362b485cc9577008c19f832d04c60fec55d4bc997fe18a460182eb16fd2f1e1278ab6978701245e0c24d0db12ef65a88643206e19c25ddca4f0bb626fa5b5c02316d609346104bb981ee1ed21c5c425071524461b5834b09c2)) (q (ReplayFast.packedGroup 6 0x345c02284931ab1011610a83d5020e01ea016c021198a000c6b58ceb005a00ac2ac82091a46011462280511ade15a402787571da62b8c3928081193a09146bb803b07fa2bbc05f80e71ab207646b9404f988a35ac1048067009e353a033c02b0bd6348a028cc450056348c6b58209005a1c8c7698757009e17ac6a7404f879e15ca022c02b1a4635ac1048035008a3b4c3ab85eb1a9e08040378d591a86087c2c8404584122b8c3928723193a09146b783fd1e9100860108d170056348c0018d6b041233ac016804f04de09d46b980671ade1c8c769875700a2311407d804480a3000c6b58f191a860144037c57920420f2c0dc4045800635ac0108d17041233ac01687230dae0f040158d23008a068c53383d719fa2d9c6a740678042345c0158d23000635ac675802d009e09d46b9859504de08242ac856907f6327407b808f15c6092c0cf86d707ce0f041d4800f006a07b4622823503460ba467e404f809e311407d80671ade0fec5dc8c9c80cf0824031c723049a1ec2027c02b1a462ee464e804f00a33d546a7404f806a00ac691820907f635bc391824d0d9e1b4c77f86f100a20a8c6ac80f31f5e3b642b681b28043031c0018d6b19d615c40108029004a327462280631a4609c443f86e10e22013c6a780511f5e3562031c5710082031c5a58066804315c402080c716960084622806300cf086c02e80e91542353c2ca8d73081e09d410d8ecb05da04643c78bb71365018e0108c450ae2031c0018d6b1a4609c443f86db0dc21a84388804f1a9e01446ac878f1daa3ebc6b783e7193a03dc04780ae809f000c6b58d2303fa3e342c98285009e350c17b8ed116b9013e11289028043000c0108d6a805f2d6c6b14021842a40b434a8eff0556348c07d8ed51eaa353c24080511ade0fd46ac400399d6000c6628d350042353c7c78c45004a3ffc5568d22804334d40018cc519d600bc6ac9005193a00a40108d2300863b540378d16808700846919005193a023c07b856307ce0fd46b780af0d3e1a943b086d710be35cc3ba81ef043a06ec68b4021a00a327404780f70ac6161c0158d1709263b546b783e7049e02bc010869f03de1d843ba885f1ae500be69a8563008616240178f671a4600ac2d38d16805f33ac69a8003198a03fc20280430b12311401283c90836348c0318d43042229dc01786970a7605d4769804e80c708847b8404f9696019c1748b391a86345c1028fea8087000c20c8d35198a03fc20280430ac6013c1118ff0809f33142028d3501fe1064622811b0792216a021ccc51a6a35cc13a8d23050a00ac41f8d170236046411482ec805f0f2407e400399d6000c030805900ca018c67e8c451a9e348c0ed8d171a6a009408f8043001e07ec803844b005e350c1138f711de2162415a8d73026e1ac4248402f804a07dc0178d588007158c6758b4b0006345c59c8d231a6a16a41148c45004a00bc6ac8107130a013a017d005193a04044c2802e836f05cc6a1400399d6076c6918d350006356480286df193a353c037c24b005a3d9c62282070202012c3ad82210de6350a001cceb03b6348c69a802d0ac601bc6b18f67188a081c083875b0442350c15f81f108b60e941d583e70076327412581b70da61b5c351800283e333ac6228d771562012c0ba8ecd1a9d01be0ed8d2303e234d40378c4504463f1a037c49500de081c08383d3104208840bf41f181e6106469a8f67188a047410383fb1ffe35bc6a7855b049a0fa20edc02b1a6906ce0d98d428373358c7a681b38c6e35da08bc4a90bd100ae0158d4f03b631147c78d6b03e2331480f8d7304e6045c079810d0f6a327208bc1db188a00ac6a781f1198a407c6b981b91ab23e3c6b5803500be06cc0ea81170ba60f446b141f183b631140158d4f1f1e35ac0dc8d5903e209c443f8bb901fe1b7464e86f107f60a8c1268d6e8373076c622802b1a9e3e3c6b5855903e23ea43c78d731ade09cc12685ad04a2331443f86db0dba1d7476986f10b7e16f439181b9054213a401682c884a3076c622802b1a9e3ea46b9878f1ade16b47c7803500be07c40d981d50b220444170822f022e397c2a4853f02da059c78283a919fa110457c8f910aca1b6a039c26f00e635ca0edc0490056353c0f881db1ad60944248887f1ae6407c6624251804e1b6c7698ae30e4632741fd8d6e83b700ac7c48d4e805f33246b9402b83e2015c015802f03b631141e48d59200a3274125810119921b646b941db8056158c01780350756112c0f881db1ab20f146b181691e9a3d8c67e8d7719d600b408f86d483b700ac2b1805703e21e3c8028d6f193a06ec36785e70922013e77c8d72805f00ac0d9802f188a1cec6ac878f200a35bc133825112c100be015858700ae009c0278d59005e327455981011846156c23f826f1ade1b446b9404f804e00ac2c3805703e21b8c0838d7308d2162434b86951da6179c39181db153e35ba017d005005735ac3aa8d6b0b0e07c40d981d5079e0f1c1e58c451ab2358c015802f006a045c57180590d9e33142f3804e805f35ac0d981d5193a1d541e783cb188a358c015802f07ee02f408b47558b0e015c0f88c2b0ab21d542d0473b8b0e07c46828cc516d635ac2ac8a750e761d547bc8c9c96d707c46828cc500b22dac64e8f79021a1b3c1fd8fc71ade08ac2ad8723049a) (ReplayFast.packedGroup 6 0x6843eb41ad844208741f38511035a088c1308795100e0e6c2fa4261844208743ca8429083e1f72114cbcd09da342a10ec5110fde13c429887f5083210c43ca87ad0f3e0dcc10e4221854a417c79f866d0ff6201c1398220844713cc3368532835b136429981a1035a19b427587d0835b13b427587f0834306840d6836d04521ff20d6c511035a13c40d09053095614c415087950fea088c3cf41ad835a1fba0d0c1ad0fb609c43c282610342144c28887990fc20dac8334271835a1f6c16087990a2609c40d042c18582098624a84ab04c21f82160c1ad0fb60e741cd87dd0a1a068428887e104c21ab437d84990f8e13b43ef85610fd1068627881a10a610afe72b86bd179a152c73840418a220102155c3a1003d0a8e3048e90854306b421887ee84030804236869a8447108c150421f850e135a0fdc12b156d06ee1dd83bd0a7e003c1d441ad835a0db40dd87e7045207ea0ddc1bb0446087a0ddc79f0a1e06ec151421f8fce087c3ca4229893e08a2151c4eb07360e7425c86c30e2e1c1c1b68b2104022adc17e907c85430dac10e426b83ba122a111c41907320e6c65987c50fea2d1c2ed850b082107de1ce839b044506b613582a103760e6c0fb84f31e5210641b682610ffa42c485780c706fe1f140d687f483ef0a840fb426b84d60a863fd827389461f9a135c3e7073a0e6c3fd879f09c6143c38c86bb0e52113c2fb8e7b0eda1f3c13587b6843b032c10e421f8852087a0ddc1bb04e31254255905304c21e720fbc7fb03ee201a0ddc4eb0a1e0e741cd871903761c0439487850d3612541ce8271089e18b45904271892a12b425582610ff109a6380870484c30db411442518bfa1142114c39d073208a2115c61d18c6419a114c61d20ce141c63142198df60862111cb470a163742110c4ed073a40e42fc872a843f0e6c5af84eb07b508761cc839b0a1a1b240ca421b873a0e6430e847a84030e741cd820084331e14833420b869a433a101ce511c961c043c590cf0c66420a100cd15032503e61ce839b09721b34361819501f206320fdcf3f0ff907de1ce85f909ca1cac0eb41b983ee06e20dbc6fb036d07de349878720fd06de39881b683eb07d406680c9119d07d64d980cb114907c61bd81df05062a6419b82fd1319076e7288e491631076615686e483a304dc25a8af48387045c75b8ad083770e6c1ce86fa837312cc25881b78c3a11d20d9c5c100dd06b62ed8414835713cc33041a386f60c34851419f86da0d346d284df070e18cc31c8e9718d9066e280851c82e30554859817501b20374040413786e210942ed8dd6822f137447c41078cf2356a080c34918b103fe4a189da81fb08fc04d406780ce1cda074c06716a900de033803681cf019c0cd40e580ce173205fc06705ad02de0338268815f019c05b408d80ce0392043c0670aed02060338ec280f7019c303407980ce41d203bc0671e9d01ce0338eec80df019c2a8401f803e019e0d581ac80b30d1c62c405183ea2dcc6c282031b41013e2128ee68097137c1c540439c9239442878043032501260eb87731c924222022ce9720fd010e837869a80831104253848c805f070c55c402d89f21982015c233006608ba013c11f009a19ea012c04d011e1a0a010c22b0b51000e0108c45004a35ac0018f671a45000e69a8003004a35ac0108c4502c633f40158d1720062ccc6a14021800600946b58f630042345c8018d631a863b8431c8d76804300946b580271a9e3ffc0104027805e000c0128d6b1ec6358c1e6804b075e010401381db1a4600b467e83b500f21a5c34a8ed31dfe0edc1d9857f1ae6011466284051ab2010c69a404584fe34d436887231add00b60ed8d23000600946b58f631ac60ba46a1802d16fd010600180251ad600fc650402f840e34d2016c55d004e2aac160820b202d00960018ee11aee18dc6a180031dc235dc0b886351ac500860ed8d22800734d40228d4f004a00b468b8041004233140018d6b005e3d346bb80491ab20f1c027404980921642027c0031ad6009401780511e9a35dc2ab80451a9e15e402785a080a3084c0db404f805a345c2b88025005e3c142258021198a01640208ceb0eae1abc02781d1011a05a415a810d19fa327408f8029026d013e0018d6b004a00bc7a68d77005a345c024c22516c500be0018d6b004a358c0168d17005e0e5c024402f805e35aa024c6351aed0116012802d1a2e15c40108cc5000635ac7828ed5008a397c6b1844116122d6a022c571022e3c12012c02d1a2e008466280031ad633ac5a58b4d188a009402280511a9e01241ea83d7200e3b546ac8d6308b20fbc23e85e88093348c6228d6b00920b8402785931ae501266228d23009235ac10a8d59113e041c2aa80771ade1a542f38c2500e6021a028cc45008a348c0018d6b042a33ac01283cf00a23564371889f1ae6155c2aa8d771ade1cfc6bd4051800635ac6758025005a345c2498d6f09020404028404f8af6012402082730e96308c2aa8c9d1ade0ff413080be808b000c6b58ceb004a00b468b80451ade013c6a78481020e04046ac8051a03a3272027c0210bd63312022c021198a01146b9827f0e2501160018d6b042a33ac012802d1a2e2d2c2ba804507821d642498d5907aa041c3d285a11a9e155c59f8d770432350c31d8bcf1ac501160018d6b005a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9c19481df212904260848397052a414c18881df07320d3414e889503422a6418089448733254445b8ac114821aea1cbc29f0536254214ac8ef053a24220cdc48d12f104261d9847c819b3674066804b07fa21c407b9053021223641b582c909da1b1c5528e57037e0e6a084d05301ee153c45b40f788a22892066c87107fa03dc08484ed03360a5c45080cd15221b1c5528e570731066e1db89968213414c02540f781ee242414b88fe81ef0a7c14a8996809721c407b83a110e20ff402580f70212066c21283e8826f249414d8978821304244bb829113790426084839706f2391423f84df052204da0f3c9bf052225e207bcd9d00970ff443881e70096124c14e8895096225da025c1e707fa21c41ed84050096235c52683ed06d627cc57486c71ca21c041a68b25219d012e14f84df00960dac07b8ba503a5012e44188cb009610443a244059446284c26f804b0e8a395c360836108090f6e43884b31446265c1ed88b689670a5c4de88a1096313b407b89108927288c4a890ab142511f649a829712a1079e1fe887108fa12344bc8a25053e297c49281e70096293a0f3c7450d820c9c0f3448d853a289223ec9bf052e2892134cc4b1ca209a220ac35103190ff6531841507fa0ddc438848d1c8611f458e8978892313c4293821e891b105456683fd87fa21c407685e5019a2eec66643fda0a60ff220ac3fd10e21234248834d09da414c1b687390ebe0e242db87010e06394435e8e57082a26a47458239013a3f8475088ad064a196a248c3fd091a21c482988b71426312c36386bd1cae2b040e98a711d16254404e85b71fc22732168c4ad05a10ede1db88b6891b19c42f28bbb1bb51206754905487fb0ff42408b3487d30ddc72189691cd227a20cdc4df06ee390c0cd87450d7a395c56083e88903297c3a884df10e2293c1c590ab0e8a0d6435e8e570c9a3acc5e685f7128a04ac18a8fdb162911fe49a8e691315042608488a1126a140c85684a51341042626f848d09021094084896908fe29aa246c5030211120628e90a90e862ff444a4399837e0e62208ce5702163a2c0df88ac819b104445080cd119511fe7b490b488fb17ec4fa447b86ae09da234c3570a0209da22ccc0117a90ff633783fc882b105444a4451853e2492164ca4f15d22362013c2c9075500160028026804b0014012444f800a130a006c005001910a60028686883f001429e441b800a19fa20acc4b12d1104606480cb135d103e4df829718b1101675989cc87fb17945dd8d74826f04dc4b443e99d6625120e8c42503a10f6e5358e510e86012c50943c186961eca082c91115da03de07b810516b10ede5da8a1287670a7441543a192ee0fb473489f2873b0a6c50a4307885a28da084c8a1112a042446541f7860e07da1cdceb313e90e66759898a872f0e5c49a829b11fd0e5e148829511dd0bb6193891c85af176c20e904c8593004c22442c1904e1df215ec36d06922d1c1478e4084ef40f475a85de84c310742ed8ba884531c043a18773070e08862d28639139d086e1b5828f182a3bba100c2bd133107de1ad82ad0d32035a0d0c2ad0612263207ccd7d01f22a420bdc4ed0d761dcc55a8a7081f300142fd804d1d162c343be811f02620e340a581d31e361ad206bc6c70f0a1a6c6be8617028a2c5a005c08b02f500262b683a4800b0684270800b001200141ce839b0a0242f41608fbd0f0a1b1c3a2851d03ee086c11082291cc208041b98a911afa1a6c20381450c2e09840a58375061e158417a86b70f960aa435483510dfa03e413b80d684c30e741cd81a1217a1e1411486c71cc2140427087450a3a2a44203821b044213dc0fb8fbd092a0b043618a6f0f9234a4095830f0f8108a60fb81a109c20e741cd85011f7a08a43d682c88453068428084e1073a0e6c85e87451f7a34cc25287e08443086c0fb81a10a0213841ce839b217a1d1428e84191f7a125438b877d05821b0c11082d70f5a09841ac822903a639c43278b79025602742fb85b7193e385c69987ea85af068428084e1073a0e6c7de82c9894a1e62110c1a10a0213841ce839b217a1d1428e87170efa1b1c3c28fbd1cc22a4434d84070fee18ac738421b83ee068428084e1073a0e6c85e87450a3a3ef4363878504361eb41108e611522101c2ef87f283ef07dc16481a10a0213841ce839b217a1d1428e86c70f0a1e5c7308a91080e1f4a0fbc1a109c20e741cd85011f7a125416086c3217a1c0c0aa82d709aa2e7c0d084e103ed0b5e0d084e1073a0e6c85e874505921e441c587d28593068428084e1073a0e6c85e8fbd0e061e141a5836d18da18cc1c341f78f7207dc3e942c1834213841ce839b0a0212e2114c39d073608a20d0c1a110090a861b489ea84e718ac326427181122414041801e84c312743ff422189421e6a10dc49d043508061ce839b1ba2080210dc4a10ff108061b98200837317247504199a166057e06e80d9003d02361bf808d0331037606e815e836f137c5478eb2835b017c6528f04834306843eb81ad043606dc84c81b8836f141c1ce839b09da06dc37d849f0f0a08820dcc1ad07321fa43d0849f037206da10dc1ad17b2051410d84ed11d2201a0d6c1ad0ff9088683f879884370e741cd85070e66086a0dbc39d07320e6c28381b6835b12ac0d6421d9cc2101c54841ad835a) (ReplayFast.packedGroup 6 0x53c03c40e1870a200c07046a5845a41dc11a40e1870a35fc0704337866e0efa351c0db217504ee158813b20d11a866c58b208987139c26145158a2a39ea33dc299051e24021c2c3850336289a33ac6151f96045230cc08b1ce50aee24f82ba870b19d45c1867506f60db44be834911b61864156830b16ae06843808385124d186646d867512fa27dc18083490a1e1ab438281810af2297c38087030bae05147288e490d7a2a4434d8e7b018e185c52c84a90c32123a33ac97d13820af4528424184823aba328c36317dd18b609980248c333d54749414b825e052a2b5c0d9011604e40ba415381160c440b841219c921be434d8619024103865228a2701c21a8c32840e181c2194431681530ad5194607086750cf518b633a85d1121635c2070ca270c5a249c07083050ca1038635080e10ad6236a328c34b124e270432888db11d642e452f465190021942350c92712fa0db43b3462d8d42054c31686a39706236a316c62d12f91a8633b867b9382179457f8a508ad70d2c493836d0ece25f4182867a89ab257c3968a8682a7077c48281af06221a820a6c07f003d038626a837f01c205340a9856a8d43037c06d8a79003d04e609c813d003d1a7e27b835106ca34a40c6812b013a11943298ea088df0c4457e41a9887a126412841a7834e06a437c43538bf60d4c022441788de105a29ac4f30cda14d234bc4e9158d1a560e3801e8d0f2b5c833438585320c141c246838a0a429a33fc50f08761dba33dcadf16f5186e1ac861a8caf0db435d86bd03b62cb2328c4eb06da2bdc05580a31642191c3808e511c9203465c980d08c5b1db435d836d17561cf210cc43d0431181e59490828beb1aec56845eb8cda413a2f3c4eb135103466be8a91023e03440a5459380063a3c6b0862f1ad10e8611c837b07410cde2c98f5505090b7e160833705bd113e08f844e8bbf05140204117822e20f22e9c4df136d0e461ad83908b9b07d442245bf852e21d22cac23f0b290b6e19b832905b516f60db899c8b4f2e4c4c745a58c3a3482139c70102f6316a0cfc34d06da14046d2819f04521c0c7248e5704e631b207cce8b0ee6394407c456b9d8201e41b28e850ad510ee21d871884ab0a6c12a45a1913216ec46f459586f63c822c4c0db01be007a2c3c299120d160625285188acf10ac422425786ae16ec3b680ad0d761afc32886f90dce095a2a8c5db119d111e7aa844684f313fc13c44dd807e154216bc37105ad09e626e827885230a440798566891b1234534410986f604222bfc107037115ee1bd89588803142c200457986d6239a204c497081102fe1b080be8aef0d2c5ba457589c22d222b9c36300f6197220eca0f083a285a11ec4ff119d08ee11d823d07c915c61b4828f18b5098626e82608523266c14889548acf1ea414e89388acb210c711420f841e363a2aeced50e1a09922adc58f1e7508566788cef0c6e33b2103c215040e368216fc56705bd0ee62c383b88ab3195c2e18d248aaf12f425d848a820f367408345558476026a2a8cf011dc2198202dc05b00be418a258c42508562782249cf5520820bda1fec51708710b266ae8d1d03fa34aa0f0c1e11149090e29f82428583340413341e183a2233a08bc42b1359041e08b88571b22045c28b82c1037a078408342c19b22145c08b82c915d50a8e27b8a6e83c3109450b4117822e364428b8a6903c1045e08b84b105820a8c24942c1822e12c428b8677018a0ff20ebc5171669045e08b842509c20e2c3a281d709620d841a585170cee356c21b83f9037a316414f86c11255075e1a584e1022e0e2c3a7869109661d1435e8b5f084a145c33b89ad037a075c16089c483af067c4dd411789c2145c33b8117037a292c25085810e8a395c0eb8a54822f0d2c27081170e8a2b2451f453b8a7639ea2a5c3010a7b0db445c453b8d7a1d142ef45158d7a1c0c38244b3852e2afa160d03909420b02258c5170962138428a88511092214c21084ff0a3a1d1435e8e7b10aa12a423f84b28a2b12c453484b109c21454281836b0a3a1d3c3488c4909c2140c5ac80c706d6212c42684a50696035445c8837060a08e4162881c8a2b12c428a90b9165e2042135c441095209ac8584515896242e440644e59ca6312226cc4a5117d04162708104898704d432344b98a02222225ad00704cd12ce21c8d528963145c21c848d026d09ae0ab851504d63cf2249c48d0a2e041e21c8106891b10944f18a3088ff1294428447d9cf62122228c035007e05da208c36b189107ce76a856303e5103e2818b2a880b0a5c45243fd9cea19e457543e9860a0a4c18d43db897a3f8a1e0c4a110250ede25089b8822f045c1c58a3e82b7185c306415182b605421d9c15b0916017c0bb43a185621e8a1cdc1d1142d0b26212842b140d0ace25088b482a3054400f41b9809603dc0cdc35f04b904260ef8311056503de4388a25037223641b58a4f059214347288701069603dc0cd838881ef0d2c46c836b071204242a780f68373414c0dc4399819629fa183cebf0b010a5614b8aca8373297c0258871144a0a54183836509c20d2c280840f0a3a1d1435e8b5f1352290c04e81b88297052c1cbc6b900190a564bc81e786da2b7209bc6771ab504264df83c111b103362e385c300dd012e531887107fa012c066810903ce0ddc09b83192136)) (q (ReplayFast.packedGroup 6 0xb5404690910721159e72b85671ce10e46270857d0a060e44281851b0e8a395c2cace710bee0c2c2df457d95f622321e0c35b039d0e46856895685ab0b5424a83910dba0f0442e4391820a0b5424a8381011a13843558391078305045b44391870215f418283c0860f17dc58a42d58696165427083070a0618441c8851b0e8a1af472b8305104a0b5440c4307870202344058809060a0c1c18d4595820a14041c0808d1016138428d87450e9e395c348831b05fa1b5c4e785678bee16fa1e0c2b30ace16c41e043918a06146c3a7869107220c6c1058c6081f70c2c07d43918a06146c3a7869106d622e45d18af081f703ec0bf83910c860d8c1ad439181f605f428b85951aca0dec0ae83910d55165667986728afb1284440435b855a2f9c07181388423145c38640fb8a2e0ab45f380fb0c860d8c2b080e3027205d40ae84ae81f70dec24a808d0a2e03ec1ad8b8e81f7145c33c8c471a8a34dc405821109c2243418e80fb1045038e0c28594811b0dfc156815517120c2c5f38f2d03d642bc73690b3098a038c09c8175025202340198f6505b9107e0018cf708e6351a1efc51b0e8639443a2837319c6118c5488d7d064616b42be861f08e2107c7de840d01220f7a234c88d08d222d2391c66314950f8e27f8890847f08fc06d83e30166026a386c6770e191c5e6f58744841f0f247004207841e081c5df420f9bb2083c63847138c2e1002388c35509c2062a387c78305090ff61fe848d0e1d1c3628b8439091a356a03dd00f00f51bf63a28ea48df3046c08c807f015d1bce252895a8de30f640c9414d810a0532376c421118500de01b817c8dd3128446946d7902e226c85588d08d8b0d64281867d042e146c75b83d88ca32ed44fe45e782822db22bbc4a112e90dbe1b785768b37024c00f447b9432284423d894c8acf1284449444f810a007a11ecbb5142d01ee1db807b047a289422784a5146d09861b78b74847b0edc03d8261047a13842b3819f14a9159e1a584e106de140c77780d51ca22d642108229147908f61db8a2b047a132e2528a02847b137c11e426180f60edc130844f09420a8c5da8a4a889f0dbc270857684c301ec1db826109420a8c50f426189c208f61b7867d01aa285a03dc04f11b2013c03d88bb0dae237a03dc04f076e132c11e807b118e0984467423d86d20a8c22788d3094208f436944cb809e22ea227c8bb051e22621dbc005131d04ce026814a822f159c08b412f89c20dac28187430e8a394435e8521032a38f44d48133025e00921a6cb1b1a650016807800484430f640ca4005809e00141db850309be1f0c4cd836b069a08a413b8e510a4206541ec86bd0d861c0c3a2877f0442082a1ecc04d089e062a1dbc4df033e2272002d00f0009079635d86331875052e1aa8ce10142062c014814a800b013c00288a5133626fc1b586c480f7145c3284005809e22944e282a3076e0012021c30b02ba189417b859b091d00161518503008621dc28d87430e8a394435e87c3133626b41b5831d0a422adc2f380ab0146338c59186d30eda001418286ed2191010e28b867706c6140c27c865f0cba170403d899b06d6132c591874305fa0c1402181e512050e6e2068682809f013c1cd898f1832266a038c07107620f62372c5491cc916064a489e71dd227ea1cdc39b13da2d1c3c586ff09c216044ee42ed85da0972371d0ab13951b8685689668737041c1cd46df893a2f72204c5db142d1006270843d092e1004204439b809e30641cd88568803100423a46d18afe1b1627086d48ba7125c856458189fe10842c045bf8d7a2f340958b148b4b10b4854404f8b4a013c4c745a58702145c33b804f0bca2bfc4f6456b893a16920b0ce4904e5013e027810786fa0ab4859830b02aa247406e856a809f013c083883706da05845ca892d0afe2d0c3c586ff0da2393a0b0c04f020e20dc1c087010e0e392437f8b4318da3a9407b86171312058452984950d8a260a083c04f020e16fc1c084e10ba61b7c07b45d389c214041b682a302ae2104250860d0aea185c17e8abc8b7f013c08386d7108d0b5655a85d2820f013c08381e712620db421284e115c20b545798617062e2a4a2cec42513650e2e24e86e2809f013c1c5884d168e1e2c37f84e1057a34cc2bf88288717013c1a5838b096615fc383849d0dfe154a027c04f0b7e041c2ce46df8dbe34ca2cec4e106d21b8428086d30a360a3c3a1859d105d1b861c0849d094203dc15186e08dc713f45c846e190d20af441841078702041c07b84fd09c21b745c646df8e8639245a146dd87021aae24e80f6809f013c36f857e8ca313e42e48650809f16fc14b83690dba138414b8369009e1404369404f852e0da4250834b0d56140402789668dbb0e0415180f709fa1b7236fc4fd052e0da436ec49d0da51b5669985e10e8516fe36a86d709c20da4436834b09fe1b7441a857f093a16fc77246dd86960da41478ee5094a219236dc4731aa11b5e26f819e8dab0e0428b867314190e2e270834b0d5612cc38386ff07162502369c4e116a11b4621289868d9f0dbc83246cd81ca04ec05745ff89521f02144d0550bfe04d414446c9829e1ba2360c37b16ad1ae66428b8b079631da35bc03f07511ac60088a8884f709ec6fa46af816a2b92354c64300ce39f406f80e8847708ec26b438582b2) (ReplayFast.packedGroup 6 0x26a20f3c299076e175c165887a833339ec45a41378332145c09b4199892a147c3a786910e8a1af40cc81e71cf6287a0f3c5170cee12bc24a80d902ba08dc1fb81e6846f11bc2d48d6d082211740f288c0833300144e885170cee036424a8cc70a3e1d3c348800503320edc2b885388333145c33b84950a3e1d3c348826f03320fdc06c8005206a16a46b6845d1552303c109890683cf03641b6834707120e1c17f811501160a342708e7b16ea23f20e8c14303063d620ccc0d9000a22a44eb89c7020a24f20b8cba7122d05261cb814882030d3c1b68101056e16120adc1b710b10486356885681b303641bc851702b5036606c821081bb0da40cc40d983a2048411b80d91706079c0d840d9824213841a590b301ba055428080d906da04ec040801f010a05c40bb82fd092a22e211bc1d1024213f41c584e1170642cc06e815502a6079c06c813b0102007c042817102ee0bf424a841d0a321d0c3a38e490d16187483386410dd6167c47b41e7a16603740aa830f01b204ec227817083a3061c0904199851e1b4a0c3d0b301ba055406c813b0555055e43585db108904860c382490f5a055c09081d1046d055e12481570f5a061c09082370a0213841b681e712ce109425c8cd10c2e0a7c0cc88ec8493061c09085010492292424e86e0849342ac4b94237929e42ac5084121830e048443741d183ce24cc0e88966830f048411b85010a761404002804f06fe09dc1248155030e185c13e81b90a02001424b8e81215a1d0c4a0872f080109f62808871109a3a0475c840084ef00143d688490dc624ea124c00501ee21242e9893a846f08dc28a804e846f136c0908155046e0db428084db000a09240f38941084a12e46688617053e06644714249800a213a11bc1350602191a0ccc3112149061e187818682432e0c02784e106a239b40aa837d09f604841878199092a146c3a286bd031604ac0ba808b05d906661be8198824342e45c18237024225bc52489b5057a286a090c1210d5a013a11bcb83009e079673d86bd0df907565c1804e836342cc85c80c71416265c16b8a128333055430c817d123a0214158819882b70c3c16641218a02013c85990b902aa0df4063899b06e2102433487850f0e1e243498e6312aa08dc4cc827d0552289450b8a1f03aa1c4c17d40fb847e1be406f80af2116007a046c56f0b720f7a002c4e1056a023403d856b0009023609081b10bce0714185815b09c203ec04688df0ace1d1469988d88363056c0d841338ee61df4728838d04ed03ee09082b501f60bc40998561061607941a5844b09c2092416d8d3314c509261a587450e9e1af434882d5181e08a6182892a83cb13841a5836b0a060ad40a0844b03ca2c542fb82290c9a0a8c1598772845334cc4bd41e589c20d2c3a187450e9e394435e86910a420794607830511e907961b58503049208a20adc1212122056a099c2f12122140c270813303c90bc62f3812085b70a8c16ac4df06d6140c13982b38492189a151c1410d7a1b0c381877f181e273c17e830684ef064c124ce51032a069c1ec40fb81f6071618b82ad03be24145f381c5003e036c56241e58dbe146a07dc0fb0363145c1fe415b9b22031207dc12101f60a8c0ad81b881f704843a180fb062e18240a082db0bde0cbc32d415b891a393a0a5c17f02ea12545fc4121811a048444c81210afa140c270851b02670b543a14121811a0484374814b0702138409983630c86145c33b82ad06160dec1ad887918ae180c0ad81eb169e06c20adc2ad06160dec0ad82f28297023409082b3011a048427081330a02146c3a187450e5e1af43b6814b212222d20a5c08d0a020dec18582ad06c6145c84886771166197c27c85c10ae607ac178860f028a11dc45b412f86d61db40f2873c820b04141b5835509c2140c28d831d19c6085c3a18745009a1af4191814b073604ba090c277024209242528a34824309dc25084e1024109de23d84a109c20dcc36a827685ab0ab418586c084ef140c270851b0e8a1af41aa867d042e0134191814a84930dac1aa84e10a06184418e88b9042e0a6406382fd028a2bf44904133811a04cc1248893011a0b52124c249026613840cf83590a06424413b894e849304cc848895706d62eb428184e10aee0c7410b88b9060a031c0a282fd15fa23d2099c4e10492067c848824902660234234424982660f8c270808d212222f430681d70c2e0a642bd888683af14041b686d282670f8c099909109c20d54281851b0e8a1af472b864f156a075a099c4e107c64244090813314410486281851b0e8a1af467083550e86394415a836b0c220c742908249009a3924833812082674244281851b0e8a1af43a18e491ca21f641b98d7d1522419c099447ba122287a1f1c3e3011a21f41f184e1011a1284848819f1169111e34d8d7d128e185c22343e389c20f8c84883550a0609dc0cf8a1e87c7128452e43918a06146c3a2835904ee0c8c36242d591360d641f1827681f703ec16a864306c60e421e0c49d0942295a1c8c2ad06160f0216ac2d5072211ec848847e88f711ec0a08391092a12745b4804a88f7424423d457d89421bca23dc57d09c20b54281866308f515f61c882d5011a0ace84882b287230e4416a808d0afa424427085030a361d1472b859510b115f62708817101e0c542b38b028723))) (q (q (ReplayFast.packedGroup 6 0x145c33b81bd09c203cc25280ab0a361d0c3a28e490d7a01ec1b982170cfa41fc08f802500a22742012ce490d363984728850109c20d440f284151a52069c0478029025a0344067802480f7140428d874f0d221d0c72488bb0e0a2d0c03d88b08157129428084e103aa146c3a786910e0a283c28084e1094a109c28c87430e3a392485c90b3036208f406383b107ba104a051c9a7176a28ca026c4e10daa0d2c28083010e0a2fcc323857915ce1c0405180ab025a01347be81a7072d01461db84e10696037413084270936047c02840cf881a034c0678719085211c42f6843e847b26545c98a12817f0c2c05f4237868e0a4c3b5421d893218fa108c30b06b506361a882888307141415d414b86f63eb2098c50708ed041e5c18106825f060c1d0411f856a01ea050c6430ab10236270834c800f001c4b08007043a26040508276800f02340038863215628c2003c277000e028628184e1023e13842528236800f09dc28185a5029600140038277011a04bc0c685030b4a0d5427084a5047a146c09887430e8a394472486bd19c202843c980d1160221120c6c5030b4a213a097c18d09ee001c1af82770a0616940468005039a213c2d48277031a001c1aa812f0519052e0468874825f06d42cf8d10811b02340458007063209dc28b82cd06ce13841aa827d02961254095823c811b09dc0c6821104f2245c1aa84e10a0624ac322891b011a13d449284a9123e108409742798422001428b827913ba06d433787bb1a3109e610885170b5219bc2cf8d6c8423001c13b818d000a0d7c27b81cd06aa084413c8917051b1384252823d02560dcc36a830f0bfe249213cc1b506060c3c68442118b52277448384a50b3e3574254821084ef001c28b827706320dd4166427781b2230c00288b1000e22142d4845d06060c3c69e418d831a25cc0c681e5000a2522124c32908f1063606c818d04ee092413c84e10e4509e60c6827710dd092640990ab119100de01b817e831b001c187800704f209240c68495000a0dcc13e808506ea1f0409581430e220ac468d427d89c2140c0a5817d025605146d3871084f3063406c8277094a230213bc4a1031909261e0818c847b140c38b851a846f0dcc1c8418d800a087427080d9046e0634281851b03ca1d1472b8e8b14b908de27088b10a060d5428d87451cae27ec81e89f0843b066c003421189c2140c28d87431c9241fc4fa4203860606d414d832083e316ec51541d782ba39ca0cac5010a7900360ae8618801716bc2ee86850ec9001e005800d09c2001c0638a1706e6103c2108a028017002c006c007001a140c063836b032a138418e834b0a06080a09dc14f0275003606c889909c2036400288b10a020db40068c490e0e1bfc28d86ed09b1066673085d703e104be1b984e11bae147420787430e8a103421d861a801b13840064007800e084208fd09d094a1a22082c651132104067288e490439023624d808c81bb2d6474f82751751014625289d2801b14743a2874f0d221af44d481011c79001e0068051000e08f44cd400d800e132c07981050896001c028826f09c2140c28d87450d7a1d0c728800513a21f544aa84151a5204c4096837319c6118c6be8a9101420134012800d081a42f423885ed0de9014606c80071175002e06c88ba800f03740eb8007094a28c45da89a4800f075c06e8051000e259424e8979000a25240ae846f11e60bfc60787070dfe0662003c49d092a002c270826f01e61294382812f0d96001c380400b800a279c005811e843728b43228a3c83cf0d2c0f3405181ba041424e823f0a2e129451b815d027611bc33b82ab122e16a4419807f03d201420f3c57908da1a820ebc0dd01b2129446140dd83ae13841b585030a361d3c3488c49000a03744a441d781b200145d988b0820b041450f84a1020a287c08284e1000a036445d85030a361d1435e8e7b13a1001e1b585031ca239240ca8669080e0dac2818521000e06520ccc27912d9047e13c89ec820b047c082819903ae07944b941d7820a047c0cc81e514960dac272821b137214840a281d7053211bc49041d79552108451a4007809a10bc39086a70d66001a0ccc199000a12844f8400b869613841b580050e861d143a78e510d7a1a44290818b219e316c0a2812b05fa002c09b4199869613841b585030aea085c28d82fd028a1d1435e8fab031504de2c38948823f047c06c8137031b07944694137800a1284455411f81b2092406c84e10332079a082c0d9000a125409b84e1020a0634281851b0e8a1af408f418d914e079445a411f823e253c73d893a823f1db43888a09026a2722082c13709c212540eb850306d6146c3a786911892125427085030a361d1435e831d06d6085c0268743000a0d2c0c5818d06de047c01482f9011e04143d5893f1282106c1ee86b50d063df20ebc49501b2075c2708495046d079e28d84ff03ca23220ccc7450d7a39ec46940dd8a0613841b58217028a1b4c06e8299076e11bc4834137892a036409b81e709c2140428d87430e8a394472486bd04ee06647308a91080e39ec50842779c92394400288a71cc22a4420389ca83cf04dc20c84951766079a11bc3470a02152a0f3c49501b2075c28184e1046d075e00284e1111614041b681d701ba079c67142378a361d1435e82368493001445842379586) (ReplayFast.packedGroup 6 0x3a64e8884f0a1e03a417e8305120e0d2c3d9898f0a9e25245208701154503a628789d1109e0a54074898f053e0a74483854f129103a6002850f13a20dac4fb831b0e0239447248193210641fc0a2861713ea010406cc9f101b227d407489d106e6143c427834b09ce1ecc39c898f1292153c4838305053e0e644f640e9800a27dc073c4ab0a2241ec0ae8451074d03661b9906701b2274442780df89ce1da206cc9d108ce013a06ac9d1009e001406a88b113a227dc28884a7088205743b7804120c6186438085a91eaa41044838b991641035606a90b913e9035600289f708ce039a026c0050bee27dc4fd86710bf20a944f88f3f13ea187402687731c921cbc34d80d51161013600289f7054a25244fd83570b0213b453885b701b2263c11f80fb0032013206cc00513ee0a9479f89f509de2e4c3c286bd095a042206ac00513ee0a9479f89f517b205144f6818313b9013627784ad152e0204026407b8c1201ea03cc0db00f1007625b897f003a32aa03cc1510f0500760d784b7003a097c0ef807904623af43b840798126043444b401d896e06bc0ef823906f6007406f80e900f20ac41a187e51f4a2aba00ec093017a00747938897016e07047d2855f0461024600283ec80cf2d1c71f82368017141c1b684ed04e619147288e491afa2a4434d8e610c4211c438c8091081a002a029c3dd168e1e143c4878b0df61a3472580d4809f0014027805301c227cc4d88a6080a7414c027806706da27d446c830116421c040298b210e021cf43508e511522031c6be81450692143c0c085d70c2e3a4c7ce8e511522031c5278a43020210c458540539c922eec730404f800a045c07080670ce6036408f8b83000a0c0406c80e10242014c02783110cf5048600281530cf609b208fc00501c227e41b680490d0e27bc0c389e481b3001407080d9000a0db44fc816120cd045e829811681cf32cc07384ad13ba27b41de85e5131e127c1d885db1c09045e03386ad06da1874833878b0f1a392c34888b10a0e0db4122871f18b6064c2b880c7028a04dc237898e82132a5c04e818f0099027e1da8b9b0005019e033809f01a600141b68109115e2982084c005068e0db4283821d01b23b2452d8b83138623ac0a9892881b300141b6861d06023b2435088dc81a700144fb409f80ce027c06940d58a0e1b3c2ed80d5082d034e33889fb13ea13b4024908913e21e1425684ef1962131430d409f80ce027c1b686ad115e25ea04fc30120a60362033c09f01a60014070836d13ea27b430e90670f16392c82988b11dde263c38f80c700cd023e00280e1095a04ec04740d381a60c0406cc6ad11b2293c5908bb50e022b7c4df408f80ce162406f808501d2023a069c00520a6038204fc9490d5a25e2014c029154502360388565108637bc3198e3280e317dc39388431c4a18e46f8405987ee404a029c0050baa09ea028c4810d35013e0028a28809b3e4426283f70a6100be0028a7280531c047288b3a800f14243d94005800e001402790910a2e1c6c05f40258c8604bc0714007804a014400384df0052067c4e8400780a200a401789fb011a13f400384e100523604258851d0e8a1af400380291b0227445af89e6805f213c014c029093a0232014c02500a20234356808d036e00a4017808d0aa61d2438a87431c92001c027870b0bae281425b842d143201c4487402f811a1ab40ad4029809e00bc0038acd09c202342a987450d7a1054694812d00521d0c28b804d0386027c33b80071b02013c11c836506f613dc28b865d1d76180406681eb0b1a01640aa8867086e340c6d78053034a052202cc05911650136090808c805f00bc27085010a361d1435e8e7b06a2013c003805101a60db40ca8ce3009a0bfc2eb84b71245034e01784e10a02146c3a286bd1cf6395c7458a20805f023423380d3009e145c0038d7f06be001c11c8e910b9242dc6e1802f1eca042430940d3811a1ab4046805109c2140428d87450d7a06c406981e080b3047c1b6804f1bae01642eb829f096e2212027c04f011b001c012857e809f01440468025022e13f410b804f000e360406c836d037a167427081e5138906f610b884481b3009410b80d91071045e10b81171089036608b808d042e03646c085bd009d045e27080f30a02085c046804f022e14743a286bd03aa06f210bc371000e009436841e183862822046c025011a078440a808d811a15fc0034201908a2ed443540e386c20c2c0718211055a3eec5f3869483cb013428e41db853a22620eacb5f135906f61a88992836311f442a41a78b1e0bda08fc42b118d03761938cde81a710f424e825081a3397c1de806580ca0452067c7851c920802055c5511149023e11c837b00ce1e8c06d80df01020b8a026c3510e8a254c3a74025800e367428b8677004a023c0038b8309c2280c461819f06da28f4354804c811f0144047404d89c21b543f18a0313ba03e40268a3d037a28b2047c0250a2e19dc2f29046804b014401284a50a02001c5c184e10a361d0c0478adf1176067c46f408f89c214040038b830a361d3c348874315be22ec38286a9116101ee27b84dd08c9009601280519b3a001a012c0250a021384252851b0e8601440ea83b700f60dc40ed83910da628aa028c4a509c2140428d874f0d221d1472b87051d1628aa012c501000e)) (q (ReplayFast.packedGroup 6 0x403c02240d586f638a419382f305ea09fc06a823f01ca1b240a6811481ab403c1bd8e29064e0bcc13f835d03be19d41af83450bae17440a9815b01aa1a3c0b040d58bae38a4193835f06ba0dec0a98cb305ea05145e280d482b70dec17981df02b606de00688f30b7624aa0adccb306f60bcc0ef800d12561a5c442415386f638a419382f303be0d741af815b02a505860b081b71b1a084c6cf41b7841a08146ea415ba01e0dec714832705e609fc1ae81df06be174417a85a90cea06dc58881610866056a0b0cdbf1bda08246c9415b82ba1d4c10281691b75054e0ad81610c8a054a0fec03f1ba5030606085fb022d06ce2e281b2838f0d8435781c705be098a0f5c3090d390796070839283c307641e38c8c83b3074c0ea83d1078a31ea0eac3d507a6083a0e9c6b917160f5c1e68df88353119472d81aa834b12f47ec419fa0e22a5a0c5cf3f0755055e7a68e90828f3a4433840fb81f6295a090c56d0355042e07d8a3680a722ec50b850d001a266c50b88bb144a13ac029402d867a08ea012d071074e39ac016401d87b640c2006c121004a00745078147008a414c18588c7001a291c321856106c603ec52184ab0f82084451f8bb5135900360128a0f0242414c463836b028e0114185801d0c9219c40858d4501f60c14521891b09560032012c121028e01148299099118e07dc523401d8212062c5218a0f028e01141a5836d0a0e419c30e878d02ae1a441828b950966246c4b289ad004a00720c5c1090242283c0c58147008a0d2c28787b302ba0ab418589ad1fca178c30b891b060a055a0a3c2b50242051c5079099148e414c46380450fda060653680f8828f01140a381210302062e82988c6830306041808109068e0dac1c187011ca22ba451f418182120a5c14f89ad12360d1c09087050e0239248298199118d051e1c0804506a2048402784ab060228fc382850b0e0242e40c08e511c92231c2ed84471359042e0a082b5024212b4277834b0ec6031465888c70216291a07dc19f0a120dac1a580fb0c3a419c0ab871f0f0a1e2c17e8305018e1af472589211afa022c0a281751626045207dc19f03520114273834b0a120dac23381a501f609bc30e906702ae195c38f80030f1a0bf40c587410d2204ac1c481d91f2e24ba07dc19f09ce0d2c284836b01e6187483380fb03a6086438f8785028e102c35e8323031618b44d441a58092067c0d281a9008a0d2c28489c50c3a055c0e28228834b067c024861d0cd629520cfc19f20a6069207dc0fb20cd074e24c843d04550696469843d09320db4283861d20ce1e1c349847511860ec4467419f81c2047c024819e834303840cf415786da181a084c1a50212414c40a410982ae042443a415783a642640d2410989da0424438835302ad04260d281d302ae14440d084ab10ea3a2c3b98375061e05743e08e4902fa042434d41d382ae069442b83470a1e0c0435685790d42130c43881450c2e010443741a18a2212ac111415783a601140ab81a11045055e1a580450a1e0c1435081810af2185c0a28baf02ad06860d0820083a7011480788568387038433741c18a6e3cbc29841bda15e013a0bdcdb30f0104ce5198a2f1d922752098c03b023904365c084b4821713b422584c509f6119409990868213185c01886c91db90406086803681f71cd409840d58b42231a069cb0f01a6003c86340d3961e3bc43de8a9514fa07f4540404d9aba11ac6a5404581a6011482988b0808b035407d8045109e040402640fb81a6011442782a501f606f44fd40fb8c920dcc08489491a6e03ec0bd85e113e9042608481c113f6034c022884f054a042c0638119013a074c35d8e4902020ae42d389f48383034c022884f054a06f62f5853513da263c288866b0c3a27d2085c0d3008a213c54886c71cae1af415281d3013a0474538810b0b6e3f3c1128de8800b001449b40e1800a038205dc005017503fe00280fe836f001448541b1800a20020d2c00510e5067e0028a64832b001446d418f800a28020c3c005144d060e002897c82c30014478415b800a24a20a9c0051231052600289268277001448a4137800a2942096c005138104860028a44823f001452c4117800a28ea06cc00510c1030600289da814f00144d14045800a27dc1b980a7008a12b429b89ed15d21b1c35e8117000a27dc3b68ac113ce27ec1fa87be814f27c405380c1131d029e05389f501b229ac36386bd0bb2045e4a4810986ba30da060c9f1014e27d406c84e706e632a44a48eb102121aea053c00513ee03cc28884ab020214cc11184f113f6279c0538459131e32a406085d1054e326a084ce5115d227b2080c00513ee19b407dc00513f627dc07489f10baa17e42558d6109462772074c3730a1e0afc3c286c70d36064c30b85de809b01144f889f5009a036600289f70cda3aac4fd4045808a112c06c88b101d206e406a80050a1227dc3e6866d13f60d6427683730c3a419c38f87850f161af472586f081d3001406c88b113ee12b4277844b0f9a144422080e913a219b44fd835909da143c1b9861b0ede1b1c35d8221032503a606c88b10702035206cc00520a627da022c00513ee12b4277804511623ca413582a5009b013c4e84045800a27dc06a866d054a27ec79f835909da27d40228d9d0099035606c89f101aa03a206cc44b01b1) (ReplayFast.packedGroup 6 0x472050ced70d61006e05a811b003604bc2c4401b81920d9400d8e91016a056c07081a5035219842e3818b075a3ca40818141009e014a00dc15b06ca19842db801b0cba3a440708525023a02c41d68453014103262b6811d017202d41d440c581f6287a048cf0102420ea2019c15b09e60242011ce5f095600cc72f85112082347c06280230a61031625f83db0aaa0542011c0231daa401c1f78c6481830ec401440ad8e9a02b4651824d195902b6125824f1b3500be06a8029805200bc50140a387d60012017c02f1c7101ce3368004805f00bc002866d20a6086c0398d9d12c501ce0398d9d111d01ce0fb87e303020112017c02f061e13c433680ef20a640c4039802b146e414430e906700061e140288e990e8202b405188c4815b395c7388db3170a34fa039c4f101de40c4829866d037228f4461861d03ee0dcc536871f1096032c0994029869602a403988631186143c3d989a5146201cc431802916762584728854f0e0205c2054d0530009023e30e80f680e700140478431001a28c41ee80a90a2202b446184ab018a01cc51a84e30cfe1aec38080c0818b02b44618005011e10c40068a3107ba02a42558bb5134a144451e864509d2258433f86bb0e021dcc5e6820b12e2058416182fd168a0112056d0b9015300140549053118502a6002808f0862003408580a900e701cc00240a9800a023c218800d14622ed44d28381147a19141438961017e013a047c08f147a00142799031146e042c053c6ad0ac20112047c0050702192404786712126042a047c0050702144425581c080f7023c71a807b1c75023e04786290c6a38b2047ce370c56389a03dc62f1c5501ce05480a7213201cc03d82b5015a013c4ff808f13fa1874335899080f7426403d8561138d01ee05380a9213201cc2b0804e80e70f9c2888441094e1dbc35d870100e601ec060cab7164204ac17e87c080f7252c4e3836500f501ce25384410a221dbc38086bb00e610444a584eb0d3e0412039c3eb018a02b4039804f138d01ce51b84ef06ca197475d85c300e61874356871f018e023c0bd80030bca26442cc8544815b252c49e86ad12b902a600280a906e612b484c830f09d602b402590670f0a1e2c35e8e4b1afa05140bc812b028234a407c40ad895a144422087c101d21dbc095818910c902a600280a701521c0405680c10e0a280a060c0a90e021aec060882d109621441f4882103f607aa060c0c90e3e185c30e80f702ba0102056c0ad1322047c41d40ad800a029c05486bb050e0dec05680c116be271c096894a818320b409b884a815b00140548701015a1c1442840ad800a17d4054c50f06e639447248d7d0cce41fc0a28617008203da053c50f173a1e143638703015a035c07f80d90e0a0f0c0c780a7015213dc580835f01fe0ad406c8245027607341ce40a98a1e03641e180a7015203fc15a818701821de43bd89470dee1b9c0ef82030275035e05680e10c8a045a056cb9d0e061b1c3c2876d0d861dfc77480ad1afa0514287837320fe199c30b80411472035c4ff84110ae22a9c4ec89a1038a244a06bc1831dde28ba056c76d0d7e1b9c0568b9d0d8e35f40a287850a1e0dcc83f86671cc2185c2eb8041009603dc43880d70f7e0f0c4ec85b7134209540d18912830f045c07f85bb0c95060e015866d07d626820b0c7850d8e2b6a0a4c37b1d8104de14380be825b2c7c071411f86960dac46682a1133d041e1d48ec7074d03e65e689de819f046c12c810880ef39ac2b6807708be0f841d440918122042205dc4ab02ed019e1c0804e800b03e40228005032a00bc0c38067021209a409b4067834200140ca802f030e0dac07c88af008900be0cb8109000a06540b0812d000a065407c804500ce290458080bb0d7605241af8e7b15a20c0c08f800d09ee00bc0c182390be100be122829b036a07346c3400586fa019c166802f06fa03e400281bd030d001607c81a1008a00ac85c81e5025a00144b5818306e2033c33440f981220424807818703420ab40338107032a0dac0c680f90a1e35f4548869b0cd2051430b8baf1ff604b419282750d322a12083c091020e042207cc091021206843c28e4901f10636048810903421b1c72880f98d3209cc1b08182805f00bc084406781f20c3c0c3830b06220114017814902122e0c09b8067025903e61878187036206540c6810903420c2c022804f08ce03e20c6c30f005d05865da813682a731742f48c34829710c42ae40d583a607640ea81e118f101462a18f1e805700ac1bb8197061e3a8c1528153212e32cc06a900f029601440c681610bf6260449581b5150506363728f6482c30584442892514da24aa0b0c3031b2a05840da898114da25e2028c2a50c2e3cfc2ea818d00a20c0c6a04051910a2484028892a831b17ec0c6407985020904142402b81aa0ddc0ef830d11463dfc19482c51d3a01e43f28ef90055065e070866f1c71035618780d4831b17f452e4161808a22140da889882b713cc070414b83961854019811c81ab0354714832908f2031c1bd832705ea2ddc1af814b028a237c0cb8e4b0f1641fc0ae8a628297054c06a8e29065211e4063837b064e0bd40a28b77068a3a8c0a581e903461a8c80785fb1d161dcc3bc8e510dee065c44c8885036a0c0c6e0818d058e091c469831f04ae1b24155800c82a7)))) (q (q (q (ReplayFast.packedGroup 6 0x1f0483187af006200cc08340178176007429584ab050e00940ae817d03ae05dc18585a9002e1c2402083bf0c4a164a020c4ab02ee14443d784cd08a2074200bc4ab02ba02ec00e817d061e0334185813d05fa05dc0eb851120a6009422080411cf207f430b862521b60efc00b83ef0ce206840d24017802e0a1c05e8079008e034c03740cd817612ac288815d20f6039c02080cd1cf1041e26681d08177057408380050a2212ac1f5907b02ae1a0405d40cf819e16a2083c0a3003a05740a884390956417408380bb02fa061c0aa86250e120efa0a8c01d02ba06f421c413d85d62c9a00ec01d20da001200ec01d01c712ac00240cf8622158c0a681a70b45026e7b18174803b057400e848f01360534017409b800a05740a0401d82ba007424980438622032200ec15d1eaa010c17b830f003a19da03cc68107520634230406f82a22022021c62505c2033a012c005004a42640e0806e804b010c012867080df001425585d51dc22da2012c0430caa01bc03c8035004901e600284ab02ba3b840bb406f800a010c04d84ab0a2213cc29884350ca60574220804120c61804302862503ba41047aa806f02fa0f842da82e700f2179204dc00509561444021815d20f6026c0209063019b070431281dd20820efc08a86710036030a04dc0050956144483d8008808700141f580430616070c2ea4043808612ac7b94043895605740ab403382aa41740ae82af09561444185849309161334267815520621f0409e809b091e188c0218033011610d4066900f0ce103360d980d880670ab46fb89ab0ce20364066803281370c2c1568be70bc6038c00f8ad30b22026a0e2cc811bfe03ec70781311839070e279905c8383129c288815d061e39e48218f50837b12ac0ab41b58a0e0db472090828363045c0868c3d197234b2011cf8d0a7e044c011902e835f091406380f30b9a1ddc14841ab849a3a6a0d4c057077104de2968136834b14ac10f41a3849a25b20d0c32b035506766488e1501f6042c7108f891c09065e647810b1c05065678080fe82c7058c4a888e502422df20b1c045121a2df407781b51b32045c629409b86160ab404d80fd06620ca40e781631809064630e90671bce18f207fc19101fe043408f8c8e81ff31f407f8e028323324c70f81171c15052e1ff80810295063e08f8c40831b15041cf83e4831725540f8800c8313404c1ff811c82ab0014255815d061605540be4187897612f47958488830707fc590408d85de0232097c3ef08c102de0d782390b920d9409780b6830322ec14f888482f705ec0c08cdb0206335a0c0c0f9021a334a0bdccd919aa041466e4171942e032c45d416d853e247c065888482cf000c40d86330c6235720afc09707e20f920a6c58b1e75051e0a38c69022e37120a3c1030256319a09dc08b0b5104de0e184388253003c1d541119cbe17a408d40eb968a1e12064c30f00ef00140b3817302da01dc783811101d62cc203bc5a9019200140b3817302da0a1c0948b4119d2357409b80770242236209bc12911a611342418d68820f0f6c82e408f811e000a064c5a9006a00140b9816d027606940a581371db205cc0b381071cbe05b4002813b034a052c09b80f7013e064474682fd0192041c38740c98bca2b544cd8903137e0324164413b806a05cc3c7813b086a3b640a383f7098a053413384b51bd20724584414d906605c209dc0350b221e3c083800502e605b403f813702260ffc1d48ed504ce29ec0a2853f0ada1334221814d0276026c0f68b711dfa019c47241478f1e00d421a8ed907ee051c803815e828f05cc002843509e214cc1fb80351db21e3c1cf81471612057e1338170828f11541858de9028e05c2083c5a9000a14440b3817302da05040aa905d006a041c3c7813707ee3f1c76c805b07660eac80384450a7e05c40af867082e329ec77e88f282c33bf4470415f819a099a083c035020d056e09080c11a91055e82e8155897a0f6c82087ae82a31a8440f414b806a0e9c0a2c4ef0675050628881a5066a007209dc58901f904de002817300fe02140b3816d20f613142188f3902663ee40574133886214dc83d84c509e22a5c329846520e101de288807720c504a6077888481d705b40b98167000a0444289819d06fe03ac78341118a2606741978f07010a04440af81a5025101360268cfa8053108c014412d894600a2095c3d30051048624f8028823f0f3c0144117879a00a2086c3cb0051042e1e48028820b0f1c0144103878a00a207fc3d7005103ee1ea802881f30f4401440ef8b3e00a2016c33f00590076255801c806700cc58240e9a0260432069c1ef01a503862b18f0481b300cc63940d786b20f62064c50703cd0286276861a80ef14440208dd30b2e0efc0078076813f027c46a40959daa309c5a9860b075200d473740919e52001200dc0e1003602541b28431006a024204ac0e100360d94218855d02b60d94064866101c2006c21883310472025412d81151e0202840aa8a9c8193038400d843102b60d9406485130a4e3aec0a58239012a096c08a80a10121032606b80e1003610c40ad83650c86032206bc0e1003610c432184c5099a134422f800881ab0b4c014401b81aa006c0708365010a024206ac01b01c2055c54640c9805a157205ac3110b51028605a80a0806f00dc08e401b8036) (ReplayFast.packedGroup 6 0x46c004811d002a039c0c38013005e02441fd8093018e03cc6648f3b0b52163c0f78037044e0154035826f0066051c020800100ae04ac0818c4f00c631f202bc009028e343402c811700ae317a019c009023a0054009802f0b5207bc79d858f19920fec079819d0066372c6418e131b5a2f0c6864033801204740128015002600bc65080b907f603cc019819700e20934031800100dd0156004811d002a004c01785a903de3cec2c78cc9004a328405c80e7030e0fec07980550082067402d8033032e01bc126807198a2042c6cb406f92da1b642018daa80b700246a94041801203cc0a380411a1a016408b8c8918be2f046434059801203cc6fd8c771bfa06ac6d440418256040c0a98c7f189e2f0463e4037801200da00ac15500ca404a009c00901ce061c088400980de0054020800880232cf40868b368013016c09e800900b2038c1d283a70a86150400984490021010602d8040802b04f402d801500de04f402d8009002e0342037c13b027a3cec02d806f002b03340b08070802305840668011001e0f9400a800480e3151c29f83a50752114c008800f050e0f94167406f9e7604f429f86b7016a05fa036ca2509aa0112002c00509ae23ec083405b827a401402d80592025016e7d7854102be14fc1fd8ed520260efc0dd818701461104002832b067a09940614059827a055c0044021838204440988d5b1aa2116c08581051af2311c6b6814d00422a2c00140539dc60e941ff83a70a7e01d4017403586320322011c0350106021c044818701c6008c02983ff20e201940d98059096a061c0718023006a0224041808700a60ffc83883ab0a7e3e3403281b300b2401c0568973025a3522029c1a10146110421a83ef0391013e0fa8108806b061c0718023006a016c7e34035806a061c0718023009e032469c403581c2061c0718023009e352c31d80e1030e038c011804f006a380473586371c0d013e01a8fc8805b0d2c61640298052042200dc065030a3a52004c02b1daa00241888234801300b40cd802d0056006c0178009032a03fc0088451007600fc2b4807d022a05fc17485cf0b6602a4172828300d50026015802d003600bc2db804f00de05fc0298d3100120362029ced5002e0ba40338162809f02ec32186811dc2137401f845703a20cac05e807909ae026404b8114805b00ac76a802d02fe05f435b8ee1196a03fc02781b7011a07ca027c02b00da05f2016c02b1daa00bc02780e900a602f4016819501fe11441d1803b1f4a0ba42e58115058216cc192828301521ac2016c0e902aa2aec76a85b704ce3ebc058818d00e201bc22b8461005a0cac2ae40718b6e01b61c2826680a7013c029802b01d2070c2628155032a03fc09f803b196e071c2a640538056013c07481c3098a3b5401785b704ce043c7d7803b016215b40a2805302ca01b4175807a809f00ac76a85d101fe06dc1038017009e0c54338404f805600bc2e880ff00ce069c0c5402b809e01fc011818702a2022c0648081010a00ac1de8070805702ac027808b019200ac080807f0046061c1de808502f602042eb8095015e24341298407142d02be1248e28812b02042eb808b019200ac080809502923f2a04ac02b0046131404580c900fe0252055c08b019200ac03f8023030e13140338095812a02bc0728b64810b00ac042807f19721b3460e40818276013c03f8023030e0ef4040808b019200ac080804f0046061c04285e50fca1e0c1bd86c90df20ea2015c04f023200ac06d807f0046061c1de8151011603242f2813b010201c65dd80ab024203c47088de51b9e3804201891f03f20dcc0c88db11eee01c2078c0ef2089020604080f11c2a04346fe40f181f2041470240819c4238340818e1880a702040a2402b804601fc0a8804f023203c4015804f010a01fc029819f010204cc0d840538046131403f814a809f01fc01184c7098a022c042813d0b22044c02780fd0295013e04580c9004602f41ca813d030e05440298095009d00160d2800483a3196400241af835e00120a5c14b0009073e76f8004828b0514002414182820012099c1330009067e0cf8004839b417400241cb85a200120e4c4910009070e6588004838314bc00241bd97b200120daca9b000906ce818800483633ce400241a7854a00120d0cf3f0009061e288800482ef149400241618a4600120abc4ad00090556277800482a3144c002413d88620012098c5370009041e299800481cf14c400240d38a560012066c529000902f62938004817713cc002406589e20012011c00520f6022c06480850046019469c80bb1a750196002907b0116032405e806502261e3c65c8ed514f60ce413388f2817b0014011907b011602f408980cd1a4e1e3c65c8ed51a9602b4133821311e503360898085011603240d8810d0f1e32e476a83a91a2229ec133856d012a08143778d68817b019400240239f1e001483d8085011601fc011806585a20622011c0050b22044c7d48f551f1a0cdc032802315aa29ec1338160817704346508d3c80df05e40bb808b019101962c1801b0485017e30e81b4808f0014264834109a6133c26088fb034a14ca020c3bf00be019201ec3751c8d00ce0a38c6b0216371a018cc1d004b00d4098401d845a08cc01e90a0802f001405d8287003a00940ae8511095614ac00b80430926)) (q (ReplayFast.packedGroup 5 0x27c07b401b81c6397c015800f026e05cc0ab80e11e0a3d340128e5f01c2007407b801b00a2000a00dc4730625003e01780470056008401a803900ca00ec01f815702e6058400d8fc700ba0ccc007401b84e224142f9801a807f007401a802b01ee397c6b28d5108d633fa01dc0351cbe00740158054807300bc0158434805f04c40ab801d006a00ac07b8e5f1e0a014401d4021804200ae01c802a80430084017801d00ee16a4583402f806a055c017802102ae007403b82f71bee14fc7824021804200d60718023039a0ebc2ab4021819e008418881791dc216aa010c1cf02ae0084017c0511e09008602a801d861e0e54187801d02ae005c09b9007004200bc0b4801905163cea017c017003a055c09b8021005e06e403981bd007e3c140288034807f005c00e8157061e04dc010809b003100d601a841e807b00dc00c40358052005c02588cf00b22952017c0390039007e72f80d4803b00740158109003a00ac01a8d9d003e33cc1bb838f06522fac0178f3b1992163c84f402f8f763f1c0ef822e803f367400b801d1cbe00ac0dc80a90bca03b400f81211a92330469580c104ea06bc498401f8242357a00ec01d002e0c3c0be8395003e02f401784871f3a00f200fc30f02fe403c01f817d0246050c22b8159003e09741968001003610d40e5401d803a0c3c2ad803c803b162c00b830f04ba05fc0be835d05de3e04807801c80b7002421a405989da0d64284861d06e629b4755907f0e3e1e143c586bd0646392c06b81928083037c83f40198082006202bc0e3011d015607b803b8076000a020c055021603ec6a540199a8e063c6aa400f8032003c1d583a70a860fbc020403b8db633fa012ccf519f6041467b400587de001200ac11d00760eac2a181272026009408d828700c21e9c1f9817707f60052012c48500d214fc01240559886041461f403380ae00cc02a810b1929015e70e8dff023e322a02ac105006500960048025075500e602b800900aa16a40678563011605640a786a5023a046c01c859a80ab015c02a825d02ae038c0048189004a0eac02880dd02d2039408e405580ae055c0049007031200947358059023a046c04e80b301ca01540ba82d916c204e202cc15700120094735900701c605bc0d682dd00ce011450b80c5144a04d4060821480af0c3c0048173023a0274185805581c6019c0ab806d01890106224800480430ef401083ba806f038c0ab81b5077a008629f8128802b14fc79d80090042401c3f280090042062405c81c5002a322c08f8e1c8067383c07d8c80802b041400a8e2f1bb2068c6d04015820a100c71840138c3a3822000c02b0012) (ReplayFast.packedGroup 4 0x32c00a40098012039a007c0051ccd002e002800e80130074000800b069600240c380f702a2132408486ad00be01140ed80bf0809002e0a888bb00130004004818701ee05440278a911c961e2c00590891335002e000818702a200240278a911c961e2c5c980f6801300040848001030e03dc0a8800b00122f42005c001030e03dc005801f0082029c525400b8002061c07b837304de00140a884bb098a006c00f8a4b14aa028400586c70e0625b4567802d0a9e05b200fc001030e2b6407b401b8002061c07b8bd10092032c52a400f801e05f200cc18103b612dc202401580020422008cf611eb606a2004c01d02e10006000800582ae006c00f800500120052002c0050036007c008813700310016008801f0036001400cced10031004600e80e301ee18740a68002800b10d400280370021001601080e3003e055c79d814d0ac615242c78161019a05ac0024021806e006c0ab801d006605340188056800b009c002401f819e00dc00f81370023006c0088c46803f00f400dc169003500466b6811f1aa1003e00783af0046397a007c00f050e006c015801d003e02f40698435002e03dc012804d013e0044010804302f100960158017003a03dc00d814d013d00861f784d7025e049200fc01b028200840a6801e80430074015801b0282))) (q (q (ReplayFast.packedGroup 3 0x4dc65f4003803a002402d83f70006001a004c005001201940aa8052800f25b450b8021003e3262001c0070696000c01286bb0d7a3924381800f0066066448f400380060032007c0271365001e00e8a168007001400e80650012000c0088d5d01de285c48f834b002e00bc00389b30622003c1fc81670b5602dc79840118242005c01740038b5205347c48f3b0b1e000c090802f02ba123a001c0031a9234740f7861d0021005600c8014800300040144007800e005201acb95002900ce5d380148063101400a402f800206e2015c00101ed009e1508014804b2d7c00a402381ea0052010c0a50029007e14e80148037) (ReplayFast.packedGroup 2 0x6fc016834b004603ac018800d11be078c05b400586da2e84380400396de233a000c0010006006c286818305fa00140058017005e30e40ad4001800a00740018017005e030400081211f1205340094001800603040908017000a00042f48d488003000c00080050036337400380ef143a0c4448640079982)) (q (ReplayFast.packedGroup 1 0xaa000c001003a22ec1b68001000a175c00387011c92000a003c01d00020054016400580020014019836d006a1c1433287850d7a221444c8045062e) (ReplayFast.packedGroup 0 0x1520074000861d002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26017 : (runProg 6 (evenMask 217) (s26017,get4 s26017 0) p26017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h56 h60 h63 h64 h76 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s26017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4693 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R Z5712 u100 100),Z998,Z998⟩,⟨Z1978,Z6622,Z1978,Z1978⟩,⟨Z2978,Z7776,Z2978,Z2978⟩⟩,⟨⟨Z173,Z5201,Z173,Z173⟩,⟨(R Z1195 u88 88),(R Z5982 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2220,(R Z6855 u64 64),Z2220,Z2220⟩,Z3320⟩,⟨⟨Z365,Z5335,Z365,Z365⟩,⟨(R u60 Z1426 60),Z6154,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7323,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3614⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5504 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z6422,Z1606,Z1606⟩,⟨(R u49 Z2588 49),Z7494,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3880⟩⟩,⟨⟨⟨Z35,(R Z4789 u100 100),Z35,Z35⟩,⟨Z1024,Z5736,Z1024,Z1024⟩,⟨Z2035,Z6676,Z2035,Z2035⟩,⟨(R u63 Z3016 63),Z7819,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u14 Z255 14),Z5229,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1223 u56 56),Z6020,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u60 Z2254 60),(R Z6947 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3373⟩,⟨⟨(R u1 Z420 1),(R (R Z5399 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1477 29),Z6260,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7419 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3689⟩,⟨⟨Z776,(R Z5545 u100 100),Z776,Z776⟩,⟨(R u98 Z1756 98),(R Z6462 u88 88),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2651 u56 56),(R Z7556 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z4247⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4819,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u93 Z1083 93),Z5802,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z297 u78 78),(R Z5270 u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1322,Z6058,Z1322,Z1322⟩,⟨(R u109 Z2316 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3456⟩,⟨⟨(R u76 Z501 76),(R Z5435 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1498 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩,⟨⟨Z921,(R (R Z5577 u56 56) u120 120),Z921,Z921⟩,⟨(R (R Z1815 u97 97) u100 100),Z6504,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2768,(R Z7640 u88 88),Z2768,Z2768⟩,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4863 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,Z5855,Z1140,Z1140⟩,⟨(R u98 Z2180 98),Z6811,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3209⟩,⟨⟨Z334,Z5313,Z334,Z334⟩,⟨Z1359,Z6096,Z1359,Z1359⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7157 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3505⟩,⟨⟨(R u91 Z557 91),(R (R (R Z5469 u56 56) u100 100) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1531 93),Z6378,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3818⟩,⟨⟨Z969,(R Z5617 u103 103),Z969,Z969⟩,⟨(R u109 Z1905 109),Z6584,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7706,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R Z4567 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4768,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1002,Z5718,Z1002,Z1002⟩,⟨Z1989,Z6636,Z1989,Z1989⟩,⟨Z2991,Z7780,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z181 76),Z5208,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1199 u88 88),Z5994,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2236,Z6859,Z2236,Z2236⟩,Z3331⟩,⟨⟨(R Z377 u16 16),Z5367,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u91 Z1441 91),(R (R Z6176 u16 16) u80 80),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2395 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3619⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5514,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6432,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R Z7503 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,Z5745,Z1031,Z1031⟩,⟨Z2043,Z6696,Z2043,Z2043⟩,⟨(R u60 Z3054 60),Z7830,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z263,(R Z5237 u100 100),Z263,Z263⟩,⟨Z1254,(R Z6028 u64 64),Z1254,Z1254⟩,⟨(R u76 Z2272 76),Z6986,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3385⟩,⟨⟨Z455,Z5410,Z455,Z455⟩,⟨(R u93 Z1486 93),Z6286,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2472,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2472,Z2472⟩,Z3707⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5552,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z6470 u88 88),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z7597,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,Z4315⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4827,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1098,(R Z5817 u103 103),Z1098,Z1098⟩,⟨(R Z2133 u97 97),Z6793,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3158⟩,⟨⟨Z308,(R Z5285 u103 103),Z308,Z308⟩,⟨Z1330,Z6070,Z1330,Z1330⟩,⟨(R u109 Z2320 109),Z7091,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨(R (R Z533 u12 12) u27 27),(R (R Z5439 u56 56) u120 120),(R (R Z533 u12 12) u27 27),(R (R Z533 u12 12) u27 27)⟩,⟨(R u29 Z1502 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3761⟩,⟨⟨Z927,Z5599,Z927,Z927⟩,⟨Z1825,Z6516,Z1825,Z1825⟩,⟨Z2780,(R Z7655 u88 88),Z2780,Z2780⟩,(R Z4439 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4876 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z5956,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2197,(R Z6821 u88 88),Z2197,Z2197⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z348 u103 103),Z5318,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u91 Z1394 91),(R (R Z6110 u16 16) u80 80),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2337 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3538⟩,⟨⟨(R u76 Z600 76),(R Z5482 u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1555 29),Z6386,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z7476 u16 16) u80 80),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3854⟩,⟨⟨(R u91 Z979 91),(R Z5626 u103 103),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1940,Z6592,Z1940,Z1940⟩,⟨(R (R Z2839 u103 103) u127 127),Z7715,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4583 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4774 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R Z5725 u103 103),Z1006,Z1006⟩,⟨Z1998,Z6648,Z1998,Z1998⟩,⟨(R Z2995 u124 124),Z7797,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u1 Z207 1),(R Z5214 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1204,Z6002,Z1204,Z1204⟩,⟨Z2240,Z6865,Z2240,Z2240⟩,Z3339⟩,⟨⟨Z386,(R (R Z5374 u100 100) u103 103),Z386,Z386⟩,⟨(R u91 (R u76 Z1447 76) 91),Z6200,(R u91 (R u76 Z1447 76) 91),(R u91 (R u76 Z1447 76) 91)⟩,⟨(R u109 Z2409 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3649⟩,⟨⟨Z724,(R Z5532 u100 100),Z724,Z724⟩,⟨(R Z1655 u80 80),Z6440,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2612 113),Z7516,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4007⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4806,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),(R (R (R (R Z5764 u56 56) u100 100) u103 103) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2071,Z6728,Z2071,Z2071⟩,⟨(R u60 Z3061 60),(R Z7839 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z276,(R (R Z5243 u56 56) u120 120),Z276,Z276⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6038,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u45 Z2297 45),Z7017,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3417⟩,⟨⟨(R u14 Z476 14),(R Z5423 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1490 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2483 u80 80),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5561 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R Z6478 u88 88),Z1770,Z1770⟩,⟨(R u113 Z2708 113),Z7612,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4849 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1114,Z1114⟩,⟨Z2159,Z6799,Z2159,Z2159⟩,(R Z3183 u61 61)⟩,⟨⟨Z317,(R Z5290 u103 103),Z317,Z317⟩,⟨Z1347,Z6080,Z1347,Z1347⟩,⟨(R u109 Z2324 109),(R Z7127 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩,⟨⟨(R u76 Z542 76),Z5458,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3765⟩,⟨⟨Z933,(R (R Z5604 u56 56) u120 120),Z933,Z933⟩,⟨Z1835,Z6526,Z1835,Z1835⟩,⟨(R Z2784 u120 120),(R Z7668 u88 88),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4519⟩⟩,⟨⟨⟨Z160,(R (R Z4890 u56 56) u120 120),Z160,Z160⟩,⟨Z1154,Z5966,Z1154,Z1154⟩,⟨Z2205,(R (R Z6828 u64 64) u88 88),Z2205,Z2205⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R Z352 u103 103),Z5322,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1407 91),(R Z6122 u88 88),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2357 109),Z7262,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3547⟩,⟨⟨(R u76 Z607 76),Z5489,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6398 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3868⟩,⟨⟨Z990,(R (R Z5634 u56 56) u120 120),Z990,Z990⟩,⟨Z1954,Z6604,Z1954,Z1954⟩,⟨(R u113 Z2928 113),Z7721,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,(R Z5730 u103 103),Z1017,Z1017⟩,⟨Z2030,Z6662,Z2030,Z2030⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7804,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5218 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1212,Z6012,Z1212,Z1212⟩,⟨(R u60 Z2245 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3353⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5385,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u76 Z1456 76),Z6238,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R Z2456 u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3668⟩,⟨⟨(R Z771 u80 80),Z5537,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6450 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),Z7533,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4215 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4815,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R Z5777 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6770,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u60 Z3068 60),Z7843,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z289,Z5263,Z289,Z289⟩,⟨Z1315,Z6050,Z1315,Z1315⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7068 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3427⟩,⟨⟨(R u76 Z488 76),(R (R Z5427 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1494 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2487 u80 80),(R (R Z7435 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3735⟩,⟨⟨Z905,(R (R Z5568 u56 56) u120 120),Z905,Z905⟩,⟨Z1791,(R (R Z6492 u64 64) u88 88),Z1791,Z1791⟩,⟨Z2752,(R Z7635 u88 88),Z2752,Z2752⟩,Z4379⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4857,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1121,(R (R Z5843 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u98 Z2173 98),(R Z6806 u88 88),(R u98 Z2173 98),(R u98 Z2173 98)⟩,Z3205⟩,⟨⟨Z328,(R (R Z5299 u56 56) u120 120),Z328,Z328⟩,⟨Z1355,Z6088,Z1355,Z1355⟩,⟨Z2329,Z7145,Z2329,Z2329⟩,Z3498⟩,⟨⟨(R u91 (R u76 Z546 76) 91),(R Z5464 u100 100),(R u91 (R u76 Z546 76) 91),(R u91 (R u76 Z546 76) 91)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6358,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2526 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3799⟩,⟨⟨(R Z958 u27 27),(R Z5611 u100 100),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1843,Z6574,Z1843,Z1843⟩,⟨(R u63 Z2805 63),(R (R Z7677 u64 64) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z4545⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5194,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,Z5974,Z1167,Z1167⟩,⟨Z2214,Z6849,Z2214,Z2214⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z357,(R Z5330 u100 100),Z357,Z357⟩,⟨(R u91 Z1411 91),Z6140,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2363 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3589⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5495 u56 56) u120 120),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1582 93),Z6414,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3876⟩,⟨⟨Z994,Z5645,Z994,Z994⟩,⟨Z1966,Z6614,Z1966,Z1966⟩,⟨(R u60 Z2958 60),Z7770,(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4694 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z999,(R (R (R Z5713 u56 56) u100 100) u120 120),Z999,Z999⟩,⟨Z1983,Z6624,Z1983,Z1983⟩,⟨Z2979,Z7777,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z175 76),Z5202,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1196 u88 88),(R Z5984 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2223,Z6856,Z2223,Z2223⟩,Z3321⟩,⟨⟨Z366,(R (R Z5336 u56 56) u120 120),Z366,Z366⟩,⟨(R u60 Z1428 60),Z6156,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2386 45),(R Z7376 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5511 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1627 u16 16),Z6424,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2589 49),Z7495,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4795 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z5738,Z1025,Z1025⟩,⟨Z2037,Z6680,Z2037,Z2037⟩,⟨(R u91 Z3041 91),Z7820,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u14 Z256 14),Z5230,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1224 u56 56),Z6022,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u60 Z2256 60),Z6950,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3375⟩,⟨⟨(R u65 Z434 65),Z5401,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6262,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2466,(R (R Z7421 u16 16) u80 80),Z2466,Z2466⟩,Z3691⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5546 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1758 98),(R Z6464 u88 88),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7572 u88 88),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R (R Z4298 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,Z4820,Z88,Z88⟩,⟨Z1091,(R (R Z5803 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u109 Z2116 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5273 u56 56) u100 100) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1323,Z6060,Z1323,Z1323⟩,⟨(R u109 Z2317 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3458⟩,⟨⟨(R Z510 u78 78),Z5436,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1499 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3758⟩,⟨⟨Z922,Z5579,Z922,Z922⟩,⟨(R (R Z1817 u97 97) u103 103),Z6508,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2769,(R Z7641 u88 88),Z2769,Z2769⟩,(R (R Z4405 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4864 u56 56) u100 100) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),(R (R Z5858 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z2182 98),Z6812,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z340,Z5314,Z340,Z340⟩,⟨(R u91 Z1389 91),(R Z6098 u64 64),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2334 45),(R Z7162 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩,⟨⟨(R u76 Z593 76),(R Z5471 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),Z6380,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z7472 u16 16) u80 80),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3823⟩,⟨⟨(R u91 Z970 91),Z5618,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u109 Z1906 109),Z6586,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7710,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R (R (R Z4573 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4769,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1003,Z5719,Z1003,Z1003⟩,⟨Z1990,Z6640,Z1990,Z1990⟩,⟨Z2992,Z7782,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z184 76),Z5209,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1200,Z5996,Z1200,Z1200⟩,⟨Z2237,(R Z6862 u64 64),Z2237,Z2237⟩,Z3333⟩,⟨⟨(R Z379 u16 16),Z5368,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 (R u76 Z1442 76) 91),Z6178,(R u91 (R u76 Z1442 76) 91),(R u91 (R u76 Z1442 76) 91)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7402 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3620⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5515,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6434,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7506 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4802,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,(R (R Z5748 u56 56) u120 120),Z1035,Z1035⟩,⟨Z2045,(R Z6698 u64 64),Z2045,Z2045⟩,⟨(R u60 Z3055 60),(R Z7831 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u14 Z265 14),Z5240,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1278 u27 27),Z6030,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u76 Z2275 76),Z6987,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3393⟩,⟨⟨Z459,(R (R Z5413 u56 56) u120 120),Z459,Z459⟩,⟨(R u93 Z1487 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2475,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2475,Z2475⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5554,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z6472 u88 88),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z7598,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,Z4317⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4828 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1107,Z1107⟩,⟨Z2136,(R Z6794 u88 88),Z2136,Z2136⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z309,(R Z5286 u103 103),Z309,Z309⟩,⟨Z1333,Z6072,Z1333,Z1333⟩,⟨(R u109 Z2321 109),(R Z7106 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3465⟩,⟨⟨(R (R Z536 u12 12) u27 27),(R Z5454 u100 100),(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6342 u16 16) u80 80),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2514 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3762⟩,⟨⟨Z930,(R Z5600 u103 103),Z930,Z930⟩,⟨Z1826,Z6520,Z1826,Z1826⟩,⟨(R Z2781 u120 120),(R Z7660 u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z4447⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1146,Z5958,Z1146,Z1146⟩,⟨Z2198,(R Z6822 u88 88),Z2198,Z2198⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z349 u103 103),(R Z5319 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u91 Z1395 91),Z6114,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7200 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3540⟩,⟨⟨(R u76 Z601 76),(R Z5483 u103 103),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1556 29),Z6388,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3860⟩,⟨⟨(R u91 Z980 91),(R Z5627 u103 103),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1946 u34 34),Z6594,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2893,Z7716,Z2893,Z2893⟩,Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4777,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,(R Z5726 u103 103),Z1007,Z1007⟩,⟨Z1999,Z6656,Z1999,Z1999⟩,⟨(R Z2996 u124 124),Z7798,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z5215,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1206,Z6004,Z1206,Z1206⟩,⟨Z2241,Z6869,Z2241,Z2241⟩,Z3341⟩,⟨⟨Z392,(R Z5376 u100 100),Z392,Z392⟩,⟨Z1450,Z6202,Z1450,Z1450⟩,⟨(R u109 Z2412 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3651⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5533,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6442,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z7517,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4809 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),(R (R Z5766 u100 100) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R Z6733 u16 16) u80 80),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u60 Z3062 60),Z7840,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z277,Z5259,Z277,Z277⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z6042 u16 16) u80 80),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u45 Z2298 45),Z7019,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3422⟩,⟨⟨(R u14 Z477 14),Z5424,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1491 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z7431 u16 16) u80 80) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3719⟩,⟨⟨Z883,(R (R (R Z5562 u56 56) u103 103) u120 120),Z883,Z883⟩,⟨Z1787,(R Z6480 u88 88),Z1787,Z1787⟩,⟨(R u113 Z2714 113),Z7613,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4851 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1116,(R Z5830 u103 103),Z1116,Z1116⟩,⟨(R u98 Z2164 98),Z6800,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3195⟩,⟨⟨Z318,(R (R Z5294 u56 56) u120 120),Z318,Z318⟩,⟨Z1348,Z6082,Z1348,Z1348⟩,⟨(R u109 Z2325 109),Z7137,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3491⟩,⟨⟨(R u76 Z543 76),Z5459,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1507 29),Z6350,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,(R (R Z7461 u16 16) u80 80),Z2522,Z2522⟩,Z3769⟩,⟨⟨Z934,(R Z5608 u100 100),Z934,Z934⟩,⟨Z1836,Z6528,Z1836,Z1836⟩,⟨Z2785,(R Z7671 u88 88),Z2785,Z2785⟩,(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4894 u56 56) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1155,Z5968,Z1155,Z1155⟩,⟨Z2209,Z6833,Z2209,Z2209⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z353,(R (R Z5323 u56 56) u120 120),Z353,Z353⟩,⟨(R u91 Z1408 91),Z6134,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2358 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3550⟩,⟨⟨(R u76 Z611 76),(R (R Z5490 u56 56) u120 120),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6402 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2575,(R (R Z7484 u16 16) u80 80),Z2575,Z2575⟩,Z3873⟩,⟨⟨Z991,Z5638,Z991,Z991⟩,⟨(R u98 Z1957 98),Z6606,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2933 113),Z7730,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4623 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4785,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,Z5732,Z1018,Z1018⟩,⟨Z2031,Z6664,Z2031,Z2031⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7806,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z244,Z5220,Z244,Z244⟩,⟨Z1213,Z6014,Z1213,Z1213⟩,⟨Z2247,(R (R Z6941 u16 16) u80 80),Z2247,Z2247⟩,Z3357⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5386 u56 56) u120 120),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1468 29),Z6242,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3675⟩,⟨⟨(R Z772 u80 80),(R (R Z5538 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6452 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),Z7534,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4227⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4816 u100 100),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1076 93),(R Z5781 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2083,(R (R Z6780 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u60 Z3072 60),(R Z7852 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z292,(R (R Z5264 u56 56) u120 120),Z292,Z292⟩,⟨Z1316,Z6052,Z1316,Z1316⟩,⟨(R u109 Z2313 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3451⟩,⟨⟨(R u76 Z489 76),Z5432,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1495 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3737⟩,⟨⟨Z906,Z5570,Z906,Z906⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6498,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2754,(R Z7636 u88 88),Z2754,Z2754⟩,(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4860 u100 100) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,Z5845,Z1128,Z1128⟩,⟨(R u98 Z2176 98),Z6807,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3206⟩,⟨⟨Z329,(R (R Z5303 u56 56) u120 120),Z329,Z329⟩,⟨Z1356,Z6090,Z1356,Z1356⟩,⟨(R u45 Z2330 45),Z7146,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩,⟨⟨(R u76 Z547 76),(R Z5466 u100 100),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1527 93),Z6366,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3800⟩,⟨⟨Z959,(R Z5612 u100 100),Z959,Z959⟩,⟨Z1871,Z6576,Z1871,Z1871⟩,⟨(R u63 Z2807 63),(R (R Z7684 u64 64) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R Z4555 u100 100)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5195,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1172,Z5976,Z1172,Z1172⟩,⟨Z2215,Z6850,Z2215,Z2215⟩,Z3317⟩,⟨⟨Z359,(R Z5332 u103 103),Z359,Z359⟩,⟨(R u91 Z1412 91),Z6142,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2382,(R (R Z7301 u16 16) u80 80),Z2382,Z2382⟩,Z3591⟩,⟨⟨(R u76 Z615 76),Z5497,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6416,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2579 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3877⟩,⟨⟨Z995,(R (R Z5648 u56 56) u120 120),Z995,Z995⟩,⟨(R u98 Z1968 98),Z6616,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u60 Z2959 60),Z7771,(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R (R Z4659 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4695 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1000,(R Z5715 u100 100),Z1000,Z1000⟩,⟨Z1984,Z6630,Z1984,Z1984⟩,⟨Z2989,Z7778,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z5204 u56 56) u120 120),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1197 u88 88),Z5986,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2224,Z6857,Z2224,Z2224⟩,Z3323⟩,⟨⟨Z369,Z5347,Z369,Z369⟩,⟨(R u60 Z1431 60),Z6158,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2393 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3617⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5512,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u64 64),Z6426,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2590 49),(R Z7500 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4797,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,(R (R Z5739 u56 56) u120 120),Z1029,Z1029⟩,⟨Z2039,Z6692,Z2039,Z2039⟩,⟨(R u91 Z3045 91),Z7821,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z5231 u56 56) u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1226 u56 56),Z6024,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u60 Z2259 60),Z6951,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3378⟩,⟨⟨(R u65 Z441 65),(R (R Z5404 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),Z6270,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2467,Z2467⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5547 u56 56) u100 100) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),(R Z6466 u88 88),(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7577 u64 64) u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z4313⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4822 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z5807 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u109 Z2121 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z299 u78 78),(R Z5275 u100 100),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1327,Z6066,Z1327,Z1327⟩,⟨(R u109 Z2318 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3460⟩,⟨⟨Z512,Z5437,Z512,Z512⟩,⟨Z1500,(R (R Z6330 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u113 Z2510 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3759⟩,⟨⟨Z923,(R (R Z5582 u56 56) u120 120),Z923,Z923⟩,⟨Z1823,Z6510,Z1823,Z1823⟩,⟨Z2777,(R Z7652 u88 88),Z2777,Z2777⟩,(R (R Z4407 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4866 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),(R (R Z5864 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2185,(R Z6817 u64 64),Z2185,Z2185⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z343,Z5316,Z343,Z343⟩,⟨(R u91 Z1392 91),Z6102,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u45 Z2335 45),(R Z7169 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3528⟩,⟨⟨(R u76 Z594 76),(R (R Z5477 u56 56) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1535 93),Z6382,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3824⟩,⟨⟨(R u91 Z971 91),Z5620,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6588,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7712,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,(R (R (R Z4574 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4771,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,Z5720,Z1004,Z1004⟩,⟨Z1993,Z6644,Z1993,Z1993⟩,⟨(R Z2993 u124 124),Z7783,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z190 u100 100),Z5211,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1202,Z5998,Z1202,Z1202⟩,⟨Z2238,Z6863,Z2238,Z2238⟩,Z3335⟩,⟨⟨Z380,(R (R Z5369 u56 56) u120 120),Z380,Z380⟩,⟨(R u91 Z1444 91),Z6182,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2397 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3642⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5516,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6436,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7507 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4803 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),(R (R (R Z5757 u56 56) u100 100) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2048,Z6702,Z2048,Z2048⟩,⟨(R u60 Z3056 60),(R Z7832 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u14 Z267 14),Z5241,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z6034,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u76 Z2281 76),Z7004,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3395⟩,⟨⟨(R u14 Z465 14),Z5418,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1488 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2478,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2478,Z2478⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5555 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z6474 u88 88),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2682 49),Z7605,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4830 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,(R Z5823 u103 103),Z1108,Z1108⟩,⟨Z2152,Z6795,Z2152,Z2152⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z310,(R Z5287 u103 103),Z310,Z310⟩,⟨Z1335,Z6074,Z1335,Z1335⟩,⟨(R u109 Z2322 109),(R Z7114 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨(R u76 Z539 76),(R Z5456 u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1504 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩,⟨⟨Z931,Z5602,Z931,Z931⟩,⟨Z1827,Z6522,Z1827,Z1827⟩,⟨(R Z2782 u120 120),(R Z7661 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R Z4453 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z4881 u103 103),Z139,Z139⟩,⟨(R Z1147 u88 88),Z5960,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2199,(R Z6823 u88 88),Z2199,Z2199⟩,Z3306⟩,⟨⟨(R Z350 u103 103),Z5320,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u91 Z1396 91),Z6116,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7239,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3545⟩,⟨⟨(R u76 Z605 76),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6390,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3861⟩,⟨⟨Z985,(R (R (R Z5628 u56 56) u103 103) u120 120),Z985,Z985⟩,⟨Z1948,Z6596,Z1948,Z1948⟩,⟨(R u49 Z2907 49),Z7718,(R u49 Z2907 49),(R u49 Z2907 49)⟩,(R (R Z4605 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4780 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,(R Z5727 u103 103),Z1008,Z1008⟩,⟨Z2001,Z6658,Z2001,Z2001⟩,⟨(R Z2998 u124 124),Z7799,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z5216,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1207,Z6006,Z1207,Z1207⟩,⟨Z2242,(R Z6873 u64 64),Z2242,Z2242⟩,Z3351⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5377 u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u76 Z1451 76),Z6210,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2421 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3656⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5534 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6444,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z7519,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4811,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1041 u88 88),(R (R (R Z5770 u56 56) u100 100) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6735,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u60 Z3066 60),(R Z7841 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z285,Z5261,Z285,Z285⟩,⟨Z1307,Z6046,Z1307,Z1307⟩,⟨(R u45 Z2299 45),Z7022,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3424⟩,⟨⟨(R u14 Z478 14),Z5425,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1492 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2485 u80 80),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3722⟩,⟨⟨Z894,Z5566,Z894,Z894⟩,⟨Z1788,(R Z6484 u88 88),Z1788,Z1788⟩,⟨Z2731,(R Z7622 u64 64),Z2731,Z2731⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4852,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1118,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1118,Z1118⟩,⟨(R u98 Z2170 98),Z6801,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3197⟩,⟨⟨Z320,Z5296,Z320,Z320⟩,⟨Z1353,Z6084,Z1353,Z1353⟩,⟨(R u109 Z2326 109),Z7138,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3493⟩,⟨⟨(R u91 (R u76 Z544 76) 91),(R (R Z5460 u56 56) u120 120),(R u91 (R u76 Z544 76) 91),(R u91 (R u76 Z544 76) 91)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6352,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2523 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3793⟩,⟨⟨Z936,(R (R Z5609 u100 100) u103 103),Z936,Z936⟩,⟨Z1837,Z6570,Z1837,Z1837⟩,⟨(R Z2786 u120 120),(R Z7673 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R (R Z4537 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4899 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1158,(R (R Z5970 u16 16) u80 80),Z1158,Z1158⟩,⟨Z2210,Z6834,Z2210,Z2210⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z354,Z5325,Z354,Z354⟩,⟨(R u91 Z1409 91),Z6136,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2360 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3555⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5492,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z6404 u88 88),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3874⟩,⟨⟨Z992,(R (R Z5639 u56 56) u120 120),Z992,Z992⟩,⟨(R u98 Z1962 98),Z6608,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2942,(R Z7731 u64 64),Z2942,Z2942⟩,(R (R (R Z4635 u56 56) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4786,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,Z5733,Z1019,Z1019⟩,⟨Z2032,Z6666,Z2032,Z2032⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7807 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z247,Z5224,Z247,Z247⟩,⟨Z1215,Z6016,Z1215,Z1215⟩,⟨(R u60 Z2248 60),(R (R Z6944 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3359⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5392 u103 103),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1470 29),(R Z6246 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7416 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3680⟩,⟨⟨(R Z773 u80 80),Z5540,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6458 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,Z7546,Z2628,Z2628⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5784 u56 56) u100 100) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z295 u78 78),Z5266,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1317,(R Z6054 u88 88),Z1317,Z1317⟩,⟨(R u109 Z2314 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3452⟩,⟨⟨(R u76 Z499 76),(R Z5433 u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1496 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3739⟩,⟨⟨Z907,Z5572,Z907,Z907⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6500,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R Z2756 u56 56),(R Z7637 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z4385⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4861 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R (R Z5848 u56 56) u120 120),Z1131,Z1131⟩,⟨(R u98 Z2177 98),Z6809,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3207⟩,⟨⟨Z331,Z5305,Z331,Z331⟩,⟨Z1357,Z6092,Z1357,Z1357⟩,⟨(R u45 Z2331 45),Z7152,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3501⟩,⟨⟨(R u91 (R u76 Z548 76) 91),(R Z5467 u100 100),(R u91 (R u76 Z548 76) 91),(R u91 (R u76 Z548 76) 91)⟩,⟨(R u93 Z1528 93),Z6368,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3811⟩,⟨⟨(R Z960 u27 27),(R (R (R Z5613 u56 56) u100 100) u120 120),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u45 Z1873 45),Z6578,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2810 u56 56),(R (R Z7686 u64 64) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R (R Z4559 u100 100) u103 103)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z5197,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1174,Z5978,Z1174,Z1174⟩,⟨Z2217,Z6851,Z2217,Z2217⟩,Z3318⟩,⟨⟨Z360,Z5333,Z360,Z360⟩,⟨Z1413,Z6146,Z1413,Z1413⟩,⟨(R u45 Z2383 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3596⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z5499 u56 56) u120 120),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6418,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2586 49),(R Z7489 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3878⟩,⟨⟨Z996,(R (R Z5709 u100 100) u103 103),Z996,Z996⟩,⟨(R u98 Z1969 98),Z6618,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u60 Z2962 60),Z7772,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4679 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4715 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1001,(R Z5717 u103 103),Z1001,Z1001⟩,⟨Z1987,Z6632,Z1987,Z1987⟩,⟨Z2990,Z7779,Z2990,Z2990⟩⟩,⟨⟨Z179,Z5206,Z179,Z179⟩,⟨(R Z1198 u88 88),Z5988,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2235,Z6858,Z2235,Z2235⟩,Z3327⟩,⟨⟨Z372,(R (R Z5348 u56 56) u120 120),Z372,Z372⟩,⟨(R u91 Z1440 91),Z6162,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3618⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5513 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6428,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),(R Z7501 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R (R Z5743 u56 56) u120 120),Z1030,Z1030⟩,⟨Z2041,Z6694,Z2041,Z2041⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7822 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z262 14),Z5236,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1227 u56 56),(R Z6026 u64 64),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2269,(R Z6973 u88 88),Z2269,Z2269⟩,Z3382⟩,⟨⟨(R u65 Z447 65),(R (R Z5408 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),Z6278,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2469,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2469,Z2469⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5549 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),(R Z6468 u88 88),(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,⟨(R (R Z2678 u100 100) u124 124),Z7582,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z4314⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4824,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1096,(R (R Z5812 u56 56) u120 120),Z1096,Z1096⟩,⟨(R u109 Z2122 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z300,(R (R Z5281 u56 56) u120 120),Z300,Z300⟩,⟨Z1329,Z6068,Z1329,Z1329⟩,⟨(R u109 Z2319 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3462⟩,⟨⟨Z525,Z5438,Z525,Z525⟩,⟨(R u29 Z1501 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3760⟩,⟨⟨Z926,(R Z5598 u100 100),Z926,Z926⟩,⟨Z1824,Z6512,Z1824,Z1824⟩,⟨Z2778,(R Z7653 u88 88),Z2778,Z2778⟩,(R Z4431 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4872 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z5954,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2189,(R Z6820 u88 88),Z2189,Z2189⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z347,(R Z5317 u100 100),Z347,Z347⟩,⟨(R u91 Z1393 91),Z6106,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7188 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3531⟩,⟨⟨(R u76 Z599 76),(R Z5481 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1553,Z6384,Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3830⟩,⟨⟨Z972,(R (R Z5621 u56 56) u120 120),Z972,Z972⟩,⟨Z1924,Z6590,Z1924,Z1924⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7713,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R (R (R Z4575 u56 56) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z5721 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1996,Z6646,Z1996,Z1996⟩,⟨(R Z2994 u124 124),(R Z7786 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),(R Z5212 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,Z6000,Z1203,Z1203⟩,⟨Z2239,Z6864,Z2239,Z2239⟩,Z3337⟩,⟨⟨Z383,Z5371,Z383,Z383⟩,⟨(R u91 (R u76 Z1445 76) 91),Z6198,(R u91 (R u76 Z1445 76) 91),(R u91 (R u76 Z1445 76) 91)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7404 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3645⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5517 u56 56) u120 120),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6438,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4805 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),(R (R Z5762 u100 100) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2053 u56 56),Z6704,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u60 Z3060 60),(R Z7836 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z270,Z5242,Z270,Z270⟩,⟨(R u93 Z1286 93),Z6036,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7006,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3413⟩,⟨⟨(R u14 Z466 14),Z5420,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1489 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2482,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2482,Z2482⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z6476 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2693 49),(R Z7611 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4834 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1111,Z1111⟩,⟨(R Z2157 u34 34),Z6797,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z315,(R (R (R Z5288 u56 56) u103 103) u120 120),Z315,Z315⟩,⟨Z1344,Z6078,Z1344,Z1344⟩,⟨(R u109 Z2323 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨(R u91 (R u76 Z541 76) 91),Z5457,(R u91 (R u76 Z541 76) 91),(R u91 (R u76 Z541 76) 91)⟩,⟨(R u29 Z1505 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3764⟩,⟨⟨Z932,Z5603,Z932,Z932⟩,⟨Z1828,Z6524,Z1828,Z1828⟩,⟨(R Z2783 u120 120),(R Z7667 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4455 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4885 u56 56) u120 120),Z141,Z141⟩,⟨Z1148,Z5962,Z1148,Z1148⟩,⟨Z2204,(R Z6824 u88 88),Z2204,Z2204⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R Z351 u103 103),Z5321,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u91 Z1406 91),Z6118,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2356 109),Z7259,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3546⟩,⟨⟨(R u76 Z606 76),Z5488,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1567 29),Z6394,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3866⟩,⟨⟨Z989,Z5633,Z989,Z989⟩,⟨(R u98 Z1951 98),Z6602,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2921 113),Z7720,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4607 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4782,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1009,Z1009⟩,⟨Z2003,Z6660,Z2003,Z2003⟩,⟨Z2999,Z7801,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z227 65),Z5217,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1209,Z6008,Z1209,Z1209⟩,⟨Z2243,(R (R Z6932 u16 16) u80 80),Z2243,Z2243⟩,Z3352⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5378 u56 56) u100 100) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u76 Z1453 76),Z6216,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2435,(R (R Z7409 u16 16) u80 80),Z2435,Z2435⟩,Z3665⟩,⟨⟨(R Z750 u13 13),Z5536,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6446 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),Z7532,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5775 u56 56) u100 100) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6766,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u60 Z3067 60),(R Z7842 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z286,Z5262,Z286,Z286⟩,⟨Z1310,Z6048,Z1310,Z1310⟩,⟨(R u45 Z2306 45),Z7028,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3425⟩,⟨⟨(R Z483 u12 12),Z5426,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2486 u80 80),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3733⟩,⟨⟨Z904,Z5567,Z904,Z904⟩,⟨Z1789,(R Z6488 u88 88),Z1789,Z1789⟩,⟨Z2734,(R Z7629 u64 64),Z2734,Z2734⟩,(R (R Z4355 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4855 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1120,(R (R Z5839 u56 56) u120 120),Z1120,Z1120⟩,⟨(R u98 Z2171 98),(R Z6805 u64 64),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3198⟩,⟨⟨Z323,Z5298,Z323,Z323⟩,⟨Z1354,Z6086,Z1354,Z1354⟩,⟨(R u109 Z2328 109),Z7139,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3495⟩,⟨⟨(R u76 Z545 76),Z5462,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1509 29),(R Z6354 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3794⟩,⟨⟨(R Z957 u27 27),(R Z5610 u100 100),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1838,Z6572,Z1838,Z1838⟩,⟨Z2787,(R Z7676 u88 88),Z2787,Z2787⟩,(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨Z164,Z5193,Z164,Z164⟩,⟨Z1164,(R (R Z5972 u16 16) u80 80),Z1164,Z1164⟩,⟨Z2212,Z6848,Z2212,Z2212⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z356,Z5329,Z356,Z356⟩,⟨(R u91 Z1410 91),Z6138,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2361 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3566⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5494,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1581 93),Z6408,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3875⟩,⟨⟨Z993,(R (R Z5643 u56 56) u120 120),Z993,Z993⟩,⟨(R u98 Z1963 98),Z6612,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2946,Z7769,Z2946,Z2946⟩,(R Z4643 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4788,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1023,(R (R Z5734 u56 56) u120 120),Z1023,Z1023⟩,⟨Z2034,Z6668,Z2034,Z2034⟩,⟨(R u63 Z3011 63),Z7818,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u14 Z249 14),(R Z5225 u100 100),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1218,Z6018,Z1218,Z1218⟩,⟨(R u60 Z2250 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3372⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),Z6258,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7417 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3684⟩,⟨⟨(R Z774 u80 80),(R (R Z5543 u100 100) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u98 Z1755 98),(R Z6460 u88 88),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u60 Z2648 60),Z7552,(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4818 u103 103),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u93 Z1082 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2107,(R (R Z6784 u16 16) u80 80),Z2107,Z2107⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z296,(R (R Z5269 u100 100) u103 103),Z296,Z296⟩,⟨Z1321,(R Z6056 u88 88),Z1321,Z1321⟩,⟨(R u109 Z2315 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3455⟩,⟨⟨(R u76 Z500 76),Z5434,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1497 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3741⟩,⟨⟨Z920,(R (R Z5573 u56 56) u120 120),Z920,Z920⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6502,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R Z2757 u56 56),(R Z7638 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4387⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4862 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,(R (R Z5853 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u98 Z2179 98),Z6810,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3208⟩,⟨⟨Z332,(R (R Z5308 u56 56) u120 120),Z332,Z332⟩,⟨Z1358,Z6094,Z1358,Z1358⟩,⟨(R u45 Z2332 45),Z7153,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3503⟩,⟨⟨(R u91 Z555 91),(R Z5468 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1530 93),Z6374,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3813⟩,⟨⟨(R u91 Z967 91),(R Z5615 u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1894,Z6580,Z1894,Z1894⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7705,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,(R Z4563 u100 100)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5198 u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1193,Z5980,Z1193,Z1193⟩,⟨Z2219,Z6852,Z2219,Z2219⟩,Z3319⟩,⟨⟨Z363,Z5334,Z363,Z363⟩,⟨Z1424,Z6148,Z1424,Z1424⟩,⟨(R u45 Z2384 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3613⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5501,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1593 93),Z6420,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z7490,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3879⟩,⟨⟨Z997,(R Z5711 u100 100),Z997,Z997⟩,⟨Z1974,Z6620,Z1974,Z1974⟩,⟨Z2965,(R Z7775 u64 64),Z2965,Z2965⟩,Z4687⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26017 ok26017)
