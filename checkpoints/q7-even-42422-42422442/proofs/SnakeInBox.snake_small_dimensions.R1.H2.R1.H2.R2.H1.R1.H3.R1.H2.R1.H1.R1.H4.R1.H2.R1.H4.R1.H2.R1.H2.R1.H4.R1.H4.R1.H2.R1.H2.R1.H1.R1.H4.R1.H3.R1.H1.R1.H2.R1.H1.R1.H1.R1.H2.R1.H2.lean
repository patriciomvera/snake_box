import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29055 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 783715955829489692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832167) (lf 9371900847131911159852) (lf 7046832167) (lf 7046832167)) (node (lf 128106595131529) (lf 1130537658029604902) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 130855172161606) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624270987) (lf 1144021520621748288) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 7718215763) (lf 1130538759688732742) (lf 7718215763) (lf 7718215763)) (node (lf 16577798361) (lf 936849882931986480) (lf 16577798361) (lf 16577798361))) (node (node (lf 99516071190675) (lf 7822284261949826400280) (lf 99516071190675) (lf 99516071190675)) (node (lf 1007679) (lf 1130512367516958732) (lf 1007679) (lf 1007679)) (node (lf 8265118743802991411352) (lf 9002947931467330224136) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3473695)) (node (node (lf 237595) (lf 123155772080156) (lf 237595) (lf 237595)) (node (lf 12953551032) (lf 16845684774) (lf 12953551032) (lf 12953551032)) (node (lf 1925283) (lf 6125057705276382412822) (lf 1925283) (lf 1925283)) (lf 3473751))) (node (node (node (lf 1089541) (lf 864780749256523806) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 7822320302841473335342) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 127553751547952) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960209) (lf 15972958318) (lf 16040960209) (lf 16040960209))) (node (node (lf 13758603405) (lf 14362001475) (lf 13758603405) (lf 13758603405)) (node (lf 101716973740181) (lf 123159530176596) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531287650685304852) (lf 1130533264412213352) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2056435) (lf 134154915053616) (lf 2056435) (lf 2056435))) (node (node (lf 7822122132367603810436) (lf 6346391615862070296604) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056371) (lf 137998239137806) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 828739305840508940) (lf 2056395) (lf 2056395)) (lf 3473717)) (node (node (lf 990895282651873420) (lf 7822230222052832739358) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 1769627) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 972886381230080022) (lf 16443613413) (lf 16443613413)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 918841537910636588) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 7822284277342989189172) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 1130517868027969592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224480056519836713138) (lf 1107975676205858852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745353871) (lf 7526974227183351070744) (lf 11745353871) (lf 11745353871)) (node (lf 7986421783) (lf 85221278351368) (lf 7986421783) (lf 7986421783)) (node (lf 65426781003799) (lf 127552476479496) (lf 65426781003799) (lf 65426781003799)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075))) (node (node (lf 118208171532435) (lf 7084333436405832597532) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 738675560972320788) (lf 12685058205) (lf 12685058205)) (node (lf 1144037465621446814) (lf 82473304375316) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3408193)) (node (node (lf 1351843) (lf 117658348077086) (lf 1351843) (lf 1351843)) (node (lf 963880284776317062) (lf 747687706351681572) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 114360350015526) (lf 16577847527) (lf 16577847527)) (lf 3309941))) (node (node (node (lf 13356032135) (lf 900827139937992756) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169894) (lf 117659824472116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1504262753647902734) (lf 1130533261996294212) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 8523800691) (lf 118758396264486) (lf 8523800691) (lf 8523800691))) (node (node (lf 14161191059) (lf 94568200896536) (lf 14161191059) (lf 14161191059)) (node (lf 466969) (lf 1130534357481406472) (lf 466969) (lf 466969)) (node (lf 119311441764553) (lf 118756382998536) (lf 119311441764553) (lf 119311441764553)) (lf 3244301)) (node (node (lf 84122774184073) (lf 7822284264148849655836) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114341567) (lf 747682760361295894) (lf 17114341567) (lf 17114341567)) (node (lf 942183) (lf 7231952420594004721684) (lf 942183) (lf 942183)) (lf 3391821)) (node (node (lf 8412526040113556504708) (lf 9371756731943835041836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101424440460528091144) (lf 882796796832153638) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315742763) (lf 108863999754296) (lf 7315742763) (lf 7315742763)) (lf 878288798956634136)))) (node (node (node (node (lf 1335429) (lf 918841536836894748) (lf 1335429) (lf 1335429)) (node (lf 3825606693) (lf 139649520484396) (lf 3825606693) (lf 3825606693)) (node (lf 7969930299079227113608) (lf 101165472088112) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8523735143) (lf 127557308317776) (lf 8523735143) (lf 8523735143))) (node (node (lf 42334217805837) (lf 13423108168) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 9371864833728054919240) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 1130531063778312272) (lf 16309199059) (lf 16309199059)) (node (lf 16443580601) (lf 1107986671322202160) (lf 16443580601) (lf 16443580601))) (node (node (lf 117110136283283) (lf 7527172385566955733016) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558540946620442) (lf 1130531059214909452) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 1071975467697684488) (lf 1827037) (lf 1827037)) (lf 3244331)) (node (node (lf 1286299) (lf 7084324430306089467934) (lf 1286299) (lf 1286299)) (node (lf 680003) (lf 16845832248) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 8560027923010472411158) (lf 7315726437) (lf 7315726437)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 954849988058832926) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 7896125293534955274286) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 130849266073627) (lf 59928820162573) (lf 59928820162573)) (node (lf 15973843176) (lf 747687701318516772) (lf 15973843176) (lf 15973843176))) (node (node (lf 112711552835717) (lf 15033720928) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 139653010145376) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 1071986464089030764) (lf 134704738771141) (lf 134704738771141)) (node (lf 14093889002893577470062) (lf 7305793459875714990136) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 7822230220957885309060) (lf 7379409283991684235292) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150015983770) (lf 1130511268139532302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 108861181181966) (lf 15101305037) (lf 15101305037)) (lf 3424567)) (node (node (lf 1288063580369010710) (lf 7379562407478526738462) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 117111747289221) (lf 16846225512) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 11006246948) (lf 16443547813) (lf 16443547813)) (lf 3211625))) (node (node (node (lf 1543626759) (lf 11543273516) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674276) (lf 7527172400960118521908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 1130534360702631992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1675403390463279188) (lf 7305793448880598712356) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 9597722761) (lf 6420178589958019465240) (lf 9597722761) (lf 9597722761)) (node (lf 11437260579666500304918) (lf 882790748243132424) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1540295949585891350) (lf 738665108900970504) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3293443) (lf 1044953873959944260) (lf 3293443) (lf 3293443))) (node (node (lf 963857191877664914) (lf 7895990175650529263644) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 532543) (lf 891797948303196180) (lf 532543) (lf 532543)) (node (lf 23623368801) (lf 108861583835156) (lf 23623368801) (lf 23623368801)) (lf 3547567)) (node (node (lf 1351717) (lf 7084333445201925619756) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 891802896575283236) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 135251071254566) (lf 16577781927) (lf 16577781927)) (lf 3219847))) (node (node (node (lf 10268778631) (lf 12080144436) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971407) (lf 7527172407557188288576) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223433) (lf 936857582399258694) (lf 6510223433) (lf 6510223433)) (node (lf 8523800663) (lf 1107976775717486630) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 7527055291976643887128) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 1130481581190922252) (lf 4362543129) (lf 4362543129)) (node (lf 14564384969) (lf 7305739390291907379208) (lf 14564384969) (lf 14564384969)) (lf 3408153)) (node (node (lf 119307280507017) (lf 7527172387765978988572) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 936833944711200790) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 8560117993903508357140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055)) (node (node (lf 3154436103) (lf 7896071249239915102252) (lf 3154436103) (lf 3154436103)) (node (lf 128106595147973) (lf 1130512369261789222) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 135252279214136) (lf 16040943819) (lf 16040943819)) (lf 878307490654584856)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (node (lf 7046897701) (lf 98967723868206) (lf 7046897701) (lf 7046897701)) (node (lf 8560262142083443753096) (lf 107760394469424) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943791) (lf 15571026024) (lf 16040943791) (lf 16040943791))) (node (node (lf 11610988683) (lf 13690830915) (lf 11610988683) (lf 11610988683)) (node (lf 31339638579221) (lf 123158724870216) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 1130537660848177232) (lf 16309182611) (lf 16309182611)) (node (lf 135256306679992) (lf 118760409694256) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 99516071190661) (lf 7896125281440327368728) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548443) (lf 1130534357749841932) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 9395634188) (lf 1810587) (lf 1810587)) (lf 3440943)) (node (node (lf 1286173) (lf 94568603549726) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 16845930564) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 828744798566744086) (lf 7315693605) (lf 7315693605)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 10603749406) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 116559910174766) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386380) (lf 135247849455643) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15839592656) (lf 8560036937906308562980) (lf 15839592656) (lf 15839592656))) (node (node (lf 2080497675) (lf 17046683715) (lf 2080497675) (lf 2080497675)) (node (lf 9002857885867424759972) (lf 1130481580922486792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 90169080578056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148555360443678942) (lf 882806690624864312) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5838675991) (lf 9371657643955939688476) (lf 5838675991) (lf 5838675991)) (node (lf 4362575901) (lf 1044920335231418382) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 135249460641806) (lf 14832738461) (lf 14832738461)) (lf 3359035)) (node (node (lf 999886538786652302) (lf 7527172388865490616350) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 15973179502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 14496858148) (lf 7449944167) (lf 7449944167)) (lf 3244397))) (node (node (node (lf 10134560903) (lf 918829992434565166) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 9371846808334429126708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449747471) (lf 1130512371275055172) (lf 7449747471) (lf 7449747471)) (node (lf 16443662517) (lf 8560181053094384680996) (lf 16443662517) (lf 16443662517))) (node (node (lf 9530605704) (lf 86871619387416) (lf 9530605704) (lf 9530605704)) (node (lf 11437512784544570589206) (lf 936833943771676680) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 135804116066455) (lf 747672308155727880) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 7379508363183486566428) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 138003206012948) (lf 516143) (lf 516143)) (node (lf 123709890961617) (lf 9933160468) (lf 123709890961617) (lf 123709890961617)) (lf 3260741)) (node (node (lf 99517413499013) (lf 95669054717996) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 1044925283906158628) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059760200) (lf 13959299120) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408255))) (node (node (node (lf 13490135177) (lf 918839888039215168) (lf 13490135177) (lf 13490135177)) (node (lf 1071952929991475342) (lf 7896125303430559924288) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206733) (lf 138003206422598) (lf 15101206733) (lf 15101206733)) (node (lf 17114783959) (lf 8560118003799113007142) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944596496389) (lf 7084360455804573614104) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953526425) (lf 738675560435449868) (lf 12953526425) (lf 12953526425)) (node (lf 123709622493337) (lf 972885280778911752) (lf 123709622493337) (lf 123709622493337)) (lf 3391773)) (node (node (lf 119309428007061) (lf 7822338307344378200092) (lf 119309428007061) (lf 119309428007061)) (node (lf 11806492703664705601592) (lf 1130531059885998102) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876163) (lf 107762206408726) (lf 1876163) (lf 1876163)) (lf 3539279)) (node (node (lf 126455045701766) (lf 109962706092076) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668906183) (lf 138003206160422) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639370194860933196) (lf 14497120324) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 954870333587488792)))) (node (node (node (node (lf 1597579) (lf 878296495940796446) (lf 1597579) (lf 1597579)) (node (lf 7046832137) (lf 7896071250339426730030) (lf 7046832137) (lf 7046832137)) (node (lf 13758980235) (lf 114359611818032) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 130857453863016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10537246853) (lf 14228414548) (lf 10537246853) (lf 10537246853)) (node (lf 93089501971846011145191444) (lf 123158993305676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158293) (lf 138004280311912) (lf 64327135158293) (lf 64327135158293)) (node (lf 134155989614776) (lf 1044949469739221040) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 117108525670533) (lf 117657945423896) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564827) (lf 10403037198) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 972867688861040652) (lf 1826971) (lf 1826971)) (lf 3326257)) (node (node (lf 1279055281468424204) (lf 9371729702649489375262) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 55531042086981) (lf 16845946950) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 1107967979624464406) (lf 15906709733) (lf 15906709733)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 878297596391964716) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 123156980039726) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 1130511270958104632) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986896979) (lf 891802890870849572) (lf 7986896979) (lf 7986896979))) (node (node (lf 10671480971) (lf 6420169582758764707864) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424645268) (lf 16845438984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 107761266884616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9408965512754617893054) (lf 8560226100085774745656) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118207768879251) (lf 7822194192156302082076) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559221) (lf 1130534357884059662) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 972868788506902542) (lf 15101321375) (lf 15101321375)) (lf 3506491)) (node (node (lf 303139) (lf 7896125284738862252062) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 1269888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 135250937036836) (lf 16040927463) (lf 16040927463)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 11678277678) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 9371864822732938641460) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449665551) (lf 138003206406212) (lf 7449665551) (lf 7449665551)) (node (lf 16443416757) (lf 118758262702116) (lf 16443416757) (lf 16443416757))) (node (node (lf 13959807112) (lf 7084324427007554584600) (lf 13959807112) (lf 13959807112)) (node (lf 466997) (lf 1044920334828765192) (lf 466997) (lf 466997)) (node (lf 9076770979996205891734) (lf 828737101985349640) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 118760544403526) (lf 3178761) (lf 3178761))) (node (node (lf 1261021641035644936) (lf 98966515908636) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8523341871) (lf 10403102742) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 6789149498030877360148) (lf 123709958095056) (lf 123709958095056)) (lf 3211591)) (node (node (lf 810742502000967812) (lf 7527082324569524437036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120437257) (lf 91269867372582) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908965) (lf 16375513136) (lf 1908965) (lf 1908965)) (lf 3539327))) (node (node (node (lf 5033271307) (lf 1008911880586788928) (lf 5033271307) (lf 5033271307)) (node (lf 35737416622125) (lf 116561118134336) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712329) (lf 1130533262130511942) (lf 1712329) (lf 1712329)) (node (lf 1144050111280365782) (lf 1044953871946678310) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 29139004465157) (lf 98966247473176) (lf 29139004465157) (lf 29139004465157)) (node (lf 499739) (lf 137998104920076) (lf 499739) (lf 499739)) (node (lf 15101272265) (lf 972886380290555912) (lf 15101272265) (lf 15101272265)) (lf 3522845)) (node (node (lf 972878684850667668) (lf 7896161312436369653788) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115624304824) (lf 11007123492) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 127553416003606) (lf 1892547) (lf 1892547)) (lf 3424597)) (node (node (lf 2617548809) (lf 112161729380396) (lf 2617548809) (lf 2617548809)) (node (lf 128107132035269) (lf 1130533259983028262) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307900154029) (lf 13154385988) (lf 130307900154029) (lf 130307900154029)) (lf 10201096216))))) (node (node (node (node (node (lf 1106053) (lf 864780749122306076) (lf 1106053) (lf 1106053)) (node (lf 3825524745) (lf 117659287601196) (lf 3825524745) (lf 3825524745)) (node (lf 119311039013001) (lf 1107976778201088038) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 135253218738246) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 918844280247222307) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 434227) (lf 139650862661696) (lf 434227) (lf 434227)) (node (lf 5704933395) (lf 138001997889606) (lf 5704933395) (lf 5704933395)) (node (lf 16577798329) (lf 118759604289584) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108257235091) (lf 7896071238244798824472) (lf 117108257235091) (lf 117108257235091)) (node (lf 417835) (lf 936833944040112140) (lf 417835) (lf 417835)) (node (lf 680011) (lf 936823497874341896) (lf 680011) (lf 680011)) (lf 3490079)) (node (node (lf 253979) (lf 139648446742556) (lf 253979) (lf 253979)) (node (lf 565315) (lf 1269808) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 738672805482364950) (lf 1990819) (lf 1990819)) (lf 3490135))) (node (node (node (lf 872488965) (lf 878307491057238046) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 109962840309806) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 138004279394352) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927441) (lf 135256305746036) (lf 16040927441) (lf 16040927441))) (node (node (lf 13758734477) (lf 14362894422) (lf 13758734477) (lf 13758734477)) (node (lf 103916265447589) (lf 139652204838996) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 1071984265065775208) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056427) (lf 135254426697776) (lf 2056427) (lf 2056427))) (node (node (lf 7822230220957885309074) (lf 6420178592157042720796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1400987) (lf 828747553117241358) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 1044953870201847820) (lf 1663131) (lf 1663131)) (lf 3522869)) (node (node (lf 8117414155484147122316) (lf 7896017198347805163550) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 1769595) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 8560181045397803286550) (lf 15906676933) (lf 15906676933)) (lf 3162467))) (node (node (node (lf 13221798021) (lf 954870334929666092) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 7896071253637961613364) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 138003206307896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007157) (lf 90168543805476) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911371) (lf 85772107743256) (lf 96217938911371) (lf 96217938911371)) (node (lf 3422871575) (lf 137997836484616) (lf 3422871575) (lf 3422871575)) (node (lf 65426780905495) (lf 135249057988616) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 891820486949388356) (lf 3195139) (lf 3195139))) (node (node (lf 118208171532423) (lf 7379481341585722294300) (lf 118208171532423) (lf 118208171532423)) (node (lf 12684992669) (lf 747682760227078164) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 90169885884436) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 1368227) (lf 9371909846634584522782) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 90170355744804) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 14496874534) (lf 16040911047) (lf 16040911047)) (lf 3252619))) (node (node (node (lf 1122313) (lf 918841538447507508) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 9371909858729212428340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1071964473856475204) (lf 1712209) (lf 1712209)) (node (lf 7986896983) (lf 1044926379994775590) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013723795) (lf 9371720692151699734552) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 1130537656016338952) (lf 4362543157) (lf 4362543157)) (node (lf 14564384981) (lf 1044909887320358920) (lf 14564384981) (lf 14564384981)) (lf 3293453)) (node (node (lf 101715094462613) (lf 7896071240443822080028) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 85222217875478) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 7305739396888977145876) (lf 843843) (lf 843843)) (lf 3440973)) (node (node (lf 1368103) (lf 7379562415175108132908) (lf 1368103) (lf 1368103)) (node (lf 99135754491495030974873608) (lf 1130511269750145062) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 109412288176133265261412394) (lf 114361557975096) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 878296495538143256)))) (node (node (node (node (lf 1597573) (lf 954848888547205148) (lf 1597573) (lf 1597573)) (node (lf 3288637449) (lf 7084360467899201519662) (lf 3288637449) (lf 3288637449)) (node (lf 8560226109437932765320) (lf 138001057775664) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927727) (lf 130855843250256) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997285959254020) (lf 13422362691) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089970077883973778) (lf 7896161336625625464904) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14295916691) (lf 1062963871671484496) (lf 14295916691) (lf 14295916691)) (node (lf 16443449529) (lf 101163660148784) (lf 16443449529) (lf 16443449529))) (node (node (lf 86321931657349) (lf 7822320290746845429784) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564861) (lf 1062934733606715404) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 118756383653896) (lf 1810643) (lf 1810643)) (lf 3457325)) (node (node (lf 1302683) (lf 7379472335485979164702) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 13153894427) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 747680004737122326) (lf 7047258181) (lf 7047258181)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 963857187447791646) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 112161863598126) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 130852286480432) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857723298000) (lf 6789149506826970382372) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025301) (lf 85221278965768) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307415701) (lf 1130534364192292972) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093889002893577470014) (lf 7674728341350577111096) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1237015) (lf 7526983236581629083676) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1130512367651176462) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 114358739402766) (lf 15101304989) (lf 15101304989)) (lf 3473719)) (node (node (lf 1288063580369010702) (lf 7527136360068471586846) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8412670172896167502018) (lf 15838961772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 101166076067876) (lf 15369543845) (lf 15369543845)) (lf 3309929))) (node (node (node (lf 4764852231) (lf 13087637548) (lf 4764852231) (lf 4764852231)) (node (lf 1062944631225090188) (lf 7822320306140008218676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436432455) (lf 1107986673805738040) (lf 5436432455) (lf 5436432455)) (node (lf 1675403390463279156) (lf 972885282657959972) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14026924173) (lf 7084261376612771282968) (lf 14026924173) (lf 14026924173)) (node (lf 11437512784544570687526) (lf 1130511267736879112) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1540295949585793046) (lf 6789140484234552836104) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3318163) (lf 1071975471724216388) (lf 3318163) (lf 3318163))) (node (node (lf 963853893275631750) (lf 95667980976156) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362592303) (lf 1130512368053829652) (lf 4362592303) (lf 4362592303)) (node (lf 193522637217872) (lf 114359142055956) (lf 193522637217872) (lf 193522637217872)) (lf 3178821)) (node (node (lf 3557138469) (lf 7527055302971760164908) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453701) (lf 891802894427799588) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 12348489776) (lf 15503777959) (lf 15503777959)) (lf 3416479))) (node (node (node (lf 13490004103) (lf 13087703092) (lf 13490004103) (lf 13490004103)) (node (lf 131403384938639) (lf 109964048269376) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 1130517868967493702) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 91268055433254) (lf 17114783987) (lf 17114783987))) (node (node (lf 15944596496403) (lf 7895990173451506008088) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288703129) (lf 698139315498287116) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 7674674271766769500168) (lf 119311441666201) (lf 119311441666201)) (lf 3424537)) (node (node (lf 119309428007063) (lf 7822320292945868685340) (lf 119309428007063) (lf 119309428007063)) (node (lf 70922862534705) (lf 1130517865746268182) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892581) (lf 90170020102166) (lf 1892581) (lf 1892581)) (lf 3408207)) (node (node (lf 127005338427527) (lf 105564659515436) (lf 127005338427527) (lf 127005338427527)) (node (lf 110514274869385) (lf 936839992360697894) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 12349079608) (lf 16040943787) (lf 16040943787)) (lf 900827138058944536)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (node (lf 7046733833) (lf 7379562416274619760686) (lf 7046733833) (lf 7046733833)) (node (lf 630859) (lf 138001863180336) (lf 630859) (lf 630859)) (node (lf 17114718439) (lf 15973679214) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758472331) (lf 13691805772) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 139651399532616) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 1107999867945271376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135256306548920) (lf 936857579513495600) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 117108257235077) (lf 112160387203096) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056381) (lf 1098963530625744908) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 129751768203276) (lf 1827027) (lf 1827027)) (lf 3457327)) (node (node (lf 10478020865789331144716) (lf 9371720695450234617886) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1613893) (lf 13288128539) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 891795194289455126) (lf 7852564549) (lf 7852564549)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 9371900848231422787630) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 135250333057072) (lf 114912724082829) (lf 114912724082829)) (node (lf 1990771) (lf 8781397866791225835556) (lf 1990771) (lf 1990771))) (node (node (lf 3154239499) (lf 17047249022) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424759956) (lf 1130484879457419272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 91268592222216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1148555360443678910) (lf 7674737348549831868472) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2080563219) (lf 6420241642551826022428) (lf 2080563219) (lf 2080563219)) (node (lf 4094074925) (lf 1130531059349127182) (lf 4094074925) (lf 4094074925)) (node (lf 1008927826794610844) (lf 738668407435853838) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3391803)) (node (node (lf 999903581552459926) (lf 7822320294045380313118) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 16846274670) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 127554355527716) (lf 7047274567) (lf 7047274567)) (lf 3309933))) (node (node (node (lf 11208302727) (lf 954858784151855150) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 7449698375) (lf 936856485035114564) (lf 7449698375) (lf 7449698375)) (node (lf 134706483601589) (lf 1044953871812460580) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114358739894408) (lf 9371657641756916432920) (lf 114358739894408) (lf 114358739894408)) (node (lf 11437512784544167936022) (lf 1130517864806744072) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 9076798002144061571270) (lf 6789149491433807593480) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 936857582734803014) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 7527082315773431414812) (lf 13745439023113) (lf 13745439023113)) (node (lf 516127) (lf 1044920335634071572) (lf 516127) (lf 516127)) (node (lf 1013431976714764496) (lf 738671705970737172) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293509)) (node (node (lf 125906229502117) (lf 9371729710346070769708) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 1062939682415673380) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908967) (lf 1769520) (lf 1908967) (lf 1908967)) (lf 3441023))) (node (node (node (lf 900803497552822404) (lf 918841539252813888) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176664260750) (lf 112163071557696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206733) (lf 1044943975603830854) (lf 15101206733) (lf 15101206733)) (node (lf 16577781975) (lf 828753599491670054) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 7379508360984463310872) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565532881048) (lf 747682759690207244) (lf 105565532881048) (lf 105565532881048)) (node (lf 14564368585) (lf 8560172030501967134728) (lf 14564368585) (lf 14564368585)) (lf 3440925)) (node (node (lf 119309428007049) (lf 7896125283639350624284) (lf 119309428007049) (lf 119309428007049)) (node (lf 11806492703664705601584) (lf 1071941933532561430) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1876131) (lf 108861718052886) (lf 1876131) (lf 1876131)) (lf 3342675)) (node (node (lf 1035923583015338118) (lf 9371846803936382615596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125705) (lf 1044926383417786406) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429720636300764741676) (lf 127556503011396) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 963853888912908312)))) (node (node (node (node (lf 1335443) (lf 783713201077731358) (lf 1335443) (lf 1335443)) (node (lf 7046897673) (lf 105564793733166) (lf 7046897673) (lf 7046897673)) (node (lf 1053954476615417994) (lf 138002668585008) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773452463) (lf 135255500439656) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11610988677) (lf 14227767363) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593337380) (lf 139651667968076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 138004548747372) (lf 64327135043605) (lf 64327135043605)) (node (lf 1040507) (lf 127557845188656) (lf 1040507) (lf 1040507))) (node (node (lf 117110136348821) (lf 9371909843336049639448) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056383) (lf 747682759824424974) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 747674507178983436) (lf 1728715) (lf 1728715)) (lf 3375413)) (node (node (lf 846763051944411276) (lf 7084360459103108497438) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412128261) (lf 13959913552) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 7305793441184017317910) (lf 16443580645) (lf 16443580645)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 864785697394393132) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 139649654702126) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 891813891691561016) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 118758262046756) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 6641530511643681980440) (lf 11745222795) (lf 11745222795)) (node (lf 7986421811) (lf 738675560167014408) (lf 7986421811) (lf 7986421811)) (node (lf 9003002018649834291348) (lf 108860778528776) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 70927023611969) (lf 936849886153408568) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 87421443301511) (lf 7895981168451274506268) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559213) (lf 1130538755930636302) (lf 12953559213) (lf 12953559213)) (node (lf 17114587351) (lf 828740400520232974) (lf 17114587351) (lf 17114587351)) (lf 3522875)) (node (node (lf 319523) (lf 112160789856286) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 1048699) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 11006902308) (lf 16577798375) (lf 16577798375)) (lf 3195253))) (node (node (node (lf 13355835527) (lf 11677491246) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 7896161325630509187124) (lf 61026049810447) (lf 61026049810447)) (node (lf 1504262754050588742) (lf 1044942876092203076) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 134705544077493) (lf 8781695104366632828964) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13959790728) (lf 7527046284777389129752) (lf 13959790728) (lf 13959790728)) (node (lf 3825639449) (lf 1130531058946473992) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 882780298319101960) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 118761215492176) (lf 3211529) (lf 3211529))) (node (node (lf 1261038683667218452) (lf 9371756723147742019612) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8523341855) (lf 10067337238) (lf 8523341855) (lf 8523341855)) (node (lf 123709958062288) (lf 747678910594203668) (lf 123709958062288) (lf 123709958062288)) (lf 3293511)) (node (node (lf 1026919682631049378) (lf 7822230229749414133804) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259970569) (lf 137999849750566) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 16509747248) (lf 15638241481) (lf 15638241481)) (lf 3211649))) (node (node (node (lf 9597722763) (lf 12886237248) (lf 9597722763) (lf 9597722763)) (node (lf 4362477615) (lf 9371900858127027437632) (lf 4362477615) (lf 4362477615)) (node (lf 1843409) (lf 1071965573368102982) (lf 1843409) (lf 1843409)) (node (lf 16577896681) (lf 1071975469710950438) (lf 16577896681) (lf 16577896681))) (node (node (lf 46732801187861) (lf 9371756720948718764056) (lf 46732801187861) (lf 46732801187861)) (node (lf 1007677) (lf 828747552983023628) (lf 1007677) (lf 1007677)) (node (lf 123709622395033) (lf 8560181037701221892104) (lf 123709622395033) (lf 123709622395033)) (lf 3359007)) (node (node (lf 7969822186296669536392) (lf 116558702215196) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115624304824) (lf 11006861348) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 130851950936086) (lf 1892515) (lf 1892515)) (lf 3359063)) (node (node (lf 7046750245) (lf 9371864818334892130348) (lf 7046750245) (lf 7046750245)) (node (lf 114912455598217) (lf 1071947981182058534) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676941) (lf 114362497499206) (lf 15906676941) (lf 15906676941)) (lf 13087473688))))) (node (node (node (node (node (lf 1138821) (lf 878307490923020316) (lf 1138821) (lf 1138821)) (node (lf 7046897703) (lf 9371909854331165917228) (lf 7046897703) (lf 7046897703)) (node (lf 128107668906121) (lf 1130538757541249062) (lf 128107668906121) (lf 128107668906121)) (node (lf 8523735147) (lf 13288603718) (lf 8523735147) (lf 8523735147))) (node (node (lf 1155085) (lf 918844288233209928) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 7822338331533634011208) (lf 12148170899) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 138003206504528) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577667257) (lf 1044936275599491120) (lf 16577667257) (lf 16577667257))) (node (node (lf 99516339626131) (lf 105563317338136) (lf 99516339626131) (lf 99516339626131)) (node (lf 417819) (lf 118757658820620) (lf 417819) (lf 417819)) (node (lf 679963) (lf 1044953869933412360) (lf 679963) (lf 679963)) (lf 3522847)) (node (node (lf 221203) (lf 6420241643651337650206) (lf 221203) (lf 221203)) (node (lf 581699) (lf 2056240) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 6789140491931134230550) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539287))) (node (node (node (lf 2483101701) (lf 900827138461597726) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 9371846805035894243374) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 129752774836272) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906709713) (lf 16375611508) (lf 15906709713) (lf 15906709713))) (node (node (lf 95118293049477) (lf 1144031961552699459) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447573) (lf 123159664394326) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1130534363923857512) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 14496563248) (lf 2089087) (lf 2089087))) (node (node (lf 7822230218758660702340) (lf 6641539521041959993372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056363) (lf 1130504671069667342) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1062968268711362572) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359031)) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 2056408) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 8560226081394077073430) (lf 15906676901) (lf 15906676901)) (lf 3309923))) (node (node (node (lf 1543577607) (lf 963877534184423468) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 105565196386356) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1130531062167699512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 64329148440629) (lf 8560118002699601379364) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 96217938911367) (lf 9371648634557661675544) (lf 96217938911367) (lf 96217938911367)) (node (lf 7986372647) (lf 828747552714588168) (lf 7986372647) (lf 7986372647)) (node (lf 1540295949585891398) (lf 9127854088) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3219847) (lf 8560226106682844512324) (lf 3219847) (lf 3219847))) (node (node (lf 711652314142883974) (lf 7527055294175667142684) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 864795044384964764) (lf 1130494775867523092) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 193522637217872) (lf 9932505108) (lf 193522637217872) (lf 193522637217872)) (lf 3506497)) (node (node (lf 1400995) (lf 123155906297886) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 828752501791981604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 127554489745446) (lf 16040911015) (lf 16040911015)) (lf 3449251))) (node (node (node (lf 4899151881) (lf 954862082686738484) (lf 4899151881) (lf 4899151881)) (node (lf 91277957943849737030778894) (lf 123157382692916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436448841) (lf 1130534361507938372) (lf 5436448841) (lf 5436448841)) (node (lf 69826975162455) (lf 1071947978161651750) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14161207443) (lf 7084333434206809341976) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 1130538755527983112) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441764505) (lf 74775381016584) (lf 119311441764505) (lf 119311441764505)) (lf 3277077)) (node (node (lf 119307280507029) (lf 105563585773596) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325167) (lf 137998776008726) (lf 17114325167) (lf 17114325167)) (node (lf 876611) (lf 7674674278363839266836) (lf 876611) (lf 876611)) (lf 3457357)) (node (node (lf 385063) (lf 7527136367765052981292) (lf 385063) (lf 385063)) (node (lf 12101532530700077006856) (lf 891803996086911014) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040960235) (lf 14497022008) (lf 16040960235) (lf 16040960235)) (lf 878297595049787416)))) (node (node (node (node (lf 1138823) (lf 963856087936163868) (lf 1138823) (lf 1138823)) (node (lf 7046832165) (lf 7527082325669036064814) (lf 7046832165) (lf 7046832165)) (node (lf 8560262138234951729288) (lf 107756703318043) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8523735087) (lf 135253889826896) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797121270128132100) (lf 13423370312) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1071971070926241872) (lf 16309215443) (lf 16309215443)) (node (lf 15638143161) (lf 891820483057057840) (lf 15638143161) (lf 15638143161))) (node (node (lf 99516339658901) (lf 109961363914776) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548467) (lf 1130533258238197772) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 1044909888931430408) (lf 1810635) (lf 1810635)) (lf 3359023)) (node (node (lf 1269907) (lf 7527046288075924013086) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 13154607172) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 6789149499130388987926) (lf 7852630117) (lf 7852630117)) (lf 3473755))) (node (node (node (lf 4630683653) (lf 10603487262) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 9371864819434403758126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124497688531386436) (lf 138004682096688) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15973843152) (lf 7305658340891777351716) (lf 15973843152) (lf 15973843152))) (node (node (lf 7527046286980775231620) (lf 15033983072) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 108862054031430) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 639585917098639368) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093889002893577404478) (lf 972885284000137272) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 2080579607) (lf 7895918118056491204636) (lf 2080579607) (lf 2080579607)) (node (lf 4362575925) (lf 936833944174329870) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 14496677902) (lf 14832804045) (lf 14832804045)) (lf 3506487)) (node (node (lf 10551816850382935736334) (lf 7896071241543333707806) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7822338331541218279556) (lf 15838699628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 108862657576996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391851))) (node (node (node (lf 4764917767) (lf 1144008874291871788) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674252) (lf 7896107282434980642868) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747527) (lf 891820488761327684) (lf 7449747527) (lf 7449747527)) (node (lf 13724904574675183108148) (lf 8560172045895129923620) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14026924169) (lf 7379409281792660979736) (lf 14026924169) (lf 14026924169)) (node (lf 11437512784544570687510) (lf 891797947497889800) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 135804250415303) (lf 972867688592605192) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326211) (lf 118760410185796) (lf 3326211) (lf 3326211))) (node (node (lf 963857191877664902) (lf 9371729701549977747484) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4362592287) (lf 936833944576983060) (lf 4362592287) (lf 4362592287)) (node (lf 193522637217872) (lf 14496727060) (lf 193522637217872) (lf 193522637217872)) (lf 3195205)) (node (node (lf 3557072901) (lf 7822203208151649861676) (lf 3557072901) (lf 3557072901)) (node (lf 57729259987013) (lf 1130512369127571492) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 13153894448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359103))) (node (node (node (lf 10268778629) (lf 900825489529700416) (lf 10268778629) (lf 10268778629)) (node (lf 855780147877691534) (lf 9371846814931498893376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432137) (lf 118760544624710) (lf 14027432137) (lf 14027432137)) (node (lf 16577880279) (lf 7231952430489609371686) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465171) (lf 95667712540696) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526453) (lf 10403020812) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 7305793433487435923464) (lf 14564384921) (lf 14564384921)) (lf 3522841)) (node (node (lf 101715094446217) (lf 109961632350236) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779568176) (lf 138003206029334) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 10066722838) (lf 1925349) (lf 1925349)) (lf 3457359)) (node (node (lf 95668720124038) (lf 9371810775139363586092) (lf 95668720124038) (lf 95668720124038)) (node (lf 128107132035271) (lf 1130517866820010022) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 108864805060676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 918841536568459288)))) (node (node (node (node (lf 1204363) (lf 1144000075715338268) (lf 1204363) (lf 1204363)) (node (lf 3825606665) (lf 7527136368864564609070) (lf 3825606665) (lf 3825606665)) (node (lf 876619) (lf 108862053597232) (lf 876619) (lf 876619)) (node (lf 16040911023) (lf 16510550134) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049483) (lf 1144026463994478659) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 116561923440716) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 1130538760359821392) (lf 1744981) (lf 1744981)) (node (lf 1108019664322756792) (lf 118760543928368) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 117110136316053) (lf 9371864807339775852568) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 698140415144149006) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 130851279847436) (lf 1827019) (lf 1827019)) (lf 3506479)) (node (node (lf 1279038238836817932) (lf 7084333437505344225310) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 13288824902) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 118757322522646) (lf 7852564517) (lf 7852564517)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 1144001175226966046) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 117659421818926) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 10402922544) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 747687706687225892) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080497671) (lf 5829873772398985314328) (lf 2080497671) (lf 2080497671)) (node (lf 9002839869819446395028) (lf 1130485978969063432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 9127198728) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555360443547838) (lf 8560181064089500958776) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5838725143) (lf 6641602571436743295004) (lf 5838725143) (lf 5838725143)) (node (lf 4094074909) (lf 1130533258372415502) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 972867688995258382) (lf 15101321431) (lf 15101321431)) (lf 3440955)) (node (node (lf 999903581552459918) (lf 7896107270340352737310) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 16846323828) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 129753378816036) (lf 7449927751) (lf 7449927751)) (lf 3342701))) (node (node (node (lf 13355786375) (lf 954870335063883822) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 7896125296833490157620) (lf 26941189316623) (lf 26941189316623)) (node (lf 5033746447) (lf 1130517868833275972) (lf 5033746447) (lf 5033746447)) (node (lf 16443547861) (lf 1062968270321975332) (lf 16443547861) (lf 16443547861))) (node (node (lf 114358739894408) (lf 6420241640352802766872) (lf 114358739894408) (lf 114358739894408)) (node (lf 1515577) (lf 118757658787848) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 972868788104249352) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 1044953874094161990) (lf 3514795) (lf 3514795))) (node (node (lf 31337759301653) (lf 7822230220953321111580) (lf 31337759301653) (lf 31337759301653)) (node (lf 1040447) (lf 1130531059751780372) (lf 1040447) (lf 1040447)) (node (lf 1013431976714764496) (lf 6789140490831622602772) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342661)) (node (node (lf 125905692565637) (lf 7084360466799689891884) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 1071946881670430756) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 15570108464) (lf 15638257865) (lf 15638257865)) (lf 3473791))) (node (node (node (lf 1006739467) (lf 963875884313002048) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 9371864829330008408128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712333) (lf 1044943973456347206) (lf 1712333) (lf 1712333)) (node (lf 140204310421719) (lf 972885282792177702) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46731190542357) (lf 7527082313574408159256) (lf 46731190542357) (lf 46731190542357)) (node (lf 499763) (lf 1130494775330652172) (lf 499763) (lf 499763)) (node (lf 119311307448473) (lf 882780302345797640) (lf 119311307448473) (lf 119311307448473)) (lf 3473693)) (node (node (lf 828746454143238280) (lf 112160655638556) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806492703664705568816) (lf 1130534358420930582) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925351) (lf 114359276273686) (lf 1925351) (lf 1925351)) (lf 3375445)) (node (node (lf 3288653861) (lf 7822338316140471222316) (lf 3288653861) (lf 3288653861)) (node (lf 128106595147913) (lf 1130531060959739942) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726093) (lf 130855037943876) (lf 15906726093) (lf 15906726093)) (lf 10200834072)))) (node (node (node (node (lf 1597587) (lf 810734798842003486) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 9371810776238875213870) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 14496784432) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 15570305128) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758472325) (lf 14228676692) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593337364) (lf 117661971955796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1531287650685304900) (lf 138005085618292) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007723) (lf 129756868476976) (lf 1007723) (lf 1007723))) (node (node (lf 117110136283269) (lf 123155503644696) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466539) (lf 1130494775464869902) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 828739301008605196) (lf 2056403) (lf 2056403)) (lf 3391797)) (node (node (lf 990878240020267148) (lf 7379508364282998194206) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926090784102505085681668) (lf 16846028880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 8560172038198548529174) (lf 15638241477) (lf 15638241477)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 918828887084204067) (lf 13221601413) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 7379562419573154644020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 1130512370469748792) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 1044925280483147812) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480967) (lf 7084252369413516525592) (lf 10671480967) (lf 10671480967)) (node (lf 3825524759) (lf 747682759421771784) (lf 3825524759) (lf 3825524759)) (node (lf 1761367) (lf 114358336749576) (lf 1761367) (lf 1761367)) (node (lf 211114890608736) (lf 7674737355146901635140) (lf 211114890608736) (lf 211114890608736))) (node (node (lf 118208171548823) (lf 94568469331996) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559197) (lf 9933119508) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 118756785651726) (lf 14967038111) (lf 14967038111)) (lf 3350935)) (node (node (lf 352291) (lf 9371864810638310735902) (lf 352291) (lf 352291)) (node (lf 118210990497927) (lf 2056320) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 11140464678) (lf 15638257863) (lf 15638257863)) (lf 3228021))) (node (node (node (lf 11208417415) (lf 13087653934) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 116560312827956) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504246260973486094) (lf 1130531062973005892) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 1103514964915290292) (lf 1044925282094219300) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1543675923) (lf 7822194189957278826520) (lf 1543675923) (lf 1543675923)) (node (lf 532537) (lf 1130533257969762312) (lf 532537) (lf 532537)) (node (lf 9076798001593970114710) (lf 891787497708060680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326217) (lf 1062977069904658536) (lf 3326217) (lf 3326217))) (node (node (lf 1261038683667218440) (lf 7379562406379015110684) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953575599) (lf 16845553686) (lf 12953575599) (lf 12953575599)) (node (lf 123709823844560) (lf 828743699055116308) (lf 123709823844560) (lf 123709823844560)) (lf 3457353)) (node (node (lf 1026915284114751620) (lf 7896017206044386557996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 828753601303609382) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908937) (lf 1048624) (lf 1908937) (lf 1908937)) (lf 702645109250031640))) (node (node (node (lf 13624254603) (lf 12885450816) (lf 13624254603) (lf 13624254603)) (node (lf 4362477613) (lf 117660629778496) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 1130534361642156102) (lf 1728595) (lf 1728595)) (node (lf 16577896665) (lf 1044926381605847078) (lf 16577896665) (lf 16577896665))) (node (node (lf 83418980840614172431630340) (lf 7379562404179991855128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516147) (lf 882790748511567884) (lf 516147) (lf 516147)) (node (lf 15101272217) (lf 891787501600555016) (lf 15101272217) (lf 15101272217)) (lf 3408159)) (node (node (lf 972878684850651272) (lf 9371900838335818137628) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953567420) (lf 11141341222) (lf 12953567420) (lf 12953567420)) (node (lf 1990891) (lf 135249997512726) (lf 1990891) (lf 1990891)) (lf 3408215)) (node (node (lf 3825606695) (lf 7896161321232462676012) (lf 3825606695) (lf 3825606695)) (node (lf 128107668906181) (lf 1130534359494672422) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676909) (lf 14497136710) (lf 15906676909) (lf 15906676909)) (lf 711654507528044572))))) (node (node (node (node (node (lf 1204357) (lf 900827138327379996) (lf 1204357) (lf 1204357)) (node (lf 7046750217) (lf 123156845821996) (lf 7046750217) (lf 7046750217)) (node (lf 8560262142083443769540) (lf 91269868027942) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960495) (lf 14497218640) (lf 7449960495) (lf 7449960495))) (node (node (lf 24740957888523) (lf 963880284506996808) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308936883) (lf 112163608428616) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1044949473161969744) (lf 14430150867) (lf 14430150867)) (node (lf 16443580633) (lf 1098979471933243440) (lf 16443580633) (lf 16443580633))) (node (node (lf 117108525670547) (lf 9371810764144247308312) (lf 117108525670547) (lf 117108525670547)) (node (lf 1007667) (lf 1044920335097200652) (lf 1007667) (lf 1007667)) (node (lf 1558312546783019034) (lf 1062968268442927112) (lf 1558312546783019034) (lf 1558312546783019034)) (lf 3326245)) (node (node (lf 221195) (lf 6641602572536254922782) (lf 221195) (lf 221195)) (node (lf 614467) (lf 12349300792) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 972867689532129302) (lf 1876069) (lf 1876069)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 918841536971112478) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 7822338317239982850094) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 138004547862576) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723298000) (lf 16509829238) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 112710479093893) (lf 15033172003) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973625493) (lf 139652339056726) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 1130537662458789992) (lf 121510599237781) (lf 121510599237781)) (node (lf 70927023792239) (lf 127551939608624) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 7822230220957683957892) (lf 7084261378811794538524) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056347) (lf 882790748645785614) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 90169483231246) (lf 15101305045) (lf 15101305045)) (lf 3408183)) (node (node (lf 1288046537603203086) (lf 9371756724247253647390) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 125908377247941) (lf 15570526312) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 91270471270436) (lf 16443547845) (lf 16443547845)) (lf 3178857))) (node (node (node (lf 4764803079) (lf 11544059948) (lf 4764803079) (lf 4764803079)) (node (lf 846771849111306380) (lf 9371810779537410097204) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 1071957876786708536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 64328208916533) (lf 828752499980042276) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 783713206178758790) (lf 6346391613663047041048) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7986274327) (lf 1130504670667014152) (lf 7986274327) (lf 7986274327)) (node (lf 1540278906820018198) (lf 6125057697579801018376) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3227907) (lf 936856483223175236) (lf 3227907) (lf 3227907))) (node (node (lf 7895918115861830975622) (lf 7822203199355556839452) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 137998641790996) (lf 1564735) (lf 1564735)) (node (lf 23623114832) (lf 107762072190996) (lf 23623114832) (lf 23623114832)) (lf 3522881)) (node (node (lf 1466531) (lf 139648580960286) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 882795697320525860) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 134151559610406) (lf 16577781959) (lf 16577781959)) (lf 3187075))) (node (node (node (lf 9740205143286557491204) (lf 12080930868) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 139650057355316) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223437) (lf 936857584546742342) (lf 6510223437) (lf 6510223437)) (node (lf 8523800679) (lf 1098969576328527910) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 7379481339386699038744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 698136016963354636) (lf 3825639449) (lf 3825639449)) (node (lf 15101272279) (lf 7231952413996934955016) (lf 15101272279) (lf 15101272279)) (lf 3375385)) (node (node (lf 101715094462601) (lf 9371810766343270563868) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 891797948437413910) (lf 17114325151) (lf 17114325151)) (node (lf 942147) (lf 972878684514353172) (lf 942147) (lf 942147)) (lf 3490125)) (node (node (lf 319495) (lf 7822284272944942678060) (lf 319495) (lf 319495)) (node (lf 119310502125765) (lf 891803993939427366) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 127555697705016) (lf 15906726091) (lf 15906726091)) (lf 864780748853870616)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 3825508361) (lf 7896017207143898185774) (lf 3825508361) (lf 3825508361)) (node (lf 8560262142083443769480) (lf 107762541953072) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114718443) (lf 13959692368) (lf 17114718443) (lf 17114718443))) (node (node (lf 10537246859) (lf 13691543628) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579237) (lf 117661166649416) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1130534362313244752) (lf 14430134419) (lf 14430134419)) (node (lf 135256306680024) (lf 936856480001851440) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 117108525703317) (lf 9371846792941266337816) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548459) (lf 1071941932861472780) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 90169349013516) (lf 2056413) (lf 2056413)) (lf 3408175)) (node (node (lf 1269899) (lf 7822194193255813709854) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 13154345028) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 972868789043773462) (lf 7315693637) (lf 7315693637)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 10940039198) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 7896161322331974303790) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 138005084799024) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15973810384) (lf 972868789983297572) (lf 15973810384) (lf 15973810384))) (node (node (lf 1171471) (lf 17046986878) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 698134917183275016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 972859992011096072) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884496544902529086) (lf 8560172056890246201400) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47830836387863) (lf 86871887822876) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 1130517865209397262) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 130851414065166) (lf 14832803997) (lf 14832803997)) (lf 3522871)) (node (node (lf 855771350710796430) (lf 105563719991326) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412634141899923931268) (lf 16846258284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 114360215797796) (lf 1892455) (lf 1892455)) (lf 3178861))) (node (node (node (lf 9597689991) (lf 878307492130979886) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 109963242962996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436399631) (lf 891820486613844036) (lf 5436399631) (lf 5436399631)) (node (lf 16443662549) (lf 972886382169604132) (lf 16443662549) (lf 16443662549))) (node (node (lf 14026907785) (lf 7526983234382605828120) (lf 14026907785) (lf 14026907785)) (node (lf 11437512781245633052694) (lf 1130512367248523272) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 119311441649815) (lf 738665114269679624) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 972891882009526342) (lf 3350935) (lf 3350935))) (node (node (lf 963857191810515078) (lf 7084360458003596869660) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523358271) (lf 1130517865612050452) (lf 8523358271) (lf 8523358271)) (node (lf 123710025179345) (lf 135249863294996) (lf 123710025179345) (lf 123710025179345)) (lf 3227973)) (node (node (lf 88255274414894044026257412) (lf 7895990184446622285868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 118758262923300) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 13288128560) (lf 1908841) (lf 1908841)) (lf 3383707))) (node (node (node (lf 13490004101) (lf 900827140743299136) (lf 13490004101) (lf 13490004101)) (node (lf 1071961176664260774) (lf 7822338327135587500096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027432137) (lf 118760544362566) (lf 14027432137) (lf 14027432137)) (node (lf 17114783975) (lf 972878685722312742) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190509587) (lf 9371729699350954491928) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416622745) (lf 9396248588) (lf 12416622745) (lf 12416622745)) (node (lf 15101272277) (lf 7674728314962298044424) (lf 15101272277) (lf 15101272277)) (lf 3375389)) (node (node (lf 119307280490633) (lf 9371846795140289593372) (lf 119307280490633) (lf 119307280490633)) (node (lf 96718788228421268288241712) (lf 1044920335768289302) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990885) (lf 101165136543766) (lf 1990885) (lf 1990885)) (lf 3490127)) (node (node (lf 126455515504802) (lf 7527172396562072010796) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912455614601) (lf 118758397141030) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 114362363281476) (lf 1941613) (lf 1941613)) (lf 954846689523949592)))) (node (node (node (node (lf 1335435) (lf 774708756708950046) (lf 1335435) (lf 1335435)) (node (lf 7046897713) (lf 7822284274044454305838) (lf 7046897713) (lf 7046897713)) (node (lf 15772262603) (lf 138001997414448) (lf 15772262603) (lf 15772262603)) (node (lf 17114718383) (lf 1769600) (lf 17114718383) (lf 17114718383))) (node (node (lf 112710479093899) (lf 963886874261880899) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 117661435084876) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 138002668978256) (lf 46734814781461) (lf 46734814781461)) (node (lf 135255501242552) (lf 118761215098928) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 99516339626117) (lf 116558433779736) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564843) (lf 1130485979371716622) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 738667307924226060) (lf 2056415) (lf 2056415)) (lf 3522863)) (node (node (lf 1279055281468424212) (lf 95668115193886) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 42336097181701) (lf 13288562758) (lf 42336097181701) (lf 42336097181701)) (node (lf 6778560549) (lf 1044917583901753366) (lf 6778560549) (lf 6778560549)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 783720904101576748) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 9371909855430677545006) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 882806692436803640) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679251) (lf 828752495148138532) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154370575) (lf 6346382606463792283672) (lf 3154370575) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 10402988040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 101164197019656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148555359906676926) (lf 972891881070002232) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 87421443301523) (lf 7527046286976412385308) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094009373) (lf 1071941932995690510) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 747675606690611214) (lf 17114603743) (lf 17114603743)) (lf 3473723)) (node (node (lf 8191210140077751713934) (lf 109961766567966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5839069255) (lf 16846340214) (lf 5839069255) (lf 5839069255)) (node (lf 7986798663) (lf 134151425392676) (lf 7986798663) (lf 7986798663)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 11677319203) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 112162266251316) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449698319) (lf 118760410406980) (lf 7449698319) (lf 7449698319)) (node (lf 16443547829) (lf 1071975469576732708) (lf 16443547829) (lf 16443547829))) (node (node (lf 13959807116) (lf 6641602569237720039448) (lf 13959807116) (lf 13959807116)) (node (lf 4362543157) (lf 138003205914632) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 747672313524437000) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 1062968272603676742) (lf 3547567) (lf 3547567))) (node (node (lf 10330428896601853558792) (lf 7896017197248293535772) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228243487) (lf 1130534358286712852) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095064) (lf 747678905225494548) (lf 123709958095064) (lf 123709958095064)) (lf 3162439)) (node (node (lf 125906229436549) (lf 7379508371979579588652) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 1107975678689460260) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 15838576688) (lf 15638257865) (lf 15638257865)) (lf 3506559))) (node (node (node (lf 2885787659) (lf 963877535526600768) (lf 2885787659) (lf 2885787659)) (node (lf 3288719405) (lf 7896161332227578953792) (lf 3288719405) (lf 3288719405)) (node (lf 15101206729) (lf 1130531063107223622) (lf 15101206729) (lf 15101206729)) (node (lf 140204310323415) (lf 972891879862042662) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46732801155093) (lf 7896017195049270280216) (lf 46732801155093) (lf 46732801155093)) (node (lf 499755) (lf 85221546786828) (lf 499755) (lf 499755)) (node (lf 14564368537) (lf 7674737322161552801800) (lf 14564368537) (lf 14564368537)) (lf 3490077)) (node (node (lf 972861642219094152) (lf 9371864809538799108124) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115624304824) (lf 82471963025430) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 14496743446) (lf 1990887) (lf 1990887)) (lf 3391829)) (node (node (lf 3825524773) (lf 7896125292435443646508) (lf 3825524773) (lf 3825524773)) (node (lf 119311039013061) (lf 1062940781927301158) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726061) (lf 135253084520516) (lf 15906726061) (lf 15906726061)) (lf 10939990040)))) (node (node (node (node (lf 7158066364012550996100) (lf 878300893987373086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 7527172397661583638574) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921925) (lf 16846094384) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960233) (lf 135255903092846) (lf 16040960233) (lf 16040960233))) (node (node (lf 11611119757) (lf 14362632278) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740197) (lf 9371909876321398472788) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531270608053633044) (lf 1062977065811017832) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089211) (lf 130856380121136) (lf 2089211) (lf 2089211))) (node (node (lf 6641530511650192507012) (lf 139648178307096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466523) (lf 85221681004558) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 118756651433996) (lf 1728667) (lf 1728667)) (lf 3424565)) (node (node (lf 990895282651873428) (lf 7527082316872943042590) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 97926681079912863791333380) (lf 1769499) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 7674737329858134196246) (lf 15638241445) (lf 15638241445)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 918828892922937388) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 7527136372163099492404) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 936849887965347896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880243) (lf 1071946878650023972) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 7379400274593406222360) (lf 11745222791) (lf 11745222791)) (node (lf 7986421799) (lf 1130494775062216712) (lf 7986421799) (lf 7986421799)) (node (lf 47834326425623) (lf 14496628744) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 972886384317087812) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879239) (lf 9371720694350722990108) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058221) (lf 16845537300) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 118756786307086) (lf 17114587295) (lf 17114587295)) (lf 3375425)) (node (node (lf 417827) (lf 116558836432926) (lf 417827) (lf 417827)) (node (lf 1035945575462789314) (lf 747687708499165220) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 101166210285606) (lf 15638257831) (lf 15638257831)) (lf 3277173))) (node (node (node (lf 13355901063) (lf 864790095440904244) (lf 13355901063) (lf 13355901063)) (node (lf 91276186993368266130636814) (lf 9371900851529957670964) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1504262754050588686) (lf 1062957274601717828) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 2023543) (lf 828753594659766310) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 7895981166252251250712) (lf 10134659219) (lf 10134659219)) (node (lf 4362543129) (lf 1071941932593037320) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509781) (lf 936823494652854280) (lf 123709622509781) (lf 123709622509781)) (lf 3178765)) (node (node (lf 1261038683667202056) (lf 7527136358968959959068) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953575583) (lf 738675561106538518) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 118757188304916) (lf 827459) (lf 827459)) (lf 3375437)) (node (node (lf 1026919682161262724) (lf 98967589650476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101532530700077023300) (lf 1130504672680280102) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449976939) (lf 107764488110136) (lf 7449976939) (lf 7449976939)) (lf 711652308504789016))) (node (node (node (lf 11476787339) (lf 13087801408) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474381430828) (lf 9371909865326282195008) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 1130537660177088582) (lf 5839167571) (lf 5839167571)) (node (lf 16577896633) (lf 891813885987192880) (lf 16577896633) (lf 16577896633))) (node (node (lf 86321931657363) (lf 7527136356769936703512) (lf 86321931657363) (lf 86321931657363)) (node (lf 516123) (lf 891797947766325260) (lf 516123) (lf 516123)) (node (lf 14564270233) (lf 8560226073697495678984) (lf 14564270233) (lf 14564270233)) (lf 3440927)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 12953567416) (lf 11141079078) (lf 12953567416) (lf 12953567416)) (node (lf 1925315) (lf 10067378198) (lf 1925315) (lf 1925315)) (lf 3424599)) (node (node (lf 3288653833) (lf 116559775957036) (lf 3288653833) (lf 3288653833)) (node (lf 119310502109321) (lf 1098969578946330662) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906480301) (lf 127556637229126) (lf 15906480301) (lf 15906480301)) (lf 878288799225069596))))))
set_option maxRecDepth 524288 in
private def p29055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b2358c69f0d611ad634f86b48d6f1a7c35b41ef838607ba20dc38f0835066e0c4819a833b06240ce41a38312068a0f0c1c103c1077e0e081de83b707040ed41dd838207720f6c1c303d90eb61c583ac87670e2c1d945ed8d4617b21e2c38d07890a2e0e3828a89270e4424941d9838207620d8c18b036106de0c581b6835f062c0d743af87160eba1d5c38b07553fee02e8f3c9ff301747e24f7f8d3e3dfa795c0611e553d361c58f4c887310e41d74ff7826e007a128c0b9003d092e125830f04a13fd607481789fe70fac7a44ff180aa3cba7f7c0551fdb170c7a44fcd8b463f3237bc6f706121e7c39c4feb80a607c60e185c503e11eae0298f3c8ea71eac3a94f5f8a763d7a7f4c1c30b9207ba04bc531012d3cf60e18f3c9fcf1e5c3bbc7cb0eed3f96789836c895b018479640e181c21492252c4ad09490e861c183a08abb01740e1855c9fc701f42924fe180b63cba7edc16d1fb5128e25185249fbf14b425a4fdd8b7a0f0e1c68055078519362c9849b0c993f4611c858f08563f420b7c16f1fb700cc0394fc38b3a3f0a7ecc5370ab13f0e2558fc28e631f3c39883089faf0d841be4f2783863c9a25dc16100e512de25b850b09750ec61c583b09fab14bc0ce4fcd871600f47e64fd3854a0a841944fd18bbe17ca7e7c5790af6007a7e6c43d075d3f2e33585849f931924365c6cb0ea53f1e1c1802707413d560b18f549f870e2c7e147578de21bf23a6c7570e993f0e0208fc29f8b16fc7ad4fc387fa0ec27e0c3671f7f14fc0d947599e521d623adc75b0f571eac2e84f8f8a2a10fa2bec5c10cf215f430e47ab8f261eaa26dc38d07d63e3a26cc4d90a26136a79bc0611e6d3ef624384d68953169c2548f909f7716dc26183b89f7305a402880729f6f001c0018144877f0e341df42b980b60f0a15ac2b9061a0ad27dac5270a6a1552793c0611e4d3ece09e853d09ad3ec6087852f09693896522814d865a0cbc4ef4149829a003c0a44d519c4a36ec14b8d509f5f070401d81d89f5b0d347b84fab81be047a7d4c4771e0713e42ad4097802a025c781470b8f721c2a7d3c21f04c53e962d581e0894b129429241f386c607ca7d1c0df028d3e8606f81249f3f15ac2b6861d0c553c460c58f110a4915762e481f28ab71574284855a8e771f6418487490e753e761668f9b8fa61ca63e287289f3314bc77341a1831206823e4c4890c811eee3e487ba9f2f0714112801e8f7f0d741bb47b78f6e1efa7cac1c30b8a16123abc7c90db51b663ab87c70db13e4e111826c8ef31f143bc4f9187160ffc7c7c037076118f62c286a10c7a14921b7c34b06dd3e361988370873f0e0c1cf4f8b8f8e1d5a7c4cf891f1637140fa8db29f1708341008da69f1336a46ea81fb1b793e1e288852308813e161c1858b07ae0e7a7c1c0df02413e06209842e9eff14fc1b386b69ee33dc42a44f7d8a5a0e942204f7b83060d4c09681a89ef3060c1ab80b703553dde2ee846d0c613dd61b0869f0cd61ad27b9c54b1ee30dcc7b7c79d0f3e1d120d9c18b03653db629b8f6b8d3e0d8435b4f69899204a636886fe8247048c00381288703070401a85a90552077a1bfc38106160dfa362c04107591b0e00086c50d853d9e2f4841a878f017c1e34f658d3e19ac35a85130c813d8e2a586ad1ec31f343ca46eb8f8a1baa1e3c38d09a2171c1e34f5f86ca1ae27aec59d07553d6e0e181f09eb314b42224f578cb21a527aac0df02951ae634f86b89ea70e2c0e08043003d3d4624385248877168c21d83aa9e9f0fa438347c18446091a365c6cb0f812cde59c8b370a493d362d58043075d3d2e3c987528e0f16f47a446cf8d9e1c1a041c18f01050f061c683c09e930e341e14f3f8b86172c1374f37871a3cfa36bc7050a961b5c3d046fb9e6e1bea7a3c60304e53d1622e8f438da61c0277dc7950a951db677d876c9e831a7c0f985c50b921ae279fc5cb07853cf62e481f09e77070c0f94f398686067a3b4c7691e6f1f3c3ca4f358232041c00f41138206044c00f4f33844609ca0cfc52f033d3cc629684b29e5f0e341e34f2d871a172c1e34f2183123c82795c1c30b9607ca792c33d06f91d3e2ff8f248dc31d3c3e186e09e3f062478f46e58f9e1da207ec0fd0ea21edc37247b18f861ec2391c6d70e453ca63e4874c9e4f172c0f8477b8f9e1dea792c46d08851e0e37887968da71b4c3b6477f8f3e1e0a368c6d10efd3c8e3c1879f0e593c862988f1f867a068278ec33b1e293ba62988ee89e371c7c3e286f28d671a7c3594f19844609ba777c0850bde3c52175c2eb1ddd3c5e0e281c706513c56111824c9dff0d2477f4f138e821bc63e586f09e2303940d9471d8f961c72787c38f07221492786c47f09913c2e1c685c300be0f0a784c33112d93c1e111833f06513c161a0810d1dcd3c0e0d0819d06820492780c26306060b3277fc28305993bf608a817c8f471f641b787478dae1d1a38bc6d70e2d1b0636087a30ad13bee3dc87d48e271ee4389470d8f9e1c3277cc0df003d06d60c581b49def121c25a4ef58e7e3bce3e786fa9de31f5c381c79f0e051f363e787cc9ddf0ce41bb4eed86e63bae3e687cf0e7d3ba60c480ab0686068236ac6d50ded067e0c4810f033d3b9e0c4819e9dcb060419881969dc7060c1a681a89dc30b7c1bac34906e93b7e2f683230a49) (ReplayFast.packedGroup 6 0x444e0878fd4a2030d04880423f843e08fa35bc6170d6d444608784b28d6f0d9435b510f8a563c12886c7d30d55442e050819ca2130d841755107891e039a882c05903d9440e1ad86aca20304340cd50638b4a0772131c26320c6117a87fc35d05d53d1e0578f46a1eb43d413150fd85da0dea87dc2f5059143e602e81eca1ef16940ed50f58e061c52879c1e504bd43c623885291fb143be3868262a1db028479050eb8a6e155a118c30304620a6a218c413086143a627e855aa1cf14d42ac50e58a56438e29b90e188f6156286fc6c90ad143762fe90db8bee161286cc34f0d55435e171836ea1ab13bc84f50d388ce1512868c343013e066c07f810b00d23e5c85750cf876a134a7fac12b1fe9432e04d90caa19b13f484f50cb8122007a864c5150889431e20c8445088243162d183b0a187104c21650c1822a12d285fc7290dfd42f62d383aea17717140f750b98c2e0d94137805904e542c61a190b0a16f1f3435650b58916039a859c1f91cc542c62959058a15f027c0cd824d048e042c85550ad848e42ae2d281dea1530cec7eb50a7867641e2852c48709a9428e0f282caa143027c0cd509f88f6156a84ec41308bd426e08a82b2a1330bc41bf50978e261caa830c0d701b6091c0279060a12b17fc051824ca12702dc0d6509184aa0b22847cf4308bd1c2614181e50e121c4c130473b8d3619a4141873aa0d30d8c834508d8b8e0efa845cf23099542162099084a1131834356508781e6065a842c6ad0eda117a841c2b7063a0922840c53720cd41fe08d8ee6a0fb0bb41bf473d8e7a1f5a39bc7370fad41ee29a84e70aad1cee39d86aea0f30d741be507782620edc2655075876e19a423f84c4a0e714ac7c050718cd21aaa837c2830e6141b6199808920d703ec0c9506789de419a834c0c10f71419e2938556a0cb030413950638e2e1dc2830c03500e5417e3bf87d6a0bb16a40ed505b8836149282cc09f0341415e37886e8a0ab00fc0ec50538da61172828c59f03b5413e2958f1ea09b017c1e0504b8b3e00d40ee4ef980ae3be2824c05b1fd90e8624d83a0a08f16ac1fb8438894f01642534377867a0dda822c03b03b940ce2d59032a05f00fc81750438a7a06d2820c05d1eb540fe01f85a9055a077a81ec77d098940ee01e83aca07316ac02183b2a06f01f47b345eb8bd608b281ac0df054e0492819c043076110e601e8438a0631d943b9502f8b3e40b615381de9e9f01847a743ed8b7a0fb22f6c4170bd90fb61f682b88db31b64033502b80a601ca814c405006a3ee2813c7790f0d40962d481dea047142426b50218ad63d2280fc33f1e2940760518442a03704e4073501980a2059c039501780a63f1280ac59f03b940462d581dea01316ac0ee4ffd806a07627d1c2d502f13cb60868e5b868211262988ee68887110c28684488f3f17fc315425181be09447d144a784d61e7a251c4a70945349e2c590088f8f1f1c6934e3f8e161c2271cc5490e6a1e5a6d6c22b0b091f1e7fe87c6895f12bc1d947c78f8e36b220fc41f0e711f1e3e380531e5938ce1af837c8f8f349c7fe87c68dc3163c03a802b04720234370839e8f8f36bc3e38e2d00aa38ca3e3c7c7202236bc71c805508a2396c79782010b8638fa809c2011ca540461fa8dac8b1316243ad500f8de23b92806c30f0341402e2c485d0a0131d4c3e550078f521742802c5c31e5d400e1b390018a7e06d2719c4511e5e170c7194e5b88a23cbc2e18e5a9fff042407347cb80561f2a7fec44f1b5d0e862c983a09f7704c409689b49f0b00dc2ce83ae9f030cf47734f4186be06ba722c28501cd1e963d28e451c56080471b4eff8a620672542c49b15093b7e2968e518966146c22047c79a4e393c3e38dae9c9f01541e04e4d8a7e06da724c41901052f365e48bcd0a4938e67288e2d040238e23e2c7c51ca20f5c7244e318b860f123e7c23305221b1a3e5c4271f0918ee34c863b0d2d1f1e2278dac8f8b0f441e58e4c8f87023c00f47b98a7206d23d6c52b03391e963d28e3d03fa38c23d2c205042e38a23cfc5c51e751e7672783cb1c951e4e2e583c48f23013c7a4478f83863d023c6c6a31dbd10e61c584388f170e147dd478988ce3e020cbc181032d06ae0c181aa839f06e40e74199830206620c9c181032506560c08194873b0e0c1ce43a387060e8a3a4c2d71dfd06b60c181ac8353060c0d441a78306069a1dcc38507711abe34d86ae8d571a6c35546a98d361aa2356c69b0d591cbe3a4872e8e0b1d2438246f98e921be2376c7490dd91cde3cf87368edf1e7c3ce47678f3e1dba39ec79f0ecd1b3639e86cc8e331cf438c46dd8e7a1b72364c7930d911b8e3c986e28ecb1ee43b2475d8f721d7238fc7c50e3d178e3e585e28e6b1f2c39a46c78f961b1a3b0c7cb0ec11ce63e787388e4b1f3c39242218f86088235fc7c70d7d178e3d685e28ad31e942b445078f22141a3c3c78b0a0d1dce3c685068e731e1c28347378f1e141a39ac7890a0d12163b9848486131ce418447338e6a0c22384c73706111b1e399830884431c2411040018d8e000235fc6bf00011b2636480008d9b1b340004fd583123f527dac4df1f690ae61c682b883e7070c0f94fa583823e923e4c6a10f913d9e1c78f668d8b0e2c362443b871610ea7aec38b1eb9039e0c680e68c831a84320422d838a)) (q (ReplayFast.packedGroup 6 0x62449b806d11b603cc07a89d90cb227d21d1c189126e0c44288831f0a3e0adc25c89d901f627d20bfcaaf006e00d4019883f15e20834583817f0d0e2c120bfcaeb15e22bf41888511063e147c58982b70972164203ccaed0042097403c827f074605fc10c8b31085209ac0ff8bf282ff08640bf8c5b00860fb61058bd082ff0f3c0bf43a38746086463943a38b8611e47a4427f80c6036a0e7c5110a46111c13f89f880f301e40318abd047209741888323049a148c0c685110a3e063c7a9803f0b3e111c10a81cf228a12e40ff8be116862ffc215849b13e909fe311914a839f07fc5ee407980f200820bfc42b0dc101e62dc8f5a80430974004800b06220c8c12685230a320c64288831f0a3e1e340e7826f04fe082c10c821502fe00845ea8ca300f2311a0bfc31f0a3e2bc45838afb00f3167c2df8f3d09850086288852304ba146428f878d06460c640e7826f04fe082c10c8215088a111c13980210012002c188824d092e2e9c03c842b22960fb462640798b7e01e47938c4c80f308e40c5898d031224dc0bf858f1fa21ecc3da86e31e961c641d1839f00f20f247a48aac892f125c62d858f1fa210ac1e785b58f663d2c1cf44978b6a0e1411c85df0b7e125c5e28c370b3e163c7e8842b0b0a1ebc41e86330d81125e2df831f0a3e3fe479e84970b3e130e2c291450c81125e28c83b50a3e13745e38b5f17ae10ac26189f6888b0024005831f0a3e010c5e88497178909fe1918319039e09bc28885190a46147c3c6825d0012002c18f85f304fe0e4c222820d04122b6456284978b7e167479e85850d12190213fc5f3155e08e455583110646093412e8319039e09cc5d880210a4605fc0c485110316111c564858f1fa210ac3d987b5126e26343718f4b0e320e8c03cc0af04a6023413f8079069a0cc40d586fd0de21cd424b81968be70c8c12e8319039e09cc5d8806f019a18ac3838b9b089a2e522c8c49b052e276a222c445008600dc55d4445959200d45e341cf888a2de40e78445157a082c1068f3b0b7e2b620e7caed0a22148c12e8037088e0c44191824d088a2ec441f8037039e2f1c21589cb04ae20645df41cf806e08340fa81cf0856316c41c8be0839f07d42c880330bbe00840c489370be61ed4367806d1032073c46d80f3168527ee0638b36888b11145d848398b7e3cea222c5110a46063c0c68f53088e097401a8311064609342228aaf03fe2bcc79d85bf04322c1a222c18f031608e4222842b1396206406382589033272c28c83191e76172435c860d13f5111656481ff17c23cec2df821918b509761888323049a317c2228311064609340c68319031e0974573883f103209bc0e1884b003d206641f818d031e20e440c8ca904ae2fdc0e1801f0af23cea40cc839031e062c063818d031e09640e1801f0716206241fc83f228e2c2a573c25d088a0c44191824d0a46063418c8511031e111c1c5801f038609bc2148259107220fc5738b0a907f08d411c8bd284b320fc12c825517f520fe29185190a22147c58d8257166d10a60c7818b018d0976222831106460934291818d063214440c7818b184a2bdc6158bc3085208ec223838b003e070c1378bd9107209740638b1e888b0c44191824d0a460634288818f164e309457b8c8b178610a422284470716007c0e18bd903f6188c6104429978608ec0c6818f107e10a42158c19181e0e2c00f81c30ae62f641d783fb03f22b02645c3110646093462f4ae795e62b9c5788255046e20e262fc18d031e453a593cc8b06220c8c126818d031e2c9c11b8239229e2bc2593cc8b06220c8c1268c5f0a460634288818f193e111c593883f2296033455e914f83ba07042b8801ea29b0d341b8483f831a063c41f8841003d452e8a58429084a2bf28a5cb030856314a593c323031a0c640c7818b04da20e440c801f102e2c9c41f48198316210440c8b27816e2c9c2158ae6993f0c44191824d18be06340c78f53193e45242008abda29607d41058abca2972efc0ff8abaa29345241068201177d45265e881f517e5327e1888323049a063c0c6838b003e15cc62f85230a220ebc2228c9f041a07d43118bf2993f063c0c68f5316f1322e1888323049a317c0c6818f17ee322c00f81c1193d322e1888323049a317c5fb8c8b193f07d45e94c8b8ae2077262fc523031a14440c781c3003e0e2c2b8844722922c2c62f81dd17a5317e1c58c5f046a21042138c8b041a188c64f51498a22148c1c58447229208dc420914b229a0834583514d8a22148c1c58447046e21048a58afd084a188c581514b871610ac2148c53041a188c62d51498ae20e2c8a48239108210ac0ee8bc6a29307745784839831a063c41c8837003d451e11b8af0a28b0aa40ed5143811206628a0c6151e9144fe2fa85fb0b0944f62d185a1096144ee1a482c906e244e63948742a26f14bc040807b0a4a0c4c0d051358282050c00f51338d36060439a513187160e3c21f512f882210242de8f2ea25b14f409e81b0a2571174894c6d30f01449e29e813d036544963c18548a2471e0c2a546d78dae06aa890c1ab22231bec2a44ec589ca444267fcec519fe0f3c7684ce987960f64674511f810a02bc06b511d89ce427a88dc47f0941446681b8524a22f13bc2ad423f865e09e411f511586ca09d6338853b0d6909c613a831704e1) (ReplayFast.packedGroup 6 0x2cc46398459089e328c3108c86848b021c0108633041e03bc0118059182a2c7c22c844f1856188460c420f841e30841098bc2841f08641f6402180422ada043c61f00422adc12280871856085462340878042083c0778ab7048a008c1d18061010e016422c831e810f021c60a431f9646085458f42458d06083c077802300422adc1228c33042a07fc6258c03088a16fc214431985de0522122c245063214642dc86b9041e166407780230006077c0108ab70b7e0e8c154902f0b721d34191831904de16f4288851f0d1a175c17684b5218a1e3436786a70a45091610780ef0046000c80a859903be004c0e0831f0a3e1014154824488530c8c18c805904e607ba202c599041e03bc011800303be004c0108ab703820c8c18c831f0a3e0e8c02c81ef04e617942c286510c810e8e1d184c317b10e8e0ff82031811091632090da81df00ec077420f8042083c5608abb00420824562868d15a9083e1078bc30db21a345e7420f841e082c604868d1839063e365864c81df169412281dc804303bc5be805300422e0c011818f085103be0108b8703fa2e0a010c02102e62e82010c0210746013c029805500a22d845b18b1516ce080407743a3804206340c5814516b1063e12286da81df2dbc222845916e5008601080030062008a046c121056d00863d986c30dc21ecc361812b0a32147c0398021019202342c883f5080a13545f787c703ea3072046c3a302560c8c0c685190632147c0c781c31e7a3cec00f8273071a13743e3808d041a187c07746e18256146428f804f00a601542c884450d0613743e387b503ea2fac3708b1a8f6b30643708b1e8b234524610859117b11ece36185a503ba0914011806b06460c4483046c3819e008c02986250d851ebe34682b28f2313cc207478d986a07fc603474d985607fc5fd47199dea0dc2371c74106d91b86228844f18f503be59880ef190d1b0e5c18ba704022df2319c63317b208645f9463383fe081c6104523944a29b413d81e517b1130e10a8bdc888b004400985b90f5d0e76211873884b31e542a3417f8ce2134a012c5a3006e0fec2224023804605fc01a802504b22e0a0bfc025170608041d18f5b16f900965d3817f004300940f8802084b308345bc40ef889e31ca010cb9b004600940e1818d031e008401a801f071a130a010cb83004600941ce82590a4614440e186e1088200841918311048e18cc07785cb00de3d22077c5230a22110436180ef084e01bc4f783cb07ae31ca077c0ef189918ce0c6818f003e15c42bf860084b308bc36d82590c651b6e01a8c5e84b31b6c79382588db70ed43618235089a2f52319cb03046a36ba1cec323063200942df80231e7609cc1ce84c397362e542268bb088532de41048b86873b0fd43c84025873a009212cc5230a32144428f8aff046a2f32012c0251706008412c8b8308520c64191826d09860c44012824700460624319857b106e200411a8089179221447f98f868c672e0c261802500461b8436d83c92292148c28c85110a3e1c1c31946e1831a063c1c58037003d1b6e5c184290646130c1888025048e008c29185190a22147c22091490db60fd4319c63317c91b6e8a485230a32144428f87070f1a18ce0fa8bcc885300942148b8289870e745cd844f163110a657981f515e10e76191802500422e0c18c8429073a09ba12cc259073b187c8a440259736063c0c68f530a46144422081c1004600d400f802517062bb40c7818d038200d400f8f53171a109c1e5888516fa08045d38405174100961c68b9480470c8c18c818f03161c643d9839d18ce1b6c646802304de031c22c8b2c80471c641ce8ad10f66319c0128b830c66008c023818d031e082c10a8daf187e3d4c8178ff91e7a314c5a68b6919260f3c26146c38d862bfa012c18d031e00947a986e0873b0e743d98acd0db6113456f46db9706008431987190f66187c01146c3889a2c3a1cecb830e3218cc3d98023073a07fc7e28be4873b1c645c186330f66008c0108fc5089a113c30f85230646146418c85110a3e063c0c5826f13f503be2268c62810f085461d40238a4606340c48511031e062c5838ad9190e31cc01183d3070a011c3da874d046a2f440e08f530882102c62d896911062214043801f007e2d4c07786db00ce05440a986e281df3ca436180ef07391d365838ad9190e31cc3da804707a6008c291818d031214440c7820b17a207047a984410816316c4b489ef110a007c01f81d116a6292407980fb00ce1d341ce47b5831a063c2138c5b1ea60fb23d9c633174e177438347af8b320c7c28f85e50b0a1a2434186408f1b2fac5f08bbf084e08d44f747198c6605fc5d346e39f6e2dba370c023004e2bf236cc20b042a2f12367cc6d079e315a012c02500462bc21dccf8b097a0ee2319cb8304322ada1dcc047077117ce2f28f948b2307ec5e144c38f16054c36c449783a2091a1fbc5a307ee111621b83ae874706340c78fce811b023460a425d8d4e2a220e7c5750c0105fe3128020811b30642278b1e80432e0c5d58021174101e603a808c80430c44191824d04ba008403c8ab702fe00dc5c685110a4600dc2238033006a08e421583a31682073c5a6806f13de07d41e58b43169217148a08f3a839f10ac2888523088e100c7f689ef16920f340e78b52874700dc01a80330746))) (q (q (ReplayFast.packedGroup 6 0x6a23dac35b0f6941fe1ad81aa9e630ea408e8f30888f14b4223851b097141c61db8dfca0c313fc20850599e8e00d4157505785c235ba822c513036d40262cf859b0569400630180af04e1138627084871fef0e947984ff3876e3a4a7f8c1d705692fae5f586ac9fd307140e1826e9fbb42fc1644f47855e3d1c0ee4c0389fe300a7e7c6690d5d3f2e24384e10a5a0e942584fb788c618aa7d2c1f100ba09b27c3c52d1cc50b4e0f182d296471a845914f85807200ec15a41f184e607c41364f518a5a3d422f5ccc1196607ec658407f80fe17aa7b4c3951d213d8e19783729ec31bfc7afc6eb02b5046e32c852f02353d4e7a39045055d3d1e15785a905653d1620982629e231d843bb842f0a06127208dc11b1cc53c1e15885a516d13c0637f86eb02ad3bde3eb86ae9d8b11b43134e6389c63bda726c53d036d38f6372877b08be140c2644de789fe177434c4dad8a5a10fa6bdc3571de606aa36ac6d50fad0bae1af82ea9a770844731437b86c20dea69bc6130d6517b630785ec9a6714242594cb78a3a143c2594203840632dc6df82071bcd343678983708db311fc36c4ce3a0ae057a664ccc91c7a42cc6714cc99992081c1098e2899ef0cc466bc0f5032d3346027805304d9333e6728e6b03f2390a664ccc903f63342656c3b3207200f41234c4b867e07446254ca9801600740904ca3801a07b2643cc870dfd0886246866d0ca22dba000c22100012f861ad8be12205327e686820d199d324e27684d8991b0f3467b4c8b99ae33941008d0c990f1bac0ae4c7b826235f2639c1b300ae06d2636c33f022e02940cd4ac78a2606ca292c21b158e085c56d421b9586302c10d8c228927124c2924c6786b62aac09a8be08407319c10282031981319e6e2821b1965318e2768c3698bf01440a54c5ba1763fa43594c5784e63fac1364c5380a63d6a373c7250dcd31361b18f06958317f45604c4b814a091a623c12d059930fe09581b29877000c0f64c379fd23cac0f6805d09b130d61a48c3385be0dc2615c1310cd20b3a612c1430361308612f830305911e3e29f83670f1d307618e82b6983314fc7bf8591036606d4301865f025602bc7804c158cbe20622fac4ed027a05e22f6c5f50bd9303e4fd82b49813196408a82b4980f170433c4c038bba103a5ffc2dd06d92fee2ff824a85fb3dfc30782fc97ef02140cc4bf383ca28e257dc6030cbe2bea5f7c03d09652fae57887d897cb3c9c26c4be19de206a25eec4ff02f52f660e38b5897af440c7a381aa97ab14248644b618bba2d825e9c13b1fed2f461db8dfa9687087c5a14bcf86ce02bc8004bcd8cae0ad25e4c13721692f1e09a836d1dea06a25d5c7250e1a079416e8baa978b13942438fb0978706341428f0696fb03145be4bbf9ae635d42268d7a9763079469d91051cbd08fe11f870b0de92eae851830304bd2e9e31a818e849f0cfc2fe81d3049d2e860828117003d2e6e222866f0c2e0d941118b40972b44d40d9478f8f1e01648004b8d9de63de25c3c1e505ba397a598c31d061e0c8c5984b83863a0c3c1584b7d8186007a5bcc101003d2dce0d98f1102952dbe1438640831f063c1d04b6985620acc01f81dc96cf0b746e54b63850e19447b24b6189fe1a525afc6711ebd2d66142801e96a7195c3484ad98a5a0e9456c84b0969b176c3184b499ef20d5c87a4b43a1de1bba5a0c26f165a09ca59bce091b5e07ec6e04b319e2e36b41944b2d80b23d6a593c5dd0c5d2c8e1438328963f0e2c1c68406959b2b3415b4b1b83a6092a58cc7191ef52c5677a836c962700f41d94b0f802a052a376c6ed0f092c2e65a8b051b792c1e2088ff1080d2c1602981ec96070c0c1304aff83a2092a57ec29f06512bee29f83670d7102ae19f85310156068c153824a95ef186c2c248398a5e20e2579c2270bd92b462798ad095e31d1c1b84aed869a06aa575c34301560932573c6190bd91e2e1a0878a95bf04d40d44ad98a3610fa56ac115096d2b461d284b6959b0c741274ac98e1a1cfa562c3411dcd2b0619f81d304460922308c6110c2a161255ec78d21a12aee34d8f62956f062489b4231866608c204bc005012d2abe2438ec48863119c218469d866a421a242c3890909178e34e85e2844306f41104aad866e450a555c35520e10e8601683a094db0d0c82c478b8a5e41fa026c04d0f151ee61af87b8944b0cf40cf43ed8b4e0fb24fdc043201127de2008f848f2701843c949ef80863e92441c35f224d21467f29142907f0dc47899142907b3d347e6824690733b9c0d0807b1e6920661ad86aa900314a423885528f6b3bcc3e681a905821aaa3d9c6bb0a911e3604f91008e9b028488946e1825a3b8a36dc6171efd1b667b481a88d9f0b741ba46cb8682067a361c12f035119362a486339ec21aaa2c8c53f06ce1ad2291c4130a0d147e32c90c08a333dbc2a54511862e0c2c2ff824c898719c434944af8a620682222c3650c2e1aca21bc6b50d620d1c301908f035510a63378fca85fb0d9c29f8f7f0d6a184c7e542d186ce3932167c2d105fa0b3a0d3cf45034d07ce0f981b2880b11fc89584c687db010425743a388023f7218fc05101be05840a542459a6634dc0fc8cac841f015c0634087886e3d32011cbab0043021c0108633041e03bc0118061010e008410780ef004618cc02c82450432) (ReplayFast.packedGroup 6 0x346286cc6bb21b11efe17687bea4970cf40cd52498bd6084c1038da69def0d647bc860d0e063bda923c6bb248b1ecc7b79144a48703d41348cd6a48311d42ff862ca47f0d347b9523d86c21ad291dc53906be06ca91cc12d1ef60b6c7b050d18552434291bc4b7090e12ec2588509214912ee0288033097548d63408e169fa307dc73545b5885600ac2da8fd0a4670d9c0d9523184fa0db2917c3951bbd463e19e918ea45b146c28684b0a457144c2a952298a5a12c2860c00f2181489e3c18546851f0d7c1475225825a0d4c57e52238d3a1d5c361522186ca1aca90fc1cb1b5d48762de83bea43702dc8475219866a065a0d6c35b035948560ec81db000615ac7ad40978312025a857c331242942261a981aa9793040c5e44ae784562b9a248c35921110c8e144849086230c8c01185ef06220932384c3510e111cee1aa873a84a30d0c857405780ae0942428c33710a134361988d0ca3bb33348ee50b7a16e152290bc3370331485619b89ea878b13fc27683c498130bbc6045213801a000c0564d0d9a1a066280dc101203548467478cdf079e3a4a907c4ab1b5948361a686c29f1b0d347c6520b8f2e152a904d1110a95481e2e58584875f00f41d74b13887a2c4a7fdcffb09a516b632b85aca3df2b341d645ad83a616b28f6d1ed23dd48161988f72a3df33c48f78d04a40715ac1e252018a36143425a51ff866e065a8dad1b50fad42de85b8794a3fb04340be51f1838247c28fdc4f5081d47e627f840e854733241518c23158647de1038bda8a4b0d3c55d421b8a4a086a142c007050a04247a34fff89163ffa6eaccb51baa081c6de4653850e194a41fc337107d14962928215043231125d0cba11dcd47d604291f3866206628f6d1ed1d920f3c76a51f1838a09228f7c3cd19f147b61ea83db1d7d47ae8198442a037123c80d51e99e9a0eac36285a70569166e2cd859f0561479e09584d4a3bf477c1d651e5865e26428f1cef51ec52b360218acca3c30cdc13e8850a3bf0d0408b803d0335477671d8e6103f2338266ac34117b20acc15881c1174133368ee8cd503ea33328eec20b03fe38ba8edc12b15f907ce2e4855d03e547661d780090b09432686480aca3af027400f4fff850a3ffa80dc2852035073e2b581ce8f930c7418790588ca7194c3e451d593f612cc15684b0a3a71ddc24e51d186161ae28e7cadf14f92de601c8b78a39b02b406d51cb8de22ab28e4c27b1991420e19f9082a38f168c1d54b138b462c4a8e2c03316f201ca15bc033056d470e198832f1279444637d81a895fb44440d442a385462bf28e0d1c1238607ec1098cd4a38733341038e2ea383394c68281f91cf12b3619f803d00822b328dfc31d061e0ada8dec1f71b5146ee1978846a3730d040c48b599e2e2d6419451b780aa03628dac76f0a9512be05084aea3673a748d8cd1f047638ea8d7c34d0dad0b2e1a482caa35b1c640d551ab86ae4482851c351214546a628580e6930b09ec13e8984a34f365467081531abd2c3e0068b0ea34b14bc53651a3a28e46863ab8adea1df193c8774f13955a3c4c7b1519f83ca362a8cec3570d85466e13b919aa157093401f90aaa337087c130519393f643dc7d78442a2fb13dc089817ca1eb0a0c07990f5232607e48be519981f644ac8a350f585060cd40798f7b21ea0a628c9c35b025a464a8cbc2d506fd465639482caa3273f747bd5191850645c282acfaf20aa066a8bac35322e92abe2978aaea31f14bc0d0518d85160ca28c5c2d714c9462629784b29ad302946acc10b033535561b38275029518fe6ac8d6903f63552145c0e30c7e0a2a85fc2831f9f0d4c85f4f9b86aa19a47e78f9b214541ae19a906aa13707b4582805d02e9029e298810b014d1e8e3d18aaa972b196484d428f8a7a2e5211ec181051e08f40c9518781f6354a8c2c2071cd5460e1aa8fcea30314f47de517f801e04928bec355025a3c0678081a8a2f7072c6d44f1b85063c6a14ec32d053945e601f8246814f029c0ce51778cda19cc86e463d8b8e18f22b6c56b0ad945d637f8729188d45ce37e9171843e0ccc3634e33867a38ca575c5ff15d5311e14182db188d44e61418349228a44e4165516f85ae2c5278dc3351e36451a8acc67122b145b616d82cca2d70214123516986a241ba8b3c33501e644ac34e516586b62c6214dc28305352fae1a78bea89231244320516386aa3f3c33481311f3944ee141913aa2c312dc299513b85ae44ea5ebcef30f9a2f5a8afc2db053145763789146a2b7000c1d9456d8ada187278dc0fb1e3545662718fbca2af0d7c7afc33b06f938fe33487488e17197c3a44293825e056a148c5bd0b0908f614982911c7e08f2147c333051d0c0e38f873284d33d7c379407f84d201fa147c6ef0dea1cc43858303051e08f28aac3550cd23e74555515381da03e4366514f8b4a453a01dc2490076167c0ef51518c9e1f228a7c03503bd3fde7fb851b1ef92cb62df8b2ca297428c8a4d13906d9451e19a80fb032d45161a4837097af0d6c5eb4adf86a62b7a8a1c4871f6545062dd8678a26f1bc40cb501180864042895c6f30e3e0a6285fc135059a42fc0d450f58e3e1bfa78dcf1b053943be32a8584a1b7093412490d180764092864c03b00720aba57bc61915ed43060018120a16b3e0c7a350b3856600fc158508786b6)) (q (ReplayFast.packedGroup 6 0x1804588842700ce329436ec5b31a4d019e35080470ba64372023c5dd1109009e2268ab3004a163c2128acb15c2011c013839f0eaa3ca436e87a915ae30b410a81ff00ce31245fe902f1ff22d5c0a98b7495af32942d9900a959717bc22681610c560c94189904b089e2ce4064824c956b0a345d34ab382c2315456b8c5d156a318430f8ab2956b058462a8ab3156a17bc56b8c5d0b3e1a8c19286a1062607042dc85850016077412684a717c6304c0ff80c915952ad60b08ab518a92b5e0b08c55089a113c6328b29094e0ee255ac44f16512ace2268c648f6f1a1c64247518d461a840e087508f5f177420347a7889e2cd23a9c44f15d11d462cf87ae8b6f177458f42a9855232dc32e459395ba086461345878b0e2f7c10b8bda8b0f08141008c0a899b11e403943b997c60804609416182c230e45c48217170905860b08bb70d0a2d9464c85b3193211e456b8c59004a143c28e8035070212c464e83b916a23f6c153816d22fd0ee62c5875282c32d941da8b6d0772133464c8161081913361dc8b6d0b6e2d94012868b08061d442668adb15c6162c2e887a90f4e3ca47c59047009a2acc55a8b7102e240d424a87b6899b2db41dc87510b6e2d9401284cd16e205c42c38ba9167e1ea43d38f291f163f1c0268495206a2d72266cb6d07721d443458b65004a2d1c6538b550b2618d42664b478d1616dc2c58b3f0f523ca40128219168e0e846174b4784322d1a3a8c40316ca3174565821918250ee65b68ba517221a2c5b28c4302d60ee424a90350ea22ed259fc0250ba11d4624d8b3e87731d442c58b65188605ac602868b0b6e0094287851d0f6e2dc425c83b915c62acc3a9c75307410ee67e38fc307721d2a3dbc0250ad641043db8ae3040e30023dbc58b0c6a17443d487bb0c911d465b28c4302d630143458ca715b6164c31a8c6b0ea21edc63886489f8711ec2804c71892a126c81a8b5498d7164c01283a11f8e2d5424a903498872ea401285b70b1617443d38f8b009a2d723adc75b00992e965b28c9916da058456bcad70432307a5b6cb6d174916d62da8b0896db2db461c445388a61ce261ccb6517512db65b6858b0b6e2d9401285d10f4e3e2c026821b180a2d725b6cb6518ba30e410b8c1282c300d462c858b0b6e0094287851d070212c464e85d10f521e9c7948f8b208e01345a88b6d054e0582602c03508063ee25b8c03f20592d962ee85d30b3e009435186a1038222342c24ab9864a0c4c5b247af8bae1612266c3a109363f22012cb71004a40441e490330f5e3f0c5d24025804a13345cc8ab9079e2e42290c5210a1e1104077843e8f5f0c4c28783210a3a19643d784b496e32ea4266802517320f5455c4b65819e0932012cc43009e133401280130d461a840e0926724a22dc46358b2b18ee167c5b2858496e3310c266802524ce494400986a30d4207048e2859f0ba616125b2c5b908a231f2592c44d1671009626683250626033c5cc8b25079a2e444fd802504990fde1fb89fa964b1334621804f00a601445cc80130d461a840e08c0516e22d942cf85850b7616e4592868d16d930165cc86a30d4207046028bf5163a167c2c285b908b22ff2602c6a30d4207046028b330b3e16142dd82c7167530165cc86a30d4207045d4859f0b0a16e422c8bb2964b2c945ba8459162d2c966028b1d03fa2c92602cc7117be0b046024c7188b207f46244c43806a13341e48325062601cc621838b0ae207740ef8c71019e0934810924f0c4a3262810c3c900e60c4c19090210d0e2ea4929838b172131c61e48313064231c492890210d0e31dc8e2cc5d07963222621c3c9006a01cc192852106260c8462191c524d249b49329010a4d3148419283c9006a310c8e2801500e613341898321038231c40b7817324d2432c7a981d8a4d300d41e48073099a14841928c43238a31c40b98083017644149348b9107962e62934cc1b188207f45f651c5819e03340414c43806a0f24039832506360c8428e81c1003e49a493680cf019a49ac8e280e702ce07c484d8c1f188607f45f8526d879200d403984cd0a1e147463890110a3e40ca638cc5918e20f2c642526b864a0c4c0ec81df0b4a0932934cfb902de039a266c4cd1722499e1e4925f864a0c4c92f526589524082930c291064a0c4c62e925f93f642547a6525b852207042d5920715cb2fd40ff8c228c7b481c55f829124c22b6a266c38d0d46148419385170a1e070492d83db099a481c31e925f00be015455a8abf058e2b9292fd25b07b60704266920707920f5c92f9263957e49861008ac2a4bf07041c69207064a1484190851d006a077492f8fb902de039c00f90cb0106033460d820117d9497e60f820117e140860b781730565133692d83db0792408402f806100aa2ad455f8ad7058e1334572525d871a0c9429083130382033c0398083049a007c80d81d8a4b70a445d45259864a1484190851d019a033c041801f238a039c7dc8c98852307042cf8290899b1a8434f85c70999481e35186a1071a481a92bca7f0c1a286281ac03f2069411e1e683a087ef010c1928313208e0fdc12642918d461a841c68290899b133433c52558ce6134a929c3cd1731494692883d107ae3142928cc6b079a3152927cc71079a316221cc439049905860b08fa0a49b1a8c35081c1071616ac2c24d19846e) (ReplayFast.packedGroup 6 0x40444fd804306260c842318047004e01841ff84a909563d34159817300e6013c05180d680c30184012924d00ce03bc2e4858681df019c01380610b9e09740124067804e011c01285ab0a1e14741c0816e804f009481c85ab008e3e4401389fb0bfe326a030c047004e00942d589fb0a1e1474077840107fe3284030838116e212d42ff903880c3011c01280ef0802308c0338c770b560e2c35186a1188a07f45fa8f9500c103be92f802480cf00941c983eb24c1011e012804700ce03bc92d8025249a31dc2df8c1703fe2fa2077c067008e1624012901100ce07042d592070b9e0582033c025008e16ac0e0863d159d011e23186a3004a0e2c35085ab008e3e5492685bf0c5d011e012924d008e0ed4013846313f6019c2dc8ca10bfe03bc7a64067804e00944fd844d195632942ee85ff1e99011e2e7802520220584931402788c6009492685ef004e0a440338047159e009c148806715b62b0c154802700ce00942d5838b0d461a847ca82a280cf0a4401289fb0bde0c94189824d249a0c9c0c785c500ce31dc60b820117d1019e0c7802513f617bc1928313049a032492685c50522113c033418f804a27ec2f78325062609340c780c90771063e01289fb0bde0c94189824d064e063c63e4327804a27ec1f58326831f17bc01289fb064a0c4c126802507de0fac0c743ef804a27ec193c0a31e990a4601289fb0bde0c94189824d004e493414885b9064e028c4fb43b9889e2c92193cacf05471134570425d9eae4042102c6d5092105be5b884b482c3018c19283270636086c10c82a281df1e4481c4061889a3292013c5ef08c6009492680270522011e2e1862a804f009c5d9844d1731009e012924d0b8a16e4013402582c2118c01280630ac20a4402385cb00c23cdc79784e90821011e01285610522009e2d98ae4804b05842318521004e00941928313038205bc2cf829118a22b3c82580ef18f20934212804718fa063e064818e808f1a8c35085b9008e1612077c027052231442cf816108c6148401286a30d421a7c0e080ef0c3e2c0463e84271906011c2c285bb0baa0974640416f82de15820c7c451165505be0e0816f031e081456e85a5240e498a154c201157d08161028baf071a1a8c35081c10b4a481c2c285c3185a08045fe42058382081463085a5240e0ee2102c0250b6205842c585d10f523ca43e581c1040a03bc2d292071595081658680c908a22cd20c7c16f071a05842318521004a1a8c19286a1063607046508c5d15b603bc2d28b09240e1614611842717ea170c652826f04ae287c1f98c9882df063c5d48b911e4e058421280350bde0e342318521004a1a8c35081c10c56170c2c285a9040a2fc460080550a1e14741f9816f168a12e4542420580aa08041028c0b183e0fcc0ddc17300e5063e1548ada82c3009c0128b9d02c217bc2c9818f037631dc62e8adb0b1e2e1406785b507dd06ee1488acf1572412a0c7c593173a058401380250d461a84287851d03821d446288c770706163c2cf8753205e063c5a584b918fe0e8424d874b037622742c241bb8b5e16e42dd85bf18fa32045f485df0c6a06ec3604753804e30f40138215182d1d462c98291184607fc7938bf485532b0c79382a887df0fbc7f78bb28b6708648fb45938b262e120c7c6a10b5240fc0c74593973a05842f785610b2600d402a83ef019a2ae492e920303b9164e2b0821904023c9c55f4561804e2e620b0c027004a15846288c790b4a305c3128c770b262b3c01a81df051a085c61e8381054e31fc0b08b4a8b27189463b85898432305a2b0c1c1071a0a442b08ca10b4a481c6118bf503fe2b6c01a805507de49640ef45618382158490385a51e6e0fbc2c94561970a0aa61008b80831f1a2c15441618b160e840c78f290ac2401a013c1611566009c2c48c890ea232442d9802501de169460d8219042e08045698c4117da00d43d58b7124d6325455a8b4e8b6705842c4862b004e058455985891912162c2d98025183608641008ad317da1eac2e28c9520821d6c5b547519836086410b8ad3070231022c4c02702c21edc0b080270b12187c6478459165e2cb401381611922162430f8c8f18362acc01283250636143c28e8bed04de095c0fe8c41205e2d3c25c849b144221543a8458982c218b401381610b3e009435183250d420c4c18d81c10b72161400590151836093464b858918820de41b585dd10dd16260138ab302c2143c28e902f21a22d3c25c8c9109362272013cab302c2148401286a30d42070401385890b3e16e42c2800b202a187c1928313049a1d4c21280468ea7309c3d384a717f207fc0648adc8b132acc3aa8425084e162465080ef161116260138ab30eaa109c56b858901de1d4a2c4c02715661d5421385888eab009c3aa8ab101de2c242278ad715d12ac63aa80271562308c584844f1666129c5fa81ff01922b6a558c0270eaa162656b844f0b66009459a80671642171410c8ab10f56410459d8b170b12013256bc4a715962b5c5ed821901922afa56bc207040203245614acb95f2080457a47558eaa058431847559566113c01380250b4a1b7461187551666129c5fa475595660584290850f0a3a07fc0fe8adb188a0e045b88ca709722d5424d8a9480cf2ccc59082011639009e55981610a42009435181c1089a009c65580ef0b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x227444683b708fe11a42a387951de61dec262865f0b221114290475b910a1d6c0bfc4ed02fd1d6e206875b0f5e163e1c6838b114622341db858f1bd92216412888495a714fc6aa9232910b1ebc00e8013110a052c56592331065221629f888500312b3e1db845a9597224c3fd84670032228c561c6fb241922163d788331126119c4428546864f0c9c44648858f2a3bcc430c7fb241a228a3cec3650f39201e13e8f628fd73dbc1b847cba3961e5a2dfc47900e203622ddc54707231e0c66b401990fe221423c85bb15860d84792801908560dfc00e800b07160e44176868b0d0a047c2df4019910a16ec1b08f2508f22b0c00c87eb0f96201c17687f110c12b0e27b842b213221ba2ddc5bb213221fa55fc60308b516ee44284790a8616ec3e5842b104a140255cc36704e91f2e23c837f10dd16ee44284790a8615e42b8801d0026002c3e5842b02fe21bc3f583610b760bb4792814b024e077c7ad8ccd234d1f2e34285010b221f2a442c87f213200642bc85710026002c44282ed1eb6077c55c868d166d2ae6005857103be15e40098f5b070201cc6668e96910b0dfc43f45bf8972142491e4047802616fa013c047004d21ce3ca88419de62b7a404c6fb1ef1201607b92388fe3151c3c1869c8df71bec2a347e3867a3f5a31fc38b072214b425c421b86ae488a00cc0190f5e202414685790ae20074009800b04362014234884110de054407982db023e3d6c0ef82f30bba18fa10dc7af10260d84231801d002611a413a909902961f8c34e80f30dde1bcc77986eb1f7e0e341c5821b0bba102c3f2c06305b6057a3f1c7af051a15c41c6801d00160e2c08f87eb0bba3ddc59381df080e17fc30b84f30fc61f943f881cb04ee461a431c6830c6121063f48469081a21ba404c80910fd209e0989242901321ac3f6c33906c243f200cc46310e60d842338469110a00643f68f251012209c4208a850566218a542c2e103960a0c8b3482786c2118c792880908d2221400c87ed22ae209c5428863156b1a74559c6ef15633bcc7bd4a8586c20cec87e40199e4a002c00c80711ebe4732439c46710e527de7bc8413016e119c84748558cb213dc56a4845813e3c523adc10f09ee1d6a2d8c38d072213b429e85b09087072c13e8e36904b09d41b387cb871a007400983910a7619c40a284dc8f7f09e43dbc21f016e2d223d7c38f071614c423a87ab814211023d3c5dd00e50c0e18182988f3b185c139474b86721d2a3adc38b072246223aac367224d1d4e298910a8ea31bc45fb474f879e33023a5c35f21f91b562ee8630884b0e347028425079a3872360c7970d431d84861463d885622322efc6830d69173e215855b08ee22322e5c20d03ea39e22dfcf5b1f1116ee009800b00e516d61af90428b6304f426a45af86ba3e4a2cfcddf06d637322abc5390a56155a2c5c363224d10ae2d78571001610ac0ef80130b160f2403985b105de167c2da80cd0c46405c2dd81fd1bc916ee73d84591a7116d61e4800b0026162c039842b0b3e15c40ef857905de16d41e58eb71eb607f473b45b58af2004c1c58ead1eb607f473a45b1871637c42d783cd1c2116be1c68dfc8b3f0e341c5859f0b623a522cfc58b071a0e2c74a85af019a188c69e84591d3d10ae1c68dfd0716167c21585b19d360f34748442b8b3e0e2c2d885af0b160e2c067862508ea092c68f8e9108563a722d8c59f0b1616c40678625236516c61c585af9d2e0f2c748459f8b3e16bc31285b08b5f0e2c70883cd1be1167e1c585af0b3e38422d7c5af0c4616c60098579071a0e2c2d883cb0f3a07d42dd45b18af2004c6d781f51eb639da2d7c58b0c5a033c12585790716167c2d780130b16033423a85b503ea16c42ddcf5b1ce916d672b84591a6916c60fa82090b6208dc2d9c2351a4916c61e485790026162c1c6838b10820edc1ca8845108648dc7ad86891cdd16be2c5838b0c563b247298edd019e11d411b824b1a4610ae21588408b3f0f341068e4a8b273f9c24f458f913a0e54449417f8a7605fa2c5c38d071616266f88dfd079e32fa206c38d0716177427f80710819161e2768fb28ac30d4c904455191461fec00e80131066051c0978d408a3b03d459e838d1a920604236851d1a961bbc22587388a4320cc7bc885c8a3b03d41c7838b19ae065419b80850e9e212a254c363036910e62268e1e87f314a4898425d87f2097470b4425871a381421283c900160f3c70b8cc5246a1a347138deb1f720b046bf4425871637e21fdc38d07160fec6f683d11be50fee1e583d71bfd0fe61c6838b1bf20f2c70243f787b632321f7c1bd037e1b1a1dcc3390f7d097612e8e0e87030e341c5832788f21eba0bfc38d072205fa190c6f30ef2127a159c33906f90aa61a783708547118c2db42958df2148a148c69f0a6e3c3a12ecbb90a9e15445de8f0e84373dec41242118a3636b207ec49b07420a5407e418f890e34cc852416f9b62374c1058cbe82c30cf483c4087889e34c2023c20d008d019e27b84b680c3149c2aa4047804e084474040279d72082474c4025808e009c6428061004a40440338659010d03be80886592065019e012804700ce16ac5b8850f0a3a12d4819808788da40e2033c02500c20fe41fd821a80c3009418985ab13f60c940438438808f011c0138b9c808f0fdc0124027804a) (ReplayFast.packedGroup 6 0x22360da888786160682440c05b078121fe22189ef1b5d21de23f84c688e714a4239855890df44442a3486b8bce01f420d400b80163be2147c00b051d218600591d890bb002c5d0484f80163352422c00b17b120e6005917c9067002c5ac4823801646e240fc00b16f11fee00590ee8fd3002c5e947e1801645da3e2c00b15ed1f0e0058b7c8f5f002c59842fd80160bf23d5c00b107110a600584288be7002c2f9476380164372308c00b0c211b7600591348227002c08945cf801644fa2dbc00b1e6916c600590ca8b2f002c55e40578016015a2c7c00b1f2d16160058584803f002c00f457f8a7619c435845798e8e15c616b91448a9f0b7c8b244b1a2e21d02215c2e50fc1109624384df0961065607a8194881b1f146d7438d8016024c8eb4375801602643e142a39baa0a8c66081ff1b890a8e10c8201196506e6171801984fa0dd2005c54f115a0064005402781d23b92009c4911de23de2005c00b004e13fc0dc87950a9e22b400988b30d760a8a013c027111906e6005840d071a002c009854f115a22cc3e690d90cbe3bcc2128ee30256324c1a781ab03061aec35680270d36221c26084571c7100be0dc8597005e437a212c4251065009e2a788ad001610ac2768026884b109400585b10a9e22b4013c027103e22cc2a487950f9a2aac45145518ef21d8a229c69b08fe15143ca87cd0ef61aac35484c505fe114a212c4250015153e3d5800a884b006442243f98a9a1e541c5c7cd09210e063d98f6f03bd0a8e151854a8553403c3cb425d81820d8c7994147865a0b941b840c98c1a42da011c36320c9007629e84a88017002c4568019004e207c212801c8027009c43f400b804e21fc00e842b0792139c277825d004643842a787af0d1a0e34009800b071601cc2cf855107b20f2c65d40238a52163a00ec01d004622b2023c5370d61008e2e784f911190076013838d07160064154888110de007423c85dd0816008c3068047109d008e011838d071638046fa8e0b1c32032436e8d14803b11e42db802710461fa4011838d003a004c0a38877025e2efa154c3f9111a0aa427483808553006415487951de61fec430883287f3006444688b30d760d3c23c90b70c1a2174023c0c1008d0aa600c8027103e15220efc3310551011e1fc8023008d009e0118291002615e40138f3b0ae2002c1bf82ed03be22344358f888ac3027c123429188f22c9a0bfc12d0ac1009e853857f0522118c01388ad08ea05fa44ec33719ad15fe8768291004615fc2b8860108f222341bf862910d71a3421548619166228c425c35b0d851e963d2884b041208340fa8e70909721ac0fb8d3a9027177434b46b397ae3bea24dc3610d6505ce0b9816709b10a461488023164d032606483f8808f011c70584591a550fe60118047089a113c6974291804e22b401185710026002c446842b213218bc3fd868d03ba01cc0328469071a0e2c9088daf041233aa0f0c3d107ba33b2013c47b004d011e011838d1bf634a42288e00804f008c2e7862f0d1a0dfa011c027115a173c27384f910960e3400e80130ff6223445180230a7220cc0a38aca8047009c45680230a561564013847b1159008e01388ad0b9e13f4023849b004e22b423883f90bfe204c85785290bde008c1488abf0b9e2b4c43f87fb113a20cc66b86ef1de6139c43040478936009c456847107f217fc00585710a5215e42bf85ef00460a4430e90790672078430f804695a713bc2e74acb825e0edc6b94abf804e22b42bf857920d21872449c025048d126e24d8027115a173c27384ef0b1d126e013849a910b38ac71b81ff199521ae72f81fb1d09212e0138845915a1eae27e85ce893722b427c85ce804f009c24d87aa804f4264013884b00322112425c7fb10261fc483e886a8f57009c3d545258d761492013c02708ce224a2dbc4e90b6d209658a920c8937006440f43fb9c8639741008e34871f448c34e417f9126204c42592271559009e23a882507f6006440f817f0bba18c42ff800b0ae207746d7884b0396009c176886a82ff221400c8825103e0fec009800b071e0e2c446842b102642643fd807300ca05fc2a38cef0c3e1a1c3cb8dad08863404378889d010a126c0ca48858032209440f88458afe15e40b0861c904b0fec3d5c0190c0622cc1aa8aba8953030425443fb87f63ddc234888c87f70fec23187ab1025207e45986bb10fd0fee30f83fa8a3b021406b43fb8a3a0fec446451d88c606442db84e909fe13cc45187fb113a32a423f851c8f570e3c1c587aa8fff021406a4313804a0c9418982488f5714c43d547e1a41a3bd48a647af87f60e341c58def1bf60f34704475ba44e451a212c38b084a37e233ec343108905fe1c6838b02fe33fc1e6863f87aa33ba31ec6810b2115461c6838b1bf637bc1e78cbc82ff0e341c58ebd07ee3b4200cc17f003a004c569875b0032204a193c44b0e6900660bf87fb0eb605fc412801919520c9a290ccd701ea338a193c89d01ea154200cc17f104a1d6c00e8013064e13cc00c888d0d1619f432c84690b22051c29084751596207c3ff87f10fc114866ba8de305823832193c38d071610ac19340198eb613cc446881302fe209400c84690a8e1e543cb86e50de23b94074863f1596228c4498833076e104c55f8f7e82ff10340bf84f70c7905fe0bf840d1146)) (q (ReplayFast.packedGroup 6 0x10e0168e1b0086129c6dc404380863724029802d1c3600d46ed82171c29010e0168e1b0402376a016c2151b92021c70a868d110e330c70a90291afa0f146a780dd008637dc01680591bd2055407e84a0878b08546e4902f1702376a02cce150792221c66180591b7200d421c8e0300aa16f41e280728873221c66180431bee0f2c7068623019a10e2443c21516f9016610a8058887310e46984215910e405c10a8cc2894f08346ed42159bd208546ed43a38432376a043cb751b7101665ba8dc88087376c70a80871a620e8c02784a71b72010c02c8e1b07fe085e10b8b7887470e8c66144a780b2083470d40878746330c25380531e4e021c7ad44a780b2386c1008dc88747016410c8e1a810f380c2e2843880b3376c02c8e030746330c7a784a680b301646988087170a3832043c059010d2e16311843988b2387a02cc439009e01646618b7d9b9207fc6ed4439887236e40218e1507fa376c7e28dc903fa07fc5be4b8183fa37a25beccc316f306ec6f444a783fe372221ccddb0872383410580cd198510e65ba8dc91bb6082c66183a3094e10e47014b7583ea376a443c68d1c2912863438e22886703ec250407d80fa10cc7b34759836206bc28488868743001c001814a809b01343ac83a0862306342d8831096e71aec4824b71a24a1a725b2d01108852d761988f7095e70cb45b2425186a22d72120c78d04a10096012824088570cb4215486b831631321fbc3d707ed1ae61b286b8864b0c5c1924435886a21aa2fcc5f915e52db61a88c18847b0cdc11e4b6b98e62dca5b2c2d722712d7613d8baa96b3471c8f7485d86822172597c32d2275147e27b851e96231e2c8ef4aeb85de2e523d7c353188d0c9619287ae8ceb14ec33a86b4915f0d8413a400b9f7e002c801481784462baa407cc0913f621523f5c7eb0a910ac65c68794823f028c5fd4021902e0084457833b038a0704123809f023e0cec84c82ed0561047e42c880f10ce070c004801b21321fdc08f80f303ca356a457c021109b21ec13d88588043213443d8817177a0082426c817038a07042b0884d0662203a426cb2f105e160442688ae8ac30d0c2b0484d83860704588883783fa082471a481783861e9c41d827b106e2cbc2c08817109a46ec16e8b11962245321fdc1c307f62d5473581fb1d4d2d560fa820d1cf92d460e181c1110a07d41058cd2962b0d348b78ade95d3190c574429d85ae0a0c14e4581838607142c0486185ae2142010c35d0041160e1a7858290bf0b6416e885e908f070c0e08d171a3607dc68e45838d763dca2c0c365162915ce0e381c1067e0aba26fd11d108d11de29a801100362ae40a284d709b2142c59244258b0215ec2b985830a4e109426f847710c1023615880090036071c0e084ef0d160232423c8471111223e61f815a908f227c5a8880f108e0cfc15f882f23420cc40e281c122d60662423cb51108e2d5429b880f0012005c5ac87f709fa200444780ad011234425acc15116a2211c5aa889f0022006c0a58b57826235b25aac279169e21625a8c2dd16a22224177857b0b0619e46f4889f0cd222ba5a8c57b0b0619e400d80110296227c45787f70cd231ea5a7c5370d6d2c4639f8ef30f9a2d22586cb111a262c3468782371a212d2e13c836c857f062c15f4b49a0fe40048814b4786e2343439f8745010a3bcc3b781ab0a9602bc5a2c46301a9154e13c885089bf14d426f8552965f070c0e28363165d2cfe3428590858f1aec45742bf8d3e0d9c78b42bd967e0af415f8d90857b0b1c15e8e5e967f3a2415e8d98967b070c0e08e431fa23a2a59dc27703ca072c7144b3984ee1c2259ac1cb04ee390a599c7d109211bde37b906c9663002400884cc965f03041364b2da02638ba1fdc1c303820fea595ccd903f2397a3d3c1c103863e24004801116561e9c6de8af903f20bc42ee807319691e9e0e18009002207d4104820b196636fc17887a6965707040e18f89001200446d38da903fe32c42ee909900e52c7e0e181c11b8e37640fa8db6913311d406d4021838a071c19d91f100420ca2444cb2b21aa006c8668009023e22644448ae3163d2cae86680090036427c27781250ea622264478867219a1fdc2b980090766226407b8d4d1a8e13e41ca888896533bac1b745eba49217ac6e281f91b652c9e3348fce964b154c2bd801108ee3d22590c66915ed2c7e3fb880f10ce451c3778ef31ef620ba58ec12f11652c5e17390f48dc71b1c3714b098a764562158c0090036071c0e082b1055e19640904af995f22c2258ac61704dd2c465868db5046a375a586c23b047236a2584c1c303822c066d58dbf03ea372a57cc1c3038246f46de4af7850645b257ac2d7217d2ba616b8f1a8d73185c35c45f384e617cc13647c384e63fa43e147198e3206a2572c8551e9a3022281c42f0a06127a571c53908e52b861a582791e252b765c686ee95b704bc57e4ad786c603040d740df81be3b9a3d5c27906dd002e05c800a8cef06d463987aa8ceb19dc33a858495ab1a6c225844d0e6a1f443544ad38d76051a326c6bb0c992b2e1db84c6957f14dc91e438b87161cfa55ec53b0d6122ce1a688ad9ec206a2451c3b71b411b6690d8f788c9b0d3c32642c18a5643aa121c12f0db10906120824306510af616082bd1cd10afe6cc82bf1b1500e603d80390015) (ReplayFast.packedGroup 6 0x207240dc69b0ab214e419085b107060e241c290e910361f7440ecf8101d2127c3ba87ef8ef619a426247dd8ffa1f740c187ee90371a6c3fdc1810cd219ea3f9c463223a20ac3fd87f2901714a423288908fe743a43f947df8c06197c3ef4803825602bc202480187120e1c34d87388b6316c444d908111611fbe09785e68fbf0e241c2838708b644a4262467b87120e1433d45b1864216c43ef85391c66419c40547df900216c41c483850fde20a43fe878b144a20743ef813106aa2c8479184c68fdf433423d88010fde04bc1ad855b09de15cc3c286d10cd21cbc3e986af1642183443283b910a51fbe88b87ee9003447486a88968b6316c484c83208b630c840c0869b223a435444b87ef0b6220a491d812b0bcd16c61ad85b10d851fee1ad85b78d3604b42db4551885e154424f47f7a2061fa6228907e86430c8443e47e7882e01322f3c389070a179a3f0c0b902421d4a3e2c113003e0ea425947a789de0182094c13515be04a42634047877e4234023477385aa3fd23b1cfb309aa19cc15c43218642427a371c34b069a206a36ec2790696184233dc4bb2079011e30980468cef3f045b58b0f1ecd19363fc88a10c9a20c233ad027093d0c8633a84fd09de20c4190847b0b9519d627e84e70ff22284326c57302524832308c33105ca3f9434e43219022226c3fc8383071203d41908cf68bcf12ec3be84c68b9f1ddc24f45cb8a7214ac2ac45bda06210ba2dbc18307120e1c2838705035116c637f86d10ae5168603881768b0b01c40bd4583a0a61dca2c0c0f5093d15ee2b987850e0a060c25d83010d8515ce1c48385025e131a2abc5cb1659137e1a7869b043e0cbc37144bb870e0e2439a4001837a08cc00044778baa104221cc5dd08da1042214c2bd201a020a212c0ff05790fee2ff8f1c87470cbc2c1438d818209c21bac6690c990c461888375117e03ec485437581e603dc4b5431192a223cc07a8a4a81fb16842f3804c8013002407e42fd80120c42163c0090ce9002e004800a8073002401c42bf801219da15ec00906e90abe004838c851f002414742a58012217214bc00910710916004881e842f00243fd420980121fa20fec0090fc107de00487c4838f002417e41c5801210a20e1c0090ec507060048610829f002436e41138012044a0a2c0090b9d048600485b6811b00242d840578012015a026c0090b09007e004801e804b00940ee402183f6365a00dc19b033a0c2c00bc5090365004630687b680131e9c0e181c10036002400888370386070472381f51ce5004600881c3038200243d2801b002e00843f385dd038e21b410b806503fa08246634021a19a004200bc1c303820dac5804011803621ec13e827b0042023442c400990f6013400d81c3038209f4010808d1112137c004847b10063e22004c009038a004400b869f06ca208a046c581058d0136426801b95f207dc02681c30022070400d8671011a09146648fdb02da13a417982ab0d1d0236338888909ce0bbc23b401b80362be4177814f11120b1a00dcaf9009a070c00881c1003633241fd8fdb1f520b1a00dcaf903ee023402681c30012004400d81c10d121a0c34685dd1fb6333c1638535100210940a2812109b214ac59241f7913e2be4046829711120c6402682ef05aa03a40fb882f163a1fda0fbc57b00223cbc0e181c1104204d46c18d8b1b2607ec0fb85dd1b2d0a5e57c81c303823e24122c08d009a070c00881c1002e17747ed8ccf058e20bc2c080c7048a02dc42c41f790da0edc43a41c7801200448668072811b01340e181c1011a2cf43d281c7058e3dfc1b382750bba188c0fb82dd042e12ec7e041f78af60044797887910da21d42348ff2838f013404681c303821e94004801b0a72071c83381210b7a155a0e3c43910f5023602681c30382071c0a78fc1058e222429c82ef011a14ac2ab85590d1a2cc4664408d91120a94177808d213d071e00d8011009a058c6aa80091eaa0bcc29e82ab029e0b1c27388010aae1094090414f909e0fea026c1c30022006c0e08871009a07dc16381c7061609d40a7814b0b220a5c0b3868319910a5e0e181c10f4a19ec15a885f1c6e0a5c6ae41c78b02004400d82bf028a053c2bf84ed038e217c6f28011002e031c0e181c102ce332431180d8838f071c0e082ef055d07de0268011003622240fb82ef028a052c273855709be21ea0fbc889009a070c008801b038e07043d282af056a15cc1a0868709be07dc40085390a6a053a0fbc009002e02b41d18846809b07040e18f89038601343468681057901360e181c11abe38ec7308d9503f207dc6708e83110a1a241e4840107ea3a847488e95009a1a0c751429783820ad4443829710cd221e0e18e6703ee3a1a442c009002201cc34482ef10ce0a5c58f487187f62cf4427c68d1d4920ee23780da90070b1c346855a8b7b0024008801711121a1c346884e894f0d0425744a19ef63bd477044399112443c26f4403865a2c521e2c2e323c108fe044823f15590e8e41d8803011221c2163c8a9058e21ea10bc1c3038222145a88b2a81fb1fec07e421593f600fc25b40fd8a5e16dc73140879e4e3fea02cc62f0bca18c2021c0dd00921afa016c02d1c36376c10c8201198637240218feb1c3e016470183f31c290166021844d1c1a100c70a4043805a386c02183a31985))) (q (q (ReplayFast.packedGroup 6 0xbfe1c182ff11410e1623485468707005c0c08385070e2ae42c88f7f0db6071c33786030f1e17641fe838309761dac2bd438387060e146278c750b562f9c0fd8bca87fb3cbc1e3805b05a10c1e1a483210d76158c19086bb060e193426d889b11421fe4267886905de10044188f7f038e180c32b83fd08d2379c44544cf802e451c07d86f30ef2133a326c3210d7622c419086bb060e005c19888a10ff20b742fc88690506193432f8af510621b6c42d827b229519362c882fe8bf313dc1778855181219642d586931bce0714572860f0bf227ea183c56311620b7c0a8801703020e241c288a10c9a164432f84c50cf604c43c283070e5e0b322b1c563116119b6339866d0099192e23a80d68beb0d2443045f18686027c0d145e788de3fda2e8c53d029e06da2dbc3a5087115961d2846f245a1102005c367001508ee0cf9113061a0c2c04c808f04750fae3a980a10a62029c07f83ea87ff043480d9101057a04fc0348176807300e489683f5821603fc24a43e78a7a121c2978189036206d4446814f06363f8a15fc7e90d590a3e1a190a0807304f4893912d00360c5418580bd1dce46a415e4017802e228440885d10aca1a6c01c88310aca0d6c1fa85b70ff100e61c183850a7a0d7c14782bf0b6a06cc074889b00720ffc7908b8b173e0f9c5c945d187ea1594190887d0ff21aec16f82f88b2711d406a44cf87060e2424f43f587ea426443e43f58aca0c8435d869b1022005c45084cf07ea0be441882d50be9133e35d80e9021e226c1c183890b261522147c53d07060e142da835f249601ec0d9828f007a37c42678dec87cf0f9c3624565802e22c42b285b19142159e457887c8acb22842b1c6710a760e141c386b70afe164442d86e30c0620c405b84611e8606aa2a8c48f02820414722440581d211220a9c6130afd005e4088153002e067c889830d06160264047823b05ff1004418423b9792125410481ae802f054c17f823b07060e241c2801701d2042c07f88311136125424f90030eea1fbc45842c1892a1d6200bc89b058222ac1c180171062224443e8405010a0264047820915ae3f0442d88b109b61542202c385070e06740cd801b0a120c2c09581b5015e119c20245518f121cf42484017a496026404788310412005a11dc2ff02a6060c1c18385047621241a1809f0336226c074810b0aa20ffa11dc2ff064208ec3ca88910abf119c2a3423b83060e241c387390abe0e0c1c28b8f172e2e8c577903907ce2dec8e3823b1759157e1c18385013215465c78b9717460f9c1d642ff82a60b0429890ed014206843a980a7061622ac20082fe87d706841858495035e223409d83eb0411125605e80b9003d0bfe418887d001622c426d869b0cd20bfa200c389070a04a21ffc38307120e1c33a415382a61fe21fec385070e116c3b4854687eb0e241c381831c710bfe1c48385098a19ec36882ff2219054e0a9881085f30e241c3854908021e5417d82f90e71054e19083f502a60ffc43e889b025e04ac1fe88311f82136a1fec49507f9136e35d88b0892b0cb4172840187120e1c3f582ff060238e21ffc12f08010fd61fa881107fe1006719883087ff0ffc0a9832110220fd41c28389098e1e14397887d0d76226c41888b10f161644385886887ff0c841c28389098e1b443cc854887fb1e2c43443f5870a0e2426387850e0a060c0d483010bcd0fc60908fd487d7145421443e9817a1f8215fc33d06be0afa0a9c15306430b0445541538aa20c840a98495097a16c20a9c69b092a12f42b383830712158c2af8565070a0e1c400867b0bce1dd424f849d01ee05540a98e390d4e192c3de87bb0f621ea42f883f107ea0f242e883fd07ce0fac1f48d0487fb0ffc67c83fd19f50ffe1ff84011da90fd616083850a020fd476b8cf9006e43121fac3f51a12341c718800321890fd602a920309b50fc61608383070a0fc42808ecb1d7e33c402a8e3087e30e0c2b1855f070a0f242e883f11d7e33c41fa8ec887e30e0c1c283f11d521a3476043f187e60fc467945b185820e0c1c28b9f172616c45c543218aa2119c190401786be005c7c0432186420e0c1c483850a8e1e543cb87a10ef620043bb8747098e0bfc17c849f02aa21f43afc6bb06e10c861908e3310210c8619088308aa30c842a845b187ce14022bdcbcf08c115464588551106115ce0958fc08aa30e0c1c483850b22197c262877d0f0a1ddc397849f01ee21a43a5887d0db6216c09882df06ef0794167432187120e1c0c1812f0ae61e14368870503520c043c342c1864244743af857b0aa2229440682c1157e0d841bb45518af61d7c3f983210b621ee440a852b209e3e0419e808501d2154425788948aa30e0c1c483870aa11ee63f987dd06410dde3428376858315ec3af911d114a0b04406457ba23a22843af87b9116216c4190838307120e1455f865f098a1df43bb857b0ff2127c88480fb10d11ee63af87f306421f7c3f983210b620e141c387b9100648ea3efc8350fbb3db43ef8abe8ebf1a6c40587fb10161a6c3af881d0ffa06943ee847121d11ff657187fc903b1d7c294881d10151d7e3f9832107060e1c4488811209e38cc0428831085e060c400875e9037087c131480ba23a22823f9cfa91116118c4058fd91162118c40585590a72206c3f9481d864216c41c18389070a) (ReplayFast.packedGroup 6 0x1e543e688b08aa30cbc61a41e9805e154408b8ab9069207a44768519028e28420f4c11703d2158c86987a10e8e051c533455195721544476894b21a61e843a38a3b05be077a2a8c5510696158c86987a10e8e260c1988c328aa3158c48f44dd84f63b82131c54710e21e820c3c34b04f23d8a08cc331228900be5398ab909ba098c29e818b14362a0c306802f090e14bc0c381191c162e7488c402f805e2a0a26eca1b04c629cc209853d0a8e1e543e686e51572137424384e315060d6430686af08b6197c86744dd9572151c3cc86eb0f2e1e5437287cd082614f454183590c1a1abc22d865f076a2594899847d09ba04ac53c80f505c2056a1f3c0f51481098e4728ab9120e0d643068b73157508de23c86d483d314f408b81e8829f053c0d941e991f2247c16b832d0506193424880af0fa61f640d887290e8e04ac848836e836b0cbc3d541878a7a121c0c28ab7017a032c1f841858a5e14f41f38099111904667ea8119036900be08b8a4505060b6c50d860d06aa14f453c80f7005e0264047809f029e27ac0d880af046d00be08b8a4514f203dc14182db1436183420983550d3606d4057909d046e1dac3b886d313d61c5c3ea86af0cce198401782f703ca0992017c7610e3a0a0c14c81c90ac2092c10e85ef0d8e09942f1842d030a061c0f4802e836b14f40da81b10fde0c2c0a7819b0066034211bc333043e104c131909d0ed61c743b08299046a08dc21841198232041c24a41178a7a154408b8099011e12540a781b0822f14f42a881170582053c24a87ee8def0cdc0c082830ded045e1a0811703351fbe0da83170fde223247dc2210cae0132458c491153522ae8e1886d1c4922a60a687ea8abb44142ae42138426390a41ecdd31b8607fc65f46739c1237041008dd08abb328c2ae45d78776175c33985cc84933d3441e8248914b08640ff8e7c914308641058e5c913f0d4c437489b8a123e3a44bc2031e56103a44ac31d01ce163a43dc915244a26f22aecc3b0ba113562ae84d48aaf21ec47641fb8aae38ec73081fb1d3500ee01d824c912338446e182011ba5222e7358ea703f6390a444c50b0a124952443c223067642b478e47918bba1e441dd88858c5e016430e487d9626104243dc54d0f2a3bcc7bd899690f309342d28246812b007c04a808290eb2b748a348718e8e0db2436c33512c921a620987891dde10b2391c0f70a8e0a6439187a090cf085c4264437882602dc21b4865816e1b5a430c62f0c5a174c0e145a78cae176434c43ab8756169c5ac480b8cb6202a02fc48709a6017c7de484d89c619c434785dd1099093e60e824e90bf104c233845c90bb02dc8d7485ba28e29e242cc2e32299214e2bc854a909f077c16b89a4909b138c243853b0ce22c24424cabd1e16134a423c3cd1c0920e626b84d3027e3fb241bc4e3230220362718673101920d65338aa3228e260a3b1c13d0a7a1d8a3a7c2e5065a491a1eac3d50bd317a41e6874e8bd337fc1ed8cba87ab37b46f983d51971106e7088dfd07aa32fa144c289220d02062f48081083520c604287888f6b0d3c3ca87a10f6a1d1c3af482f85c60dc2415cf6f21a518ce31990d290530d243fe481d903a2aba410c50b2045207e30190b6903b42f45e24815869e2b4a409c41902410aae34782ab0d2d18fe67f83f70c7e3af2408c2df05ae23ea0eac1d50495197632e85d30d1d203624382170cda202e1d392288fdf14340414015802a123c82d4571865a15c2052c13f0fdd025604a80a490070d3c400c32d0ff51ff616f87ea8ff70b943f547f983ca0b22130c2f704c11fce243852d0a3d1fbe09c801e88130ef420447e986ae02dc326412586b21932007c00f000604923f0c1c50c26126a3efc1c10c59038e071826c8fbb071491040a5814a007a3e1c0f702b515e63d0832d0af113c619a819880c313c403047bd872a10ba3dcc3431ad11b2636485688f63176431447a985be0db200bc0e7003d000600b80008087005c021402f802e00ba3c3c01722a51b3600b86cc8d7f005c35f4569802e15a2364c0170d910c4e4e78491140902a61b1818b0bfe0cfc1118ac1203e2c8c18980a903822f0c3e145c7880e171c583476987261272152c3a509e610e2062c4f315b1030e111834306c6062c5608b231896070413987c3018a030c1528bc28a1f180c7bf42a58a1e0a9239ec28321451c2e16f8b1884df42e479e826e8e0b1d5c34e46e3825a21ba33dd10503da01747a046758f9a3052326c60d08ce421231dc1e505ba09ec72f45c1828a18c22d8caad01f60a0c0e582d9225516ae233858588263de405b860d211d159e8ba8f7a81c7038c2b3457b869e0cbc24882791dd9159e02e814a8ac7119c306852489b70d3413c91e31ef1133e55684bb8f06434a25bc8130bba18c431d862f0b82070a10ac1d920ba0852200c4f7202212da15fcef30f9a0afa1fec7250e1a0d2413d81e518410e2615e8d58870714b415783a91ca10c862e383fc85f312340264017802e0be445841d783ae2f3217fc79521a50be61c1883106420bfc1c482dd05f10e261c484010b610e2600b88b0870f13d42c243078cb23f2a00bc32105fe005c1c483870d36060471c42ff85fe22c4183909909761be400b87f90d3a41f443444bb802e06041c483870d36141a183c30710f90bfe17f83070acd)) (q (ReplayFast.packedGroup 6 0xbc23387a10e8e0d240a3886916630b7c8f2914490d344543cb87610f2a1f341a189c7134a1ab408d88690c0626fc1ca8291136d1afe174875e88632c7c2c289ae817f02ec05f801e811702c421890c300561afc0454b2d865e2822592c1c30cf92c560178b25222a161458a8b2b935e1aec4e341e983d22592592c585163e434c590c7a1135e1d1c1a482df06e20cc44974b1f8fde434a58dc32f1241217642e89668b0b00bc1ae8f25162a24bc58a802f06ba0acc2c289a49633119c4374b158fde157a586c69d155a277a584c6f116031a74556898685ff2f5c17f4af98d3a2ab44f04aef81ae036401880ac95b31dbc38a4ad386a207948cd46a9815e049225bc4630c6107ee8da86a8805f00bc45781fb145607ec51d802f03f623b425b894b1c663c944cb8317068e41f42da812d1496155c51144b7805e07ec47684b7149627445118ab1955a11ac91344b7a2ae265c1ad8f7b025a1bf42ab86f114461a7423c84e914220bb425b4791955a28220fdc79103f62ac401748859e4a0c5c83e85b48f2300bc45781fb123e1e4401788af03f62214525907d115e27cc55e89831526299c23587f0957b0cf471989a720aa290613b917a93e7264c1af8e3313e60acc49f846b0fe22782442c8af22ae271a3c8c02f115e07ec48f8357115e04b42ab8a930ccf0a4430189f68b8b119c913458588ce1fc220dc80512a507ee017841b122607ec1af91571c660acc4fc8975150a295a0fdc41b122600bc4dd812d210e1bfc375858503f62a542e2919702b5171607b907d14ad07ee4dd81fb13f209dc00841fb89c6118c4dd802f0d4a3bdc234865f150e177414884b70f22221434785c505da40940fd4585825a0d64437455788d621ba2a6c6ef228d10ee52086308837106c017907d067a153479283170b6a41541bf835f06b21a9452584670cce16142a387950e1a2af421d85570d0a1a3401686a71f12078c8cd443b867a415478f8b0d249610ec0e7800f1fb63d2406d862507a92af62718557231d16162c289b68aaf381c2ab80cb1a59199e2c289908b6b0cf404f85612156492a20dc41b157a14f4017835f06b21a6c8ab82b3036616d41bf837d025602bc16a832b08ce2b4c46188e111f2199c48b4ad386b2151c5698795127a1c3430682771f4d292e23c8a4a95a71fc49218a5c88372af401784e30a7a0d7c352869b22ae0acc63981b30b6a0df40f68141065612543c884670836230c47088f90302183410f8b388f2311e403787908837106c4b689f1150a293a20dce0710ce03347f6862308352af60178abd0b56234255ec5ab125e119c3f8907d13490dde170837695770d6434d9190956f0d6406445699e9615a2534d0551f1115362a68a2b14d209dc6ee4a698a9a28ac017854d14d22ac64578a9a94d329a48ab89f894d3004c4dd454d88ce1532525c5dd046e29060e788848dab3e840cd45d58f2a157637287e086031b9477981830826116c1da84d309b211f40958739060206a22abcdd3186e09546e1454d805e15342ab855d132d155e0d285568a9b00bc36a907d0a9a1e543e688af0baa38cc469c491138d175645783f90baa15761af85b51c1e385c1bf855d019a1a3415145d58baa234a512c5fd1635283606682a2932b489448f465b8cb604747f8438f934a0e3c49748679ba6370c12b8e128bab24c41c789a689ab1354269458f8baa18ba154d225133105560aa82a8812b163c04a43fd85ba0ff23afc34f0ebd159629685648713001c1c440258b4a00923f0c467213915d60a98866837715d43f0405380a606ea370c3550dc10e0635d838090db0cb4436495186ce2db238cc34d0e311b860988b20886f0d2c1a7834d133100be21b802f0dc2242e2348a868dc310dc370890b0d762542485c437121628ac009895192a22a6a485c90b086e26ea4a8c5dd09d214ec33886b10d1e1a5c0a9860f11f60bca485c4370dc2242c35d8ab91535242e55c890b1226265408b880112a126564b58a2b1536183416f8bea92d70cc44ba4951941a032452c490b86960d3c51648e586621faa08cc2df0231232e233846914d121c691289ae90cb21942bf46e1805e119c539443788ce00be01784370dc223b44cb834d0dc51b8650d84378dc200bc43886bb086e20244e34437886e15fc16f86030a8e1e543d0870d0e8e09861a5827b03ca09841b644378a76234421b891291630b941968b4a911b16ac5414871805e20244d7486582a6183c433485d955a27b221bc671086d1bde172832d17d50e6e0098a9a87330e6c1cc86c88dc31bdc432885d0a961e5477986e111d92176432885d0ded219601789970dee00bc468854b10231e843a384dc8def00bc37b88e502fe26523f7cab10f291eae2a587951de63dec48247719ef623fa045c6df01151bde017854b0f2a3bcc37b87239ef626ba38bc9270d3a266a37bc8cb0dab0d5c43245198a320dc2333c21f0ded07a6556869d13a900be01781e90d76199c55c8a3a8ccf00bc0f486bb06962ae454d891f0cce282419782790daa299c17282628dab1aec1a582790daa045c4c146d585be2142333c6bb123e14f42a387990dd6199c4c18343013e469408b819b1546299c0748811065a0a0c0ad8723025607240d983170ac1199e2a382df0c9b0cc41a587a10e8e178e13d836c83d307a455c8a2b0a96) (ReplayFast.packedGroup 6 0x14c0f48319110a0e765958a83025e0d6c58c4319910a29f20f4c02f00a60c641ce896516562a0c425812f06b61bf42ab9223135a29ac0f48a44873b16ac1ce83b90a1e3bcc392884b0dc226922d5c9c7025e1546233889e873b0e74287c7950abd137638187d723050e7677987cd1096265c3069182863329f44bf8aa713823dec37e86f10d3a29841dc85ab146907a62ee8a79018719642798d7706321a62029c02f00a6030c1ce81e9105613742a487951de6483459844dd8aa2280a1cec02f00a60e7402b80c300a600bc4158b9b09ba28d42a487951de648344cb40578686027c02b439d873a030c2a491c315e10e76017805301860e742a48b9b0a1e17542d6c1c70cae17f42ec85ad159a074c00590828bab1e843a385d50ae225622eac7a10e8e0462287c5490f2a3bcc90687a10e8e13744cb439d9736434c3d0874709ba1fe2061c05303d221c44988053018607a62a487950dca400c057839c8187030c0f484670f5626ba0f4c7e300a5030e061850f03d2175402948338d0a385a2ead003015e14fc7b586030ba9143e061850e8f23082c72c450f8a921fbc912892e894b1e543f78ef31ef624b224bc7950f2e3bcc3788790873b143c3f040579f82400c1d08057033505fe1a8839c8187030c498805302fe14fc0c5869f038e3dfc2ec86570bfa074c51285ad046e18c4841807d094a0eaa0bfc02f02fd0bf634f83651786088c19f879d217202ec17e808d092e20ca0bfc14902fe26660988d7e92631fb402940c380a600bc49880c310e21b5604f83431f8246941d086d482ff119c0bf40c3818615243cb86f1244a1c5c17dc61704b9030e06185490f2e1bc43ca877b0e4a0bec4cac131038e16442fe865f046e132c4ca83b71479265634e8af706a22502498d0a900a51e467bc8ada8117286c04589ae818712ec06142fb8a921e5c378871705f6022c34e894085f7266c0458a0a85630ac4869426d816e46aa0cac18108fe335c0ca80f505f5030e4b1869d1485014e13680c300a600bc3c8834905be2cb43f54893865e0cb44f047918f220d0c04f899510d731b4536819b0a12041424a89bc8f230d2416f87eb065a299a35fc993030e2662136c0c31306030c029802f04da15243cb86f101861e42136caa70a921e543d08ef30e4a1d1c90686bf10d624c44a6822306c6030416f8349026209b48a281e321f521ae198882890230cfc111889310d51afe40885488187014c1ba80c300a600bc4158a03065e1afa3fcc1191291030e3fc8053005e0dd42b1882b16da28d491280c313812db616f81df12fd1fe6029802f06ea1fe259cc95907030ba41c047f988ce152c3d08747102a29820f4c5490f2e1bc40f4439d85c21fe217dc49f05f60e724d6c7770de211fc07a81952266108c24f417f82fe26b24cac995138d283e50787f112912b6e496869d134526f60d8831f01a1211e23383f88e0b1f1c06c45b588ce19a4229438f81820aa67d28ad680a700bc02982a902c20e3c2a487950f9a2aac5414313862626ba1c7c16114f90aa602982a90a921e543e68b3915050aa60178e33029235fc098907d1e4a0c5c2da8e33068e0dfc38285491c2e42dc3cb868d0c061d8470e862f0c520a4423185ef039e0efc7dd88472185014e154838f12ca00bc1ae89bd018216bc7a0907906fe2c3c1d0830f15de02b41368e1708f2014c06849bd92fe2b6c4c1438f871e26f42a487970de22ab44f549bd937a03041b1818b04463ccc2a487970de21a745b68a44937b26f42a4438f86ba0e3c584c0c115ae41e41878fa48fdf1e5c3f78b08871f0ee42a487ef08ce0e3a320c5130c812db6560833f16472c8c0e045af95ae03041b185af1e66017430a8f5a855300bc154897f16b3152459e898295b724bc189c35b15b50aa601782a9062615243cb86f115062be63a5915715f10c4e5a8802f055229f48ab90d30f2a1e5c3e686f1155a0c4a59cc49114350aa659c8aa70552022c4e34b3996722d462a48b3d8f2a1f345554b39a44a2702382d2251385022e1ab8ada805f022c489808b005e1c14017801d01162c8691289ba963f1e542a4470b869a1c2a382d1150e0a2ad635d8a9a82ab0cc41a685490fd6055457e4a598d3a28fa382c08b0e0a29ca4dec7ef16411c160458913005e0d7404587051e4a44541dc8a5912ee2ad400e89bc8e0b00bc00e802f02c200bc1dc808b0e09106e20d89708e0b25d44dd812d14ae1c14843487990f228223e1c2db0f8517562ea90d28117022c29e84a9005d2bc63d0834905be2bc20a3c57921a5022e0a3808b11a10bfe5b98906811700bc88a8147123e022c0a3802f05fe2dcc233802f06ba3c942a387970de2221e4708aad11850bfe5b9835d1e4a230c1dc846711f2151c1ae82230f2a1e5c77986f120fe13c4057808503e2000c443408b85fe051c045891e962b1164702408b828e119c017854b01162414470832f0f69022e2a5835b0dae1e54779908700922c540c887970ec208bc33e85ef0fea04cc0454b15920a230c19887b485ff051c48f802f06ba3c9417f88e108ce152c3cb91cb11850bfe1ae822305fd21e635d89ea90d31f347799087169204ac5f24147805e44540a3855e8b1f11e42c2c6150b1d051e0a385850fde2caa0a3c14721a507ae0f5827088630d0c111809f10f1051e2188b1f162a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c3e187af24720b6c32f80e9088a154c1a18f991529154e5398a2b04c227e224bc1d30fc607ce02989750aa6074c2c8865f0db6014c2b981f312d60d24515837785be09ec8a4837683e7014c0f9802f03a6154c2c885730cbe1b6c50a84970e221ca41bb455383e600bc0a48053152e26ec09885570dfa154c3788a7319ee2a522abd20d0ee1154e6bb84f30dfe3bcc37587950a8e154c6b782df1195154e6bb82d50d1a05746bc83dd150d143e84b8ad28837143c2a341f388361d2c20d81d31f82455c01783a103b214fc254836118e616440f981c70bb23e2220dc1d306c20acc017805303a62a5c098855312a624ac20d923906a6159c074886f0cbe126c91e86130c1e144c2848469042e12d427989688aa7295c1c0c2e703d307a434e426384c6074c029802f07022c8425bc69f06ce14fc02b8fc118e6400c58783a1104601fc7bf43818702014c2a487a10e8e25d408c8a72892f3dfc36d84970c06285456989e48703098c3f681d284c7074c017838104c61b540298e3314e60b7c1a488a884c7074c1c08053005e15243cb86f1096e175413144b78a7e12a491e878f1f82455c70b83a103b218f434287a4870300bc0a4805313322a5a127c24f12a603dc4b8424f81e603d452941d380a62a6c12786bb03a6014c539907d1c66014c52b802f152e26ec42586ff0e521b82127c0531536093c029802f06ea2a5a127c053049e29d40e98e3300a621ea127c053005e2d4454b41d383a6014c4ba83811535074e1278053096e074c02989751536295c34e86ef0e4a1b8225bc74b14e51296114801e84c729644af424f80a626ec12781d300a629cc1dc8a9b025e212c37f8a2b0e5219a41bb424f80a626ec0e9805312ea2a6c1ad922314ad074e0178053152d068e172832d06d9030e13c861080a7014c25280c2832b0b7c13040c380a6030c0ca802f08ce068c0e98ac30a8e093c4c84261865e0d2c5a541d39382280c1a681d30c2e0a44547812d0aad074e4e08a3504f20cbc1a68f791de61cfc3d441a383a62b0c5cd89970a8e1e843a387990dd61e543bd870d15860b7c38480e902620d0c04f81a30a1214bc4df8f0d0cbe1ac4301826083a727045cd88091469014e2338053032a0da401780c303a621e42a3824f8f421d1c16f8349065e48c20e9c2e90d762a9c2a387990dd604c40ad80e9051d030e0298195005e030c2ae85910db6197c2a981c703a6470c127893d129609e41a5846705be098a127c55f0f2a1e5c39286f1155a16ac4e841d38bb217f425b854703a61e544a587250b55074e2a387f10f2a1e5c39286f11dca47cc07480850b8a195c0e9833f049d171650885ab82620dda2a9c6db12fe28d4233834b05be16ac2a98a028b5725fc2d687f114c11576061855d0b5617142338ac30bc7151c3e589908b5716ac2e2c92f08ce2b0a2d5c46706622e6c5618547132e1e841a5874705be178a2aec9c1069a119c37140c38d760da45538983018615743d588788abb1aec4c1846706621aec2a387f10f2a1e5c3cc87a114ce1c9437886eb0e8e47cc04282df069204c41b6864d02ba07fc51d82c905022042061c6bb154e0da44c18b2b069a4834097855724461bf45498a670de2177467b80c31545143e71e879484d304bc1ad886e83d303cc134419583d20654252cf7f0c06400c057855d0a1d125e2c8866b1efe184c36d81c30b5a08dc46584970a8e1e543cb87250ef61bc44ca449792c61fc452142d386760dea0cac1e9032a1f8c1694305842e125a0cac1e9032a1fb4169c4670a8e1e547798722832b00bc0f4819514fa0c1430b84450cbe0a445cd88cb094a151a0cac02f05a605240ca90a90c2e1114148865f0abe12963ca87ef1de61dec7bd9077125106562338194892f13cc34741958a8e1e547798f7b132e151c09887950e4a0654492839d850605fa0cac1310a8e1e6437587970eee1bc43ca836116021fc40ca833b06f6268462d82d503ca05746c7806509e62672169c2d32152185c22284a50522197c1ce846b0a8d0e76526856713690b4e23382d28633119c40443058abe1e543cb8ef30de21c5c361835712821a7450542d3941e125c2a341e9805e07a41ce8e3306322a0c53e878b14f211fc34d813106aa19a4786877d0f021e1436886d30e5e1f4c8c18603082616ac306873514360c1416982708a0b04c43348f0c86330c640f4839d1c66014c017887914fa291454183330d3604c416d86e105060d5433487270e5a1ca48b1877f0c0613242828abb0e66286c10e80228b5702bc06085ab0fc10e760178053063207a42e2839d14f921ae13b81311b05171683e802f00a617144358149067a05841bf905510e204bc6b68d771ad61a341068d7890e3265c55e899290d717141bf81490cd204c401686851aed1c26098815a8b8b052483e81610b8a270c51b8a05025a09dc6b645c58d36270451a8a0314c2060c10f83330ace09dc353870883d30c6402981e910d60d7c0d2802f0e960df4187838f149621c449889f30b8a25bc4a681e504ee019458545c58b8a2be2498c4670a8e1e543cb87250de22c34370895890e3280c4bf8a8514c121ae43c89650f57171455646e78dce1f0a18cc7ab0632455c54147ab805e0c648ab87ab14f91fe61a1809f10d51eae2af87950f9a460c301825d0b57183450d4319805e) (ReplayFast.packedGroup 6 0x3ba44c1480d864e247a3d3c79f06961e9a383c53d0cb2138c41b8487060e203434781430e0e134a3fec48f09291e9e19887fd123d1e7e3d4879f064e158c489479f8696028c2ff84750f4e035c06d80bd00e6177440f879e908f230c1a084af108e244a3d4c36910f61aec43c8b2d04f21ea446e8a9b08ce151c3cb86f1155a06c44c148dd88ea374c27f8a9308d23742122c4ed04891ea635d891f064e1ea425389828f531aec48f8279069623745518cf70de21d043d448dd8d76247c193865905d209843a087450de21dbc772854701d211a45688a9290f7237443d81b19e0a440404c808f036109161228111048a04f4036817691bb21ec1a084af064e2374193857b123d237e19388c290f7470c43d48dd91b6158c471487b90f6282446bc34b019121ee13c887a8ed3190c3b448bf8cd22aac82f8f0c91531aec53348958fb21d1c2ab48818f421d1c240469985de13dc32c8aeb0d261a64143914090ff2b642a3487b86963dc2438c6591f0d21a61c581b4908711d405185ff16ca047a412c34d104901fe0c5869f06ce3dfc2c8900300fe3f02056c0d901a211d4056482388ea028406b44c9828a1322408c3572125202630b862e8ff311e483047f588f247e2181c28306a20c0a3e2c52d0f891fbe1af8b088fcf0cf482a456d88ea464a0edc1db0ada1f2a00bc06d02da005a3e5d0f720a218a23e1cdaf21ee21fa3dec1351fba42220c2c3e9030913262218f59074e1f9a194c72d08fe1322116c22d068a0ca203fc07f23191ebe28a81b28f5701ac06345058a0a417c8c147a781362bfa163c317044e0b1a204c3a11f550936034847909d610220e8c24b049a074418b8225041206cc0d78513017a040444a4245a25a406c24a41b18412142c28481b303620c5405e8495048a039a39dc60d0e751e8e3628df08e0b0ccc10f87048f330b8c4214787a42602b40898bee8dcf1d0413046e18dc204c43734771876e39fa3b6cfaf1ffa03423b1c35b026a19a47ce9182846708cc398473ba3061db40a747378ec644b2399c31d050e17ca391ce410d063cf466447178826183433b47098c1a3e6a382c60d0e751bb608981768dab09ec30446b184460902160c2230c09025604f8495058204ec04a419d82160672123c2231e2a091c8a780d08cef1a6c23f8737230513263bf84c88ceb0d3c3d1463d8cea21a2304c3310c7918161b1838e8abf01a400f453980e213fc8fe41bf95ca13dc17780711df904060808111003d06f60de81bf0e61141e09a88b486df0dbc39f870d0e4a254206fc30f01bd103620984650f790e662e981c3007509be30b826f088908f63c38484829f104c2328ace805b14f40a74011923a004411e90a722ae00b4467909f21520dfc48a82d520fa139c47a82b912210ce630682831f3500b623d909f21520dfc7d484e70d1a1a14317802d21760ce433489188673243c2328672847b004411e891c847f14e4833423d847a058423d909f20f20dfc19c8fa909de139c346823f084218c487b839911b623d4206890887331084834847b169e247c1cc88d106b6141a1ccc8b711ae23741cc88de8a0f141c55686ef1de606ac2af81cb015e1c12283c8bb117e10360e5840c847b11ec84f837f0d0a1a3455f843a80232474008823d120a141c48945ab85c622ea283c47b090642c48348b4f123e234416e85070b56180c0e082211232137626e8ade8b5723441488861121a088423289190842052409a83b71b3d141e46188f905e60ae448c84e71f6a245c09180fb1acd08f611e891284a3094425fc73f0901120e2ec85fd0c6112061a5827b17fd08f6482891d11da11ec13d8fa91ba211944864011923a00444898905047a2382210c5ab077d0e665a788e320d2231c0c1869b08fe0a5614a9146847f471c7ae8630847b08f411f834f0d3641a446187f511a2060455680890dde1bd437c8ef30f9a1d94843907f02560124210850b0a12149c48b8523082602c423f84830902246427384d70cbe1abc304860508a20e62210c0af1186060434d847b20f62464209850708fe130425f89170d5e13bc30184511d9e12b413842b985062c9a11fcb4f123d04161a08ac5020a0af40d0423d8a5611ec2ac853512323ea44868465076e37ec44085670571004648e847b002214e448288e111da244c1a5821f04f219dc48f869b1f52427c3d385cb121a139c48b88c3072a24640c0823f155a214411e847f0dde0b5447c873923d210846f74677a1ca3dfc80188c30c0602bc5a18aac8023247448288e111da244c468834d04f219dc008891e8cef09e487288c30c9b0b74428463da28e0b8c7f246118cd22bd21ccc399085d045e08b87f889630d2c16b82830962098211ec089047a21422eac27905ae0a0c26f45c584f2100a22dc3b508b50ae67a482b9236d16ae44085668ae722f448080fb11e1159e2e18f3704e1109e7588d21084e3aea2afcadf11ed155e13d83728aa7246424bcc67123d0c9e0f981d300a600bc1938497096e295a24bc1d30b22197c7bf802f00a62a5c0f98497152a14bc29f83670d3e19da24bc1311e1a1bb43e14327805e014c24b8a9703e626ec0a481310306155c37e86ff1de61b443ca855314ae1e2c5ad8a950a8e11fc19388768abb1764026455380a6125c4dd802f152e155c779873f0dfe1ca4375813103e6)) (q (ReplayFast.packedGroup 6 0x124c43c821f04f202dc7bc87b70e023bcc30187130f2a097c0f1854708c611a454985dd0bae0514313449386ae0ab4249857f09d2180c3df88e10d7e27c2155c6e31ef23bcc3ca83410a8e11a42248a8314d63bdc27485dd0cbe0aaa371c357055a124c2bf84e90c06046c46c89e30d7f11a4371411b84ee1eda055c11b01551a8e0098aa28cf7132c13682258996002c11289c11656088413a867102a615fc15686030c1e13a447d804d0bb21a4416a867b0d462644354cad315920982351c9a9131211a443f8ad28cf70c5c1859094844b002c11289c08c3b11d405182f103ad0896005822510e203a408d89af0a921e5c3788ee5125d089600582250995171e39f87cd11a508964d784a708ea0d2c30e85490f2a1e843e687470b8e0cfc84a80a303ae089406d87ab01ad187623a82ad09d2075c4c2850c855b088433881530afe183c47d804d0bb21a3a055c0a10682112423a85ff212a28940eb824b044e02ac27485dd055a19b434a45c789221afa2dcc7450ede15222d6c61d0b7218c2286cf7116ba2c6a265c2bf14210bc6038883a857f0bc484c82be88ab0d4c202c13510dd0afe178800b08aa265c50d834d057e20dc2fc8493099628c215fc2f10016265c2028a3b0f1a252c19882be880b0bc400589970926101222ac2f1101e0bc40058997143628c41a68455106e124c265ca3515be04d437f886f0da221dc1da84690a1a288a261c5dd0fe9124e1778153092615fc30788fa88ab002c22a89971436252c26189d0857f0d343da854b057e1cfc16e8f8c89870d3413e8b5c892713b4261445585e2002c7968997143628ac1a683ff146a114e09a8b1887ff13b41ff4405946a0e9e1a6813515f90bc6508907d001623b450d8997064e04b416f8f7b0dfa1bfc37886eb05e2252c198819701d2225432c887115a228d40a48a23158635dc6b7815d07ba1a346bc42f1932e286c16f812d064e0d0420288b2852f426450d40e7955619a43e986d108a5002e00580e70e962842073c00b01ce286a0edcfc1026e14fc1b38c7320061a7c0c58e331eea0bc47b58297010214cc249400b874e076c22a800b11ae12de29f859106fe11d47b586131eea1a0c2e0445581ce002c22a87a903b511564788053147d0dd623a8374874f42641d3400d801a000c03480bd01590fa6354912c83b7002c1d3915703b60dfc4ef867b04ee3e243468dd2820f0fa408381af18be034a1d3c00b01ce29121c8c3b71d9d07ee3d28ffd040505a634091510a01002e0fd800b05de071c3c785d90b4e3f040b48202801707ec073800a81cb1134265400b8b5a1fb47e0812b200602bc1b3853f18e60e4446c8ab9038e3dfc48186570742052c30185910016039432f8ad30e221c5436887671e1a1f8448088ff0a5a0e9c25c4391957212dc3d481f285d70e442a4425188da2d320fdc0e704a20bac0fd42c388d225720fdca830b8e060412286a303f61a6416181d114e61c5c53c42c38c1a0d6434d818114f221e4857847f0cee087c33491830fa21f4c3ea86c70da21c4c78684c50586115413241fb8d46171c38381d1037e07ea383c80f0e0d07ee30684910fa61b44334845314de119c0fd470789221f4c368866914f2114e0c0847f0b76114a351c24514f9171e0d889648b772b5426242ffa3a61df2128c0e704a21d2c17f890716e60bfc423890685ff074c253896484a3039c484874b05fe1d2c0e984750f4e21e485782510c1a16ec2348a6b0bba171c53c8cd70dde1c3456945bb8d4616ec53e46a39036151a2e3c659060e13cc1d285c70d1d16ee35185bb14f11a8e29e818b0e0e1a8c20b8f509213039c3a58ab71505214644e8a0890371e543e6918284a31d2c54140e784a2039c508437581421d4c00583698066036a128c0e710a20dd480180af06960da412889091efe180c52b8959012a277c2338413103524261f588f684a3400c05783310b22197c12848f7908623761a2807e91333f0480180b9041201b409b83670a7e31cc15788988a1b11e446e4095851e29b43dc80ff0a1a025247ac0bd01722f24089838309292146073885111af295c02988f8903709e440d48518f520dd607388a901ce235c53341d7814617fc8f5811e81cf075c073885111ea040451a8375147523d642888f511ee12dc0f988b891ef074c47648f5832207cc4764851848a00ba073c1d710a209140738101094e25244a686bb15561f4c36884a70cd2074423a880f128e11fc83a84c512860ed446ec0711805039e073810186ce14fc0804699901e0cfc34c40e785de0cc40e88475106e15243cb86f103323b9404280e901ae036c05c80bd00da007c42282091e8e039c1858ac690a3075c42884a7129521460eb87a910a1225651880f511d921461a48837066215243d0874710a121ee7ff810901ca3f7a428c37105be23b241bc6bb1475207e13c8fa68f3f15ec49e41d78f3e16b429f836702021ea4017834b096e07cc47088c304f60b7442889128203400c7e08c730172040410481c705de075a3d4c475038e17642fd86308f3f1ea43cf86bb0f4e2034177827b16cd1e9e19f85ff08ea42549208631044e174c30e479f8f521e7c3d381b113060d2c13d8b5c8f4f07440d887a70ac625d23d3c3310696225424841d181460cfc2ff81d08f3f1ea43cf87a7103e0c9c08b88c4903f) (ReplayFast.packedGroup 6 0x4740e9806b07522b5a035c019004a0a3406286db077204740e9814108ea1e2c12880c10cb20d8c0828109094a07ac03581b703ba038c1cd41dd8cb20414857856f050e2da40ee830f056a315c07482a5032e1bc43cb8385035f29ac35d8a9281c719646038145080e1a4a035c0e3035e3e92012c019051a03141dc802500d50a16193811c804b0a3406280c106c6009462b8714804b150c2538475003a0a1436d8ad707423e0c01291be850b195c32881c1073509464c186bb12c9084e14683b90189056635d8aa2823b2dcc48f406b864e2dcc36d880c804b40540ee85a502b209442364019851a03143718019004a0a3406283b90db60d8c060878b0d1201ac191846304521e2c0608aee821314b4245810910f60a7c25c4025851a031400c852d0cb20d8c0c582130182050423a811d004a0ea47ff81b7094a144c28b81eb087e12d4142880b05423f4c19291510d06218c317843d04ce03543e38b55111510fe342868d0c62194c0a243a983160d8c32c80c10282047423a80250f163e9458791bf063e02b2142c52d245248b41d4843e84270a3406280190a5a19641b180c1050a06dc289821323aa2e0c62b848084270a340628543003203041b18659020a0a147ff84a503d606dc23a814109e6101c2fd9063028a1ccc5c1816918ae084a203c5151136483c6074285851a031400c83630cb2030408281411f4a0c3c3b38285094a317c02e8202875312240a242a7962a388214fc9fb09560ad2108d1370f2d07c61d2846f080d0096296829f054e00944fd82110971047629683a9023a0e8482284b8835f0c3c0d741058a5a0ea408e865b0e2e041425c84890be50506271844b028106be5b4859b02b22d4a082c3a9023a3e142234019851a031400c8604813b119c48a406b83e2315c19192131689006614680c5018201ac01783630a8600640d784a90a120414028805d01b209c423c86230a02224200cc06b04c60a3406286e307721b6c344809d05aa15243ca87a10f9a1d1c38880190e0d0c8e131854b0f2a1f342278710813b01ac14680c504561b8c344809d061e0c7438b90b515ad027614680c50dc6030432b8651013a0c8c30081c10ba63eda344c02f0c4d11b6280868e889f152c3d087470f2a1f34383827d0d9d0c8e14680c507721b6c13183630cae19440e0854b04e61e543d082230f9a1d1c3888707065e203416e875e856f12b4101409d8cae194419281c1004501ae2538475051a031406080a906c61e44035809d0d12315c18e830f056e406456b409d813a01cc86087c919a1027623a809d01ad01ae3c88475051a031406083630bba01bc03581410df61a242528323089e09c431584ad080e10f406b444f851a03143448323200a113a191c685064611b237dc28d018a1e442538475018202a41b187a70df6315a3d3c65108d91a2632b86510d1207043174791851a031438ac0c108ea036237dc31d061e2e0c38a8f0713f61bea2e8c40f08223c9c4fd91dc8b0b1a1c15a42a986c60aa2240c5851d49084e10988a1193d084e753821319c90ade01a82b68287322c45291851d4d050606083631c9a050c0a085d1055e12023b3c31d061e166a38bc31d061e42ca2cdc59b16d11c5685990b48e232aac47147079556241a37dc89b036d1b8e1b1818b04462b0419f8b2304b916163c88d0a88db11b42c2814504a21f7a252c4a503e107ae30a81ea8d7f0c747a94679841a3822071c31d01c5113e69f8ed9089e3b6a240c2291c91112e2438f3082b315bc2b58678818b41f405584bd0996002c0628159069623440a48adf026a1bf437f8ef30da21cfc225878b11860cc4240444b8306245c23f887710de112c5ad87348cf7002c4684159920a031605584cb0016031425e827b02922d5a062c327135e056435f85ff06ae04bc43784630cb2031433d46bf864e1e2c1ab86c30dfa1bc44f58965066e065c074865915a219ee2498a6a82b326bc1ab815914f21b0c37f86eb0dfa1ddc12189650cbe03d433d4159935e056419346918cbe19ee25e85430526446c16a86430d221a4c2ee850082b30d041ab86c30dfe1b4437586fd0eee04bc53c847f048621dc32f844901d20a4c24f911b02b20b541e786430d221774535463b84ee467a313c3271231175e779881089ab316c73544d1a0360434880808f01320af4052806902e9124e7bc84690df50f1e5518851130502ae83e80aa873718b431782ad8ba60512055c4cb001602ac1568a7d073627041e382ef04f602dc16e8bb0878f014c48c439b81560ab454b430984c62442156c0ab0996002c01782ef055a318c31d42ad861200bc27682ad07362234595439b86120ac44d74309805e13b41568a73156a26ec01784ed055a0e6a163c01312ed0b16177865915ca04542ee807108f20e1c5b084d123f5089679584d48157132c11280ab08ea29f47bc86fd1de61bc439f8795058a25fc77280e90612196456882c686133b940748a9d19ee24641778265058f0e1454742c59e5a3ba448c8195140509962ee84ff00e247e434b83c702f502ae11284cb0cf602ac13287a70bad09961638492815702ac31387a712ca21e4857821f1ef21c043898703016e0d5c0c18a830d363bdc3068309058a0992313c6e3058f0cfc84a80a3144a0b1a155c21f04ee43ca055c0ab0556175e35d822106ae))) (q (q (ReplayFast.packedGroup 6 0x1b43aa82af113210ca157cfc10256400c05786db0016226415783a9028e27d21d4c18707fa1cfa157c9cd0772289a133c97b01cf00ac36d800b01ce07ae892914681cf00ac3aa897f00562264211402b8056039c13390990302002c0f583a914f60abc50b43a980160b5c1a3d127068e23920f5c00b030207ac53d8a170752279a0f5c18103d62a7c4fe85d5145d07ae0f5834195563bac2b841eb946628040c3873f0f9a07aa133c02b01ce251c4be89390af642644b040e7805604442c582fd15ae030409580e704ce0d0406c80d108c602142a5878309e10ee61a482d7107d0d0652f8a5b14a60d54334863281cf25544be897905060b648aa402b8056039c84c800b228e1bc43a08341143627ac1dc8a82868315c400541dd80da1252073d099005625944c1879f129500ae17e80c1078e039c133802b07d20d02073c3c715ae04dc09d80c105fa077420380e6887f044426789dc880f15243cb86f123ea03421e3c43f15ae04dc09d858b01820bf408881dd078e101c4b1814712e510ce2a181db14f1108e7e0812b200602bc4ba841588ce104c2a287950dca1dec22f8afb1e190fbe13c839f85ae19d21a0c11111062982015c3410896113c21184670d3603ec23f8335030211a4515835909221f443e986f10eee44cc1f786d120d610cc24f84150b761914323802b073d108e34d80fb08fe06042a287950f2e1ce4378877720d6127c21183f91455113e1a0844f0f2e1514229c4671535113e3788a9b20da2822225c2fd01820fa606c80d108c602142a2878320d50d060058ad7025622fc0888a6681cf039c22584530222113c0c0834108da27a41f489c888db0d540c0906d0dde1be43e686ab0d5a197c34d92570a4611f42c3434193ca0d0450a44538222113c2c58a7113d212ec836444f8016162c521444b81ce044453a8a7f13da291c89691270b1641b40578347143a1bbc38682aa81cf039c541443f95ae04ac21f8447910625fa21fc8bf130510f649b83e91275101e06c80d108c611e404285450f2a1e5c3e68761155625dc206896e878f254c005895b0b1616d44ab439f873e19942b442af855e2cca1dcc1810682002a1d4c70514ed0d062488abb0fa10c9616b81b4855f2aec4f3426d839624ca133c2fd15ae030409d813703bb0abc2c9417585de14e2088c28d0222002c0ba81dd04ce0afc2a487a10e8e061c4d7426782ea0a34088800b132107761469099003105d6146811104da0afa0a0c13514f90446088828d003205040ba8f0507fe142435b85490f2a1f344e38aab138105d61468019028204341a090ff2202023c04c82ef07fe0ad41a6817500d2211482c4175a3b605d20a0c111028226440a0828d003224f487f89eb215e07741338a0883ef119c4fc41dd82820a3400c90ff127a42bc14680190a921e543cb8ef30de2065c0748adf03ee280a0a0c11103ba24bc0ee8111051a006487f89af0282271c13e832482830d9430b85490f2e1bc4556814113750c961a7850c83bb077419243858c2e18b2192c28d003243fc4b28307865e0c8a0eec33706460a3400c90ff0a921e5c3788aad0f2a3bcc53983071506077483f4307a22a0c1a0eec0af03b90c8e13e8fac860f0a3400c90ff056b15243ca8ef3239d07de177822109da19c45af861b0c3207dc47d90090d29099639f880682cb11e413240a99e4e02a47ad4111851a006417e82ef15ae04ec09b8363018205940be811109490596146801905fa0bbc56b8363018205947d2830f05690bf656b813b026e03041b1806d09490ad67d286bf01a107ae5558aa2836f217453a4019818a06dc150801907720bf408e4019836e0a3406282fd0032088c19f9095005e07ac150c1b7051a0314193833f044642520dbc019036e00bc19388d106a624642298912853f221c48942878a921e5477988d115be09fe017891883d7154c46841b7851a03141dc81b704fe07ac08e427f851a03140f581b7051a031400c83b911a22384482891f04d70cbc133c7b50f6501ae0358dd282b3056453c41b7836e099c14680c500320ee472d80e903d62cac1a9812d05c222b2133c28d018a0ee40db826704d60a1c0f58251053e1aec1a682a10d8604bc56186fd0dfe118c37886eb23e60ba4042827f02b90a7e14680c5077206dc133826b050e006453e812f029235dc27981af150611a413442878cb22134438830704a221e407481af23fe11a4913426b84ce06dc14680c504d60a1c35d82a11586483423186fd0de20a7c1e342a183d62a9a14fc3650c2e2d8c1cd4287851a03140db826704d6150c00c83b9050e04bc14f83650c2e11145b181490cde05146bb86811d8a140214fc12f04a221e453c80f5113a1bbc379877b0dd61de43488f0c850f0a3406283b914f909ae1dc911510f209ac35d8ab3078d09ae1dc911504a229e4559889c84cf006414680c5077206dc59581eb86ca185c2228b630cde051457387b10fb9039636880e4836f48940db41dd8a921e5c3789217010a192a0dbc213003226bc4c8832f105105065b1810988ea0e6a049c8cf116a2ab44634083845202ec20c8093010504162378f7c80e7334403940e395be25fa054c5c909b101ae6e18891107a07d48258db0804b09ac1338c5701b1006614680c5003200941dc86db01520a12012c019004a0a3406286db0772) (ReplayFast.packedGroup 6 0x994088838884cf0a5c0a3826708be0d040938147052e099c0578a8306b6125436b4267852e051c1328127015e044415d8a4504ce29e215dc14704ca049c05782bb06822a0a15dc11120fe1bf4378885b14890a5e0a3840684cf451c3778d7b143509960a389648373177427f85d0828f099409381b9028d076e23389d8837302bc1a681ab1de61cfc7c681b905c60e7a0dcc34d066202bc0d58ef30e7e09f41b9414784ca076c01582670372051c4c641b98056099c0dc87410de22ab44dd4267822210fc3c1844a83b7099413381db005626420edc1db00560a5c1928433136d0a5e15d87410ae1076e0ed84ca84cf09941a0802b0222099c4c382970e821d14378876f1dca47cc8a3854b01d202144c784690852262a14bc02b132604444c383310715099e133829684cb0994093836f015e0d340d58ef30f2a1cfc08890d3126e06e44a94265824e02bc1b7834d03563bcc39f8265068215c408883b912690996057834d03563bcc39f811104ca24d449f832d07170b8c3af4265869a06ac7798264868311d430b84450cd60e6a191c6ef0de20d04905413b8302152c3cb87a10de21d1c772813b23e5049e2408323024e0e2c255ca730562286a22fc32507450ea614191728747286c2118a6a87170e2c22f83a2871712041918127036e0e2c4f583a90a961e5c3788aad14e50ea6231834111961bbc1d441b7836e12ec53a44a59312133c4d54495864a12262348a6a89030c8c203447d9ef21fdc516446d943e004c54442c7858e251222fc79d0456113e30b84f70d6e144c28487dd0bb244f4314444ba1a6267a223c469136110fe4c38aad133d10f62348bd0872311a41c8443388d2214a214c4f50bcd108e1ab80b708d21b5a203c02b135d0ff679591c087d30ac426543858c2e20241c285990fb90f1e3d0874710b10ee60c384ca875f197c0f18af2875301c43ff9216852f00ac14b43a38222049c191838b071315243cb86f107110e2e191896487130e244f3914713a90e2655691ff14de03ec51f4323824e0c8c088838907160e7e08889de871715243cb86f1155a295a1c4c11112b10dbe015892e852f04444d241278222049c23a85490f2e1bc41b7829712c90dbe4a789d50a3a485a1a3cf790995049e09383238af21522093c475024e0d1c088893523860c8a1a3c02b0222249423a812686833bcc3e687f685771bc48a389be824f15243cb86f1024d0abe0e587c2852f147427841278a3a47ca070c127031a03820fbc28305ae45520ccc4f7021e14bc7d884b30caa0eba09dc3330d360d3c1d187cf0ebd020e13e83a28057020c7e0900301720824036802b022608ec0888543027606620edc34b073d06660ed88dc827722640414113a25a02f405c8113027a13942d082ba8107020c0fb829702760e240cc82af05ae0d1c5014199805608ec49d801d087a0ea209dc08303ee0a5c1578355005613dc09d818103320d041b78abb0fa21aac32f914307150dbe51a8883143506660c0835505ae0d1c2ea8d0d107e06640428a290a96030417e8b44827707dc015823b06de020c0fb8297055e00ac16b813b10d20ea611d894a855f00ac11d8111001600744ab843f14a90a5e50482af005607dc1d48111052e020c1a482d7107e2a6a14bc00b003a298a0fbc083052e0ee40fb83b915561f4434d802b04760a5c129800b05060d44199917107de060484c896487732824015829701060ea484c8a8315c22a6a1d4c23b13050a5e1d4834107722aac3ec87470ae20a5a1dcc083005604ec00543a994760d06041802b02770d8c2548ad70182067417e85130a1204ec09b84f701a21e1c00284a4864b13dc03885b681070fac01584f70106002c192909908ea0ea41a08a83036a29f21a0c34906822a9c4bf8a03030217521d4d127225a0c5447a43418682260c504839f84f22d721c4ca03110627aa1b7c44712c906d64f581b512c90c9627b808300160fac51d894b2132286c16b8347068228d215dc4870e6d06d60c08704810712a456b80830a2604ec09b87c480570e2401581b5064a0aec51889ff066638cc1b74389864a044452e436f93fe0dbc53c4325805606d43aa82bb001638cc1928a3506ce14fc6398fc1026e400c24a8389065629f4501836f85ae09e41b74325875200ac0da8fc1026e400c24a806d06ce14fc63982bd1c660aec00583eb025602bc20a839f0a8a1e844fc8a730e8e0c921d4c02b036a3f0480182bb07d604ac057841514550e7e23180da85771b6c0dac1b5005600e415d838ba13229f215dc1b500560fac1578aab0fae1dbc2a28467213229ca157d099150506d6015819d00160fac01c832d069206d41578a01139a27f44fa84910cd2049414182d7073e1f4c12a9194855f00e454e819d00160abc13c832d073e2a8a157c32d146609f41cf41b5805600e40da8a03033a0fac1578a0903ef07dc1fc42af93a616d44e541b5805606740058039055e0aec16b81b507162a9a15dc19d007228d2157c19d00160fac1578279065a0b5c1cf81b510562a6a157c19d07d628ec2da8a2a833b12a456b80c10a12145409d8137057a10a40ce801e84671b6c00541df85c623920ccc34f0d360cc40c087950f2e1e843e686f10e8e43640cc81df1ec60aec11942678a92039e3d08747037100ae13380e70056400c05c8fc10412)) (q (ReplayFast.packedGroup 6 0x146c28f42b781360cfc2318387078e01c42ee82b709850f1e0488ae5078e0b8c1f4c46708d229221e3c331073716e48a64387869a024419882d5235a447c686433f89ee02442a587950f2e1e8477986f10e8e3b8c77287731f190b0e234846708d9082677987cd08ce11f2082c0910a961e543cb87a11de61bc43a38ee31dca3e3409580e905aa0e1c57282e307d103f6038846f074a1594082844308ee193c07e4143882602440c0802b08523bbc1cd409b8056026c1608407028626ba0eec0e90c86019a0a1c02b01360b045cd814300e2076c2ee8479072607720efc33f158232b20eec373138e26ec2a585250f2e180c3b0862b0bde430a0a1c02b05820244212854b0f2e1e843a381dd0de247cc04289bb136e050c4df901f0bde10a20eecae5028702440158b9b0582213c4e3411f89ee0822046c4ed0e6e44b4046848f03b9026e015809b028617fc08f8475203a08dc1cf85f92065050e015809b020602440a182bf05de077c0b2c1651bcd077e4d78425069609ec902414383be01c42ee84c31e56050a0efc09b0056040c4d7802b0206077c2bc89a483bf10942a5416580e2076c1f681648137026c015828d056a0afc04889af066210dc2e38556813700ac42181df135e00ac1e3807103b613fc2ee847901b6082404d82c2878f0fe403683c709da10fa1e3c8cb08660f1a1fccbbd005610cc0488191011a0fe2219c35506a228721fcc8cb078f15143ca87cd078d02362768737224e44b429e811307f2142c28d848f06160c5c05e80e1011a45e21e3ca830d5a1aac334925683bf02441a481df078e10cc1b9854a83bf024401581df05690f1e26583c7134d10fe39b87fd2259082606c80db017202f404d82090dd910ce19887a10e8e20ba212c467088d108e7d2817687d30fa452b440f88f201c42df80db015e02140d5875709e10fe609e8176878f158c4cf420f8412083a05ac457016a02c439c86cd098218e4242434388ea17fc2d69240812300ac0488597013e036c0688463015e0d0c1a986d6876719c427688390afd0d0e1a1802b0122025444289ae868700ac04880950f1a027c1a1819b1e7212bc2cb80db08f2118c06880af235e1b144db89a5137626fc1ca82d71d9a05c475842c788ce434c36b8797015e1d8441880d485633c9c10141d583ca0ac2077c32d04f6435a048c02b012203bc03881db0b7e13fc23c85dd081e0a4411b805901b6016c3099005162604560fe830481df00ac04881031736426407781d5022a2504211892685630a0c16c83ba83ab250c49482b112d1045601580911736252c13d8ddc8207071c8018fc1017a02e42fe8137041202340ea409180560f1c08a807103b616fc27f84790bba130c06d805b0146026c048808d018e04dc0bb810305870ecc5898f9e822b0f1c01580ef022a24bc4c182c70fd2252a08ac3c7213204544b3894105860fe208ac3c700560ad484c886d1306252c248827b05c62ca2077c5ff023e0e7c30e80a308ea40747ac80ef022a13dc90043c7878e01c42ee84c31e4e0a8a1e3c9830056426420383c712ea21b44b28467069e0b8c28c43c780560f1c4ac802b080e088c84c833f05de2b941248424873711ac2a2839507361e5c78884990b7910a62358545072a1b02212c96512da25ec16e922e878f088c1e344078bfe047c1cf80a3203d0f1e4ac8975067e42521dec3b523cd0b163f982c487770d4c3de43b9866a46621d3c34d06d9015e04a80568707000c1c1438b8e9a0e2a184c02f06110aae1a882aa83af11d40eb439f908615b2193c151064d06ee2b581ba845f08bc01542a182a20a82062c28d01890066146801881570a3405542bf851a0afa0e9c15103a5098e0a8826280a7107402941f382a207ca0c6c331168d00560c680148707001c1c1438984f2137a000c07700010ad6160800a84cf132c0f2827709a909360e58a5c814b02948d882391a31029672a85b31d3900ae84c802a80f701c427584790b7e036c03d8099014a05dc212824d077a0ecc2ed840e842308442a440e790fa036a015c02b09da385a015c0e700560ad44d7426580e2076e2ee87f8837301c423c81b8824f0ccc0e5826681cf0e9c0738071022211e42ee8c0320c20ef41dd89ef1eb617aa073c127080e0ee407389f10222053423583c70a95049e20383a7022205341dc80e704ca049c03884790bba41844f781db247e19e46d7412789da0ee41a680e704ca049c088839f13ae0e244ed43a781ce280c1d383b8880f039c13289f8877300ac073899087130e543d18388873f043c24381991fa90e6e235839524161d843bb85028717043c2728aaf1faa00f4047881d014a1682183c34b132d039e1838265005626ec015811108ce039a1c4cafd0fd604ac7d1437388ce26ea1b7c07108f217743fa8fe101a50aee0e589a481cf2694073854a84cf0b6414d426584ce27ac13381110ada09945224297895e0c3c3a980ff014e028405f829684cf049c257830f0ea603fc05380a10e9a14c40158267069a0a5c05780bf0dae118c17880db00d2431c06342979c92007c03480d084cf00ac4c8802b022215b44d28265839636ea0a3ce490abe034a093c1270056051c1328267094a0a5c25581b786ca185c222844f0cde08ac5a041278056051c1328267094a049c05781b706b6448214bc267028e) (ReplayFast.packedGroup 6 0x3f842df41b388fe053c1db86a7098906460c881b303bf05840e2c2a1148906ce0c881d3020e05845958a83025e212c37f86eb05ce0a4c0ae80f700c6019453c82a514d5064615088a9020e0584172832d0542074c5958825108609f443c410782c2067436d81250509027604e808b020e0a8491289a482ab25640aa89a4820f022c00586db0106022c00584070222049404e87ef148a2ce453340e3895e0c2c3a980a1020d022e04e80830322038c3f183750682022c172832d0856077c4cb40e3897a0644146809d010602440d98b71125e060c09783411086252c0a480e3127a0d5c5bb83a88367064404184b7013a06445b8896510da0b940d981df129506ce29f86170d720ebc1c64191813a020c0d990ed038a04940c880830366071409290ed013a0c4c04e8083036607140928817051a10ac4c8839f057609f472141c5810606cc876809d095e0cac0e28a8314760b940efc34b0fd507160d9808321da02740e28ab71435071604184af06560b9492241b3813a2dc45ac4191950610ac4e3409d8122006447c808303220d0404e8191010643b40488019097a230c47681811086238425b88d11ef20d5c0a486fd026a0a0c5bb9170832302740d980910fde06420d9c091010602748768019123e230c476818110861c14470409d8122006447c8091120a06cc0418341013a024400c884311a223b426d88e0836702740488191892e2342056cb0f051608b204ec083015a0dd404e81258182208a056c091097a049436d80ad15ad049604181250122063600c88f6824b024448f8125027702444824125824a04ec2bd8187812223b209dc09111c10496048808308ea12f405185ff17aa14440d980ad82560712027c0a108ea208c02780da813b020c0488ee90319020e048826301060694143409b816e46b2041c09104c6234404180ad01060d7c79280830122098c33d8019005e026c8548fc106fe16441d084090cfe07646a8409b8122098c33d809b04fe027409d409ba2ae020e04d80910032235c0418ad702561b6c0ef40838122098c48281250122098c04188e911b616e40c340838122098c041802f03220824475856312350646048802f032207da104c467012204ee2a58b3d101904960418091005e015c09240838106026a077c09111a1026e04882088107024400c80ef11ae030413180910106185c168838d120a04ac0f18b2e810709740488263120a098c041822f04c6203409d88e08107098c45b88c50136020a12ec09104c6097417d8603120a098c11782630a4a247a077c09104c619ec48288ed01de152c117c467122503be3d0874701dd082613188d083ef024401782631232024413189131f8204ac80180af0122098c20a8916824b0244131802f12320244131867b024a0636476818d123d0496048802f04c60a3c04f8a6d0a1226f4057891311da049448f40ad812216bc017816115ae03041d08b0f015a2bbc02884cc83bf0244131802f038b247c48281f712310646297869f1f82400c29f8367161e02f45b583f1206e3dfa0a1c0bd1e82014406c409d84c6024404d80fd013a0604048814304c6119c38288da831b2384482832f07dd050e233830881fb119c474409b88ce2302048d099008700ac03a8407031a010c465807500562e6c0488223013629e45418a7314d61a6c359830b0285024601580910322028c07e419181220636038802b00ea010c04d8b9b08f2076c5418a7307260d6c1634091805601d4203809b0122010c465854b0f2e1bc43ca8ae509ee00ac03a87cd1de6088c5cd8a83148a2f5c5a4908724320c2c8e78f37025603a4082c249031d01d60c68105005601d4237807881fb13dc07e418d8056041423a83c6820b010c255809a81ab016430981c5060901d604d83a3008700ac0c68b9b045e024404d818d020a1074015804308c601d403cc0d503ad01d604d822f01220634082841d0056010c23183c6808746bc2a587950f2e3bcc3788ee323e63b94014807500f21b7c0218f7910ad04160158b9b020a118c1c38165048e0416048854b020a1e547798f790f2e1bc477284cb01f628c20c6c02b0586101c01582c3044608240c8807103b6077c0c88071013602441a6818d05aa0a9c2a582e308ce295a153c7950f2e3bcc3788ee31dca04ac07482b683230b0c104809b0322091e233890a832302448d7854b015e1e5c37891f3010a035c048854b0f421d1c7c682d50f2e1bc477280e923e602143ca8ef31dc604ac8d780af005605e427684210322407c31082a6832302442a587970de200ac1118191048e20d418586b28587082404d802b05860cfc231834701ab01c405185ff0bba130c06a862b00b6401425e80ab10850d1e04d82090586075c015433f812200ac2a587950f2e1e8477986f10e8e3b8c7728f8d025603a416a82b703ad0b0e19f8463070e0b0c03884ff07d90b0e161833f8122152c3ca87971de61bc4772834701f61a8c51842b780e22f72104c02b056e08243f988428413082415b809b067e118c1c383e9056301c42ee82b109850fa6162833f09ee024419883e905c6453439f863d08a5082615b84bd005602ac421809b056e082427b8071020a118c1c383ed8bba225a104c105097a02ac048833107d20b8c8a682090e7d0ade04d833f08c60adc01583c78a5a028c2ff88431eb2)))) (q (q (q (ReplayFast.packedGroup 6 0xa0c2a3834b0f2a1e8437287250e8e1f84165825506d903fe461892f11ee07ca022c01b003e011406b80c500f203fc421834500fe0354468407f908601fa07fc01b003e039e0f9890481af1b6c1a0832711a10356098838080f3002c4d24045917a249c0c681f280530c842c8401f8052006c022801f00ae0d040dc8adf1de61e5437f86d10e021c4c2a3834d08d2035c51189f10bf202dc09a8279151a3e9c2268876803f015c8e18341003e06e41a08997136e11a44408546808b00a402b8341008a01e42ee807109fe130c21c8f2b13f617aa03cc48908a9015e1a08475078e01e2022c01b00520d0407340298052011430b829101fe011430b8291021d01160148045028e035407f8056828f00a40a381b901fd053649e81cb12b1051e0148873037204de4658546808b00a425e8045020e04dc07fc34d01fd04de25e8045020e043e02b8028820f11e42ee807109fe130c14884110906456c8024045805206e40d28247008903fe123840480af232c22a402980521b6c30b8b9b0522109402b40e3845609ba02bc01b125e178c4dd4029803612f400f8057005213dc2fc89a510da035407f892f1376265c4db818106960a0c1db80e318de1e4c1df85c310cd03fe00d80e7803e26ba06ac4790bba0a4424180d481c7119c071825880b7393c1e0805b01a1038e1db86e50e62053c12d885e8053006c00f892f137e0dcc2a387950f2e1e6c372877b0de21d843bb875d228e00a44d282ef02c9037623c85dd00e213fc073823680af006c00f801b00ae132c4d7834b125e26ec4c882790c99015e4d7892f137626444cb82790be9007e0058103051a237200dc01f020e12f400d80c500ae0284876853108ea210c08e887901ba22a40a6883705ca09e413088250e821d0c59587770dd6038c257875302b20c2c074847f093e056c1c9812b0f5e110206ec01b003e015c08390ed018a29144218879073e290450d407d95062aec50d4057820e006c00f81d3023a2214525801f03a6006c08e8e3311a20cf409a84bd0292221408380c50fce3c9418d837f0312150c02785010d1a14bc8c78ee708761504251843500fa18a2027cd951b0e07d41058d8f160a32ba00dc01f020e426402786bb106e006c1f58ee91656124c0dc8a928037041c00f804f106e1aec84c801b02ea11e42ee807109fe299c83084c300ae3ce411d88790b8a2caa00dc04f0d76007c54d8107106e0d2c84c81af08d6006c0d884051655006e083801f009e20dc84c86bb1536037443c827914ce006c11d84031655037635d80950632271a00dc01f009e1aec54d9099035e05641ca847f14ce11ac0838837097a21e413c8413076e037400d83191655006e16b801a81bb021481d8c0d182216f200dc0dd01fe1d641fa801a81ff413475f816b1d5103767a686c50036413487c81cb03ca38b2027d099003e013c23a8f2d1dd20e7c5228879039606e46d780a788d206ba027c107009e05d423c85dd00e213fc83091f900ae3ce44f78f2b0bd5015e81c83fc809f426400f81af14e6041c541873b1435007e00f8375020e015c02780a6816723b43df88e0814f029c00f810700ae0314421837508ea028406e80b2818f23b447c85c511c102ce06284bd0a86140405980c70722035e4f88a4f0b8a288a063c391136d029e00f810700ae0dd4053804f81fe11d4050809701ae013c06340ff8bba11d405082a5074a13cc7be81f100aa204c76f40a7803e11d405080a701bb12bc186830b061e02642f682171eca1322059c3bf211a15dc2b5865c814f12f42a180570a021f8c00f83750292041c06284af0ea60c2c00780991e5e08bc0988d7680af007c1ba84750a6202843f18107097a029c7968a6d095e1d4c185830f01fe051c057809906de3f8402b80b3069a06ac3808713087a27c41558a22816710f44db40998cde34da02bc05708aa11a450981d51479015e4cd89a9131211a4157401f820e007c02b832711a2023e47689130926199c4864057820e007c06287e3097a071c7e080570bb21e3c1d082f303b21e9200fc107003e01c40ba84790bba076c8fc8f2b202217aa00fc10701663ce40cf84f7021e444c36581990616023c04c8faf0a26122c35a8c5b003e01a40be86830bd502ce1238137020e01162a387950f2e1e6c77986e50ef61d843bb875d15be00a64cb89bf137620b44db847f072a1034209814f076e131c26290c3093a127c1f0802908ba181c30580dd008a163431a80b30d9104de25e8f7f0a7e0d9c7e085912006180c3098c73025604dc32f80af057a0dbc123841a820f08240c88107040e08b6222865f06820c9c4688af50032235a103c1910c2e0a440c886170d6e142428a822d1e0a144c222865f0412041c123819904ba26944df89bb136e11fc1db839505ae0a0c26287810f0a1d7439783df07c2081c165425d869a1012117c4bd0a86140446888fd026a228a116c0a108ea1d3405382f10882431431642098322185c083816106820a4410441998332444a104c8cb0a8e1e5442089ae832308240c88161097a047435881f710f210840d783b704fa373a104c19102c2047414b8161097a064408e81f7035e10840838b2b030608240ac819f09ee043c889830b061e0e4406780cb0845082653981b3950611fc209869b0e6a1dac3be81b283ef01c423c8c030b1e) (ReplayFast.packedGroup 6 0x130c06a8a1913d2232c13b804e81ab1d2454b872b0da61f82027ca1914e227a410f83511e89008623f814f072a173c3b5401f867611d484a80a30bfe14441138bd50c620de42ef83428037007c84c8213003e426400d802122ae210c0f9891311a204d484c91570aa22342010c01f2132006c010847908ea07cc48988c311c22ac44864021821e041c00f804f0fde008406a8a67134a3dec098866909ba09a407286fe821f041c00d801f009e1fbc497812f213212f40a48f7b0dfe1bac0f9839f029a360c6c382e11b0a057434682191b11041e00f90990042013c3f788d111f20b6415c891e8127252c13b893c809f024c010801f2132006c25e8149020e0e7c087811f025e013c0978f7b06a60b8437e86ff115a1bc4375872902ba019409b84cb03ca05fc61582f512b6294466b84f314bd04de170812f073a0ae4079894c823f04dc06a89a4821f234447c82d905720634477410783e6234456f86fd0de20a7a049c021003e426400d814300160dfc0f682d5012603f61cf806a812707cc21d811f20a2043a010c0212152007a010c01f06c2426400d80210fde0d0407181f308c6024a010c01f0376426400d81ef0042118c23a81f301fa024e049854681fb3dfc8018623141900860a38543097a007c0dd9099003605f40a480fd073e041c0ad854300423dea0adc1ef01aa04c4265863b130d041e25e8149037607bc2a1810715be008637f8729026a06ec04781ef06c212f4010804f06f607ec18685dd02d1023e0a2808e80430b540f78353026a013c0ad868d050205ac16481f50041041e46388c9020e19ec0e588c681fb12f40a481ef03e6024c468854701fa04d40f28d8b08ce09dc46d406b80d61a347c440938f2a1e5c77986f115be024a0bec1bb06c21a7c84c853f0b223dfc0e384b720063f047ba837f0102102433f808f167e2dac2d19160828f007c84c801b02fa051c169915710860b540f988bb117222d40c6c283016e07941dd417d86c242643f7834101c607cc23188b50a0e227a0a3c01f003606ec84c84bd03de237c25b839f0292230c09b812f02fa051c1738d8d1b2207d46c2417d926a18ec2654147825e013c346816b04da051c37f8729073905ae6c18d810402362209bc921124a248c09b886a82b71a2c3468f650b81038e0718384828f09b48ce81378396248208fc8d50672238a087c1cb11da041e13b81e51c5103fe81c8ffd23d9023e31686310c1e157202dc573008a0f9a00fc01f00b6006404780a791522912047c08f003e006c128805b023a07cc079869d0de61bac05387e50549029e00f801b04a2016c08e80a70fe1023e00f801b00b604740f982510032210c43c88ab08ea12f40ac80f508fe335c37986f10ef21e5c24f85470726023c174852100c60f640d7839f0bba102c13e84ad1991023e00f801b04a2016c08e801901aa291202dc01f097a016c34c801f00b60bbc146808f0d7603fc15a8b2b069a0ac40d781d7023e2a6a07fc01f02b2016c177808f0d7621e407f8a9b08ea056c047801f020e2cac0d78475097a11a424983b7106e108413e8e92820f007c0d7847500b60a3425e8147001503fe00f805b05de006c128810f1559016e00f801b04a2023c19886bb14ce041c07f884300b62a6c5958137035e11e42ee8071052247e402c85c3060a197c57a4137869a047e235840481ff007c083808f0d76299c43c80ff026e2a6a083c08f0d76007c533801b04a2056441a847f01f61bcc3bc849f0726041c4218a9b072a09940d74107803e006c04786bb106a1bc43cb85470372029a047c01f097a047c34c801f023e0bbc083847502b2023c0adc47f0bba01c427f8de723f21a5c8308643076a197c1c982ff0989023e00f81af023e041c23a808f165612f424982bf028f108421e411f820e007c522884310f2047c0ac8137864a06bc23480c6823f007c522801b04a2023c8d18b2a820f007c0478b2b14e6041c17782b1035e11ac22a410f8de21e5c3798779003e11fc2a3846308d606bc2ee80711bce1da48304107803e006c128808f16562914083815909ee043c00f84bd03ee06bc2109070821f0c6450d4107830211fc8a380fb0dde1bcc37887790f2e2a0c24f85470d36107a07fc01f0036094443c8aad0de21e5c2a3846b037206ba047c01f011e11d4073828d0016030417e80d881cf210c52280d790f20e7c06381cb08d206bc27f8db0818f11d41cf921e811f007c00d8251097a29cc047828d056a002c06b8878811f007c539801b04a212f4522886d011e016c43c80c701af2ab40fb86f10f2e04da02dc01f09ee006c12884bd01ae118c23c81af076e151c6fe87970ea2016a06bc4f7097a047c0388e4f072206ba063c01f148a006c54181b51435023e00f8a73003609440ac847f018e023c43c40c7803e006c128815914e6060425e8107036606ba047c18120da2a0c37c869b0a45011607980f712c1007e00f801b008a069400c80d7069a08b40478843018e4834779873f01ce488c265819513bd039e4a58959116224f2047c01f008a069400d80d7045a07cc04740d78032039c1a08965120a291410d8a1a80ff1bc43734045808a007c00d80d7018a01e407f810f10860d1403f88d1132e1b744c8410f808a006c00f80d7018a01e443681f31226234447685911efe197c301846705ae)) (q (ReplayFast.packedGroup 6 0x1e543cb8ef30de206ac77280af01d209c40bd80690151013604480570d76006c016801500522a6c029825100f2056403d8879009a11e42ee82370b1e016408a404d802a00b402b801b00521aec54d805304a201ec43c807902b2044c59584870826119c16b8283065a0a34276804d0392404403f80e9010e019c25985f703fa085c410888902560ed42b380af034d013600a81af005a015c00d80290d762a6c029825100f621e4111807902b2044c5958467069213b404285f70bfa07f4026868f0c9e085c0e08861011a0c2c12487c10196033c2b383d480f70d241e2407980ae005402982510d762a6c233875a80a7015c00a86bb1536006c016802909da0e2c358807b02b2014c43c405780ae00540538019002a006c53e8057014e088401684ed048a0bbc1628b2b0b4e0d4c0e08291035e11a42a387951de606ac05782711e6e04240ac81af14e647a41ca8ecb08b23afa02bc01500ae094403c811d003629f4017828d10862a1443c407980f2022600a828d1086035a03cc01514e600b400d8a7d08ce13b402b886d04a201e443c82c104462cac1a9875b02b202240e480850bee17f40fe804d0d1e193c10b81c10b1e21840d7808d06161f0412480cb019e159c2c4408d8bde17cc79f80af019a06ac2f486a10df901362e9861f009a2d0418a9150810b119c1258085244e13c2044c015003629f402b825109da00b41418a7308ce0b64436807910f20b04595875b02b2104c146807f01d2021c2f785f703fa022432182170536163c38d872115063bcc3b2908720fe10b409580af0726159c0c7408988021a3c3128dae810f121c016822309da36c48088067096616a432790db204a14240e0830b00063c6404380a880ff44ac90c407985b20a0c04481cb0b62056455686f50de61d9438f8789024e0a641c981dc80af00b400a801b14fa015c0ef80a707fe047202bc015003629f402b802f051a210c43c839f018e072c23481af09d236c202bc015003629f4146802d09da0e2c358815910f201e4539807b00a706bc1ca828d0396014c3e590510eda412407f40539c96471c81d80a4805b005401686bb1476005400d80ab014e01fc016801b0156014c02b802f108600541a5811d10f2030c128407f805a0d2c00a801b0156014c02b802f108622a408e887905ca09e40d1873f0e863bcc375807f1ef22caa03fc53d0ea612bc074830b111d01f62718db0805b286c00d80ab002a029c02b802d002a10cc00d80ab00a600bc421811d10f209444368283043e060434e86ef0e621a6c541402d802a006c055805300ae00bc421811d014e21e40168b2b03063dec03e86fc805b014c02b802f014211d40c28eff012e12bc18583690059015e00a80570d7628ec00d80ab00a602e403f808d00ae0054053886d01322caa03fc01b015602e442180570d76005441b807f153502e602b86bb002a014c276801b0156224c06e80b9099602644d340b9802a015c35d8a3b002a21e400a805700a6006c05584ed186e02e41a4827904a203540f281cb030208545e084b081bb30dc05c86bb0692002c0898a3b0d76037449f86d51401037613c80d584a218240ac40b9803602ac01c8b2b014e20dc43c8183096207945bf405780a6006c05580151436015c4218a7300fe0234595801b0156210c00a8a73111a286a046d12702260c6c06e808c80ff006c055884300a613b400a838b14da1ee403d81590a1614241d681af072a08940f28e7480af005400d80ab01ce015a03cc0a7073e072c6d84057803602ac00a80a710f20ccc50d821f086629cc02b825103022ab454186ef0d3641ba02bc01510f2005402980391656286c05b8183003602ac053807d0e1e0aaa029c01b002a00a653e86bb154d005600d8015222a0d04313801506ca038c231801b222a0d0435b85090c2e0a445cd80b90692280c54b8a8f036e00a455882d712fe3c145304029865e2a742a383950f2e1e843b08747081a430c11c836c802b005400d80ab0052132c03c8a61005e15fc4218603148a1efc4ef4029802a006c0558029005e2ae42bf88430c06183c2ba804f00a602cc02b87bf100a28c202bc80513fd014e00d80ab005e210c4688991132e0b94354404f935e29e440289048053005400d80ab1232014c53e82e5146a2a5c4218a0304c21cfc3a08ef30de23de434e89c106ea25fa00ac01b01560054265807914c20d5c2bf8603148a02dc7bc89f70e02295c3898057103e277a00ac0150052013c06a853b0ce215fc301860f0aea039402b807f020e252c4e88a3105060b5c0e583b8820f041c7bc86fd0de2451c3df89fe820f1efc49e407f937e26444cb892f05ae01fc8a340e589da041c072894b145628c423383010a99041e4df83730eb624ba072cf7913ee1bf44ba915d15290356027801510da00a400d89c1146a02667bc8ef3097d013e00a8029003629f42bf860f0aea26bc4b28a1b10ea29e200ac0290036005405084af061609d404c89c1146a0dbc2498a8e802b02ac34f8015152e270418c8a34802b13b429d867102a615fc13a804f1042183c1858c9309ae29b400a81a11e56123482a82bd009a01a42ec85ea8173006c53e404f84ea0c2c29d8139027e0af40d0819b0a16058c0b283b28053006c55c8103113216447bf900300523f0432f8603015e02e4107812b00da) (ReplayFast.packedGroup 6 0x210c1cf8799140d00ae004802b09ee43345328a991086281c1cf827d039638ea016c00914ca005415c402b80121074866802b14ca2aa400a8283001213dc552802d0e1228e2016c363018212a417e82c1071e0344289850904521e1a015c00914ca271455480090c222a92014c27d22f5008e00489c4803f0024503401980122a4200ac0092315004e0048a6480172a04004c0150012024400c40098016004c3f7800b002a020c009802900460604048801f0012269453388f913be0cdc0168323032e03c4075802f163d004e0058013003e007400a809d14c1004e00f80150122004c0158043003e0712021c015003e024447c402d802a0baa014c0a307f5008e00f801312b1007e0058015005200b434d801f03020cd42a487950f2e1bc434e8355050642dc3988603043a008c026401f805a00a400a80130016007c5a88043003a24ba021c01300161fbc4964029805a00a402180150122004c46140438306005419a81eb0422152407c80ed0f2a00be3e68ef30d360d6c83f9087220620640de80b4803f00b400a8091003e010c2a4402d802a00b45b8802e8087004c02b88bc805b004c027401f865a004c00a924505ca16aa009c0090026074c00581250026007c15089a5002600a600a9224803f004c005800903a60494014801f00261d3c02140298026005400f82e5065a0e6a00fc029002a15243ca87cd1de6002c004801303a6205c4f5801f054200540508475024a26bc83f910308a20aba00fc00900522a0a009c00b002a02440098083024a2342009c0150122020c01780130016205c13588e080270054014813a80170054009800b00a62dc402c8029005a014c00f8013001600544018a1a80a7007c0294059803e252a016c01f0059015e3cb87a10de21d1c34e881512c9007e00f8359002a032200fc009005e074c009800b051a005400f81810d3a0cd437788431412087c5dd9168803f013c00f8009005e43b40e9401f805e004c005800915060d2c00f402f8012247c00a80908027004c4cb8013002a024406289a500b2015c0178013002a24bc102869c80b3005404880c50026269402b802f0026005402c8029135d016630686f680af004c026c01501dd00be0218013809a004c265801500ae00bc009804d00ae252c1ad80290996007c50d40578026014e00a8186809b00b4009c0150026013400a8091018a002448f8a6715ba1a72026c01500260134027c0091305013600a80130099007e196801e809b00a41ab8015012203140048a83123e299c19682e50135010e00489c6805f0c8c34e402d801228ea00fc0150ff5002600a8009003e010c00c4009801208cc00489a5005a005404180910012007c4218e250e1623e2016c009003e2912015c01502aa23e2004c015005600bc1728009088a20cc6f54009802a00ac131815100120a3400f869f005a062c1b38f7f157216447e0860f108602b2016c02f002a00b4015402f8056054400f804d15722194027402b805600540178ab901162462017c015003e010a015c02b002a0244041808b06820a34421802e8057007c00a802b00ea2412015c01f002a2e6c015400980a60054041834106ea002400a802d805a2002029c01501060a34421834101160dd40488009005f234405989190c0615fa004c015010600bc0048ab900a50026338853b03121a7c2438f5109c6134c20b841900be002409085c323a21122029c0150122007c027404d802a007c0458a7c805f007c00a809d14f900ae0158904805b0d341834029802a43b4041401f8fc6005400f84b70105007e01488af037600b41b080150106027423a83411086023c8c9866b18b6126c301802f0996007c08d89dc805f00bc4a48b35127500be0268056805b00548548110803f0054041801f06c2099c4c34029802a42a4015401b8a1e006a012c57f0c1e054c29d85dd0bb20be41d9401b85b21cf200ac015003642640178019004a210c4ef8015003642640178019073e00941bf82d521da256447c802900a647fa014c01b002a426401790ed00320e7c012802910860dfc03588f912b211d407480f5049a138c2708383205605ba014c01911f225640168db101ea138c52e4025804a005484c8019003600bc1cf90ed00520b9c34e80f300a71bcc375801900a6048c271815f00c605ba029cd431a8a082c0af402d9b62350c27181228053006c00a9099005e006442188e105060b640e583b900fa245a012c01b002a4264017847500320e7c8768843029a0dfc6d48db100d6024c346835d004a18ba00dc01b0052005484c891903a643b44bf801914c21a743778ef300b2006c0148015213224640e990ed12fe0064530802d10861fbc029402d8052006c00a90991232074c876897f0d3a1bbc779802d00b33dec4e0402d84a600a400d8015213224640e98019108611d40a1837f03da03f2014c029002a00b48768361115e006c0dd8475096e0d04159808f108619ac8c9849b18b6180c02c89dd0996046c4d14059809a252402bc8eb00a72a144e7404d9676280a016c029002a1f8c0f98015115e006c48c4029a132005600a801b005200b401780570032210c43c80a7018e0e7c13e81cb08d238ec27481ae805b006c00a802900ae1aec01684ed0692013453383ff0442091417782511656169c0e08291035e11a443785470256))) (q (q (ReplayFast.packedGroup 6 0x2c1a02ec04d0f1600cc00c850116223da2028c0611d063644280805100ba177410140658056002c16f815100260bcc1418061017a400c01786e122c600cc30191a50f961e6400f406180c2013c2548ad701820aa428480df02950186129827b03da2e1a00ec0070046007402dc53d017a309200ec00700460074027802d0016015c0f6827b1b7900b600380230e96004c16d8e33008e0cd4079818122ae00b400f80870fde013c10f81cb060500b68ab801f0e96004c7198047066a03cc36d8f7f0b22400c7e0804f0c06197c057812b06a22bdc393872b0de21c74389819300c208d47d34007805a001a020c6ff0e52015c164402da0fa004c16d8283025a0d4c016802f1ef61bfc39482c900ae2c5c0b08046805b004c16d8283025a0d4c3f1804701e60cd47808f7b0dfa1bfc38e872900c207e41644007800600b400382df0692010401586c30dfe3bcc394873f00b609ec13e804f1736007a02dc12d05be0d24045836d009e0bd40bf4041a22a01040274007825a000c16f8349005e3dec37f8ef30e521cfc003805b06da0bd4164808d00ad016e001805b00c709f400f405b800600bc09682df04f6013c560805b0522180c0e084dd044200aa02dc01900ca019a003cf7b1de61cfc09682df06920dc42508c67000e2f8408c832f0056078c3018257008e007c110804f164a218413885d31419010613d805a805b000c009832d025a0b7c01686a500f6018c020871880f70b7c07480f301ee011c019852f10ca17c4015801f080642fc13c865f088a013a031c7db0f76004c1968283025a0b7c1a480630dd21c9c3a08157059207fc1d3406380260cb4141812d05be1bc438e829d053207242ca80630056445403d804f0bae1cfa031c2df00c642fc331864880f7445413a8865009e0c5c019826119ee007c2b08046805b000c009832d050604b416f8349030600bc0438f7b005a1bf437f8ef300561c7436387290e7e0b241d3807b03fe3c0203dc0e901e603dc02380330a5e398c2f886430462007a038c071078605ca039c567078500d684c835d06fa0c3c7d4803500e611ec1bf8fa90ab61a3406d8fcd0c6101ce01b8072806b0dfc7d4808f06ba0df418682b3214e3c94834847b213e447401a86850d1a1a2c2778149084218bc318861501260024048807918a62cdc03e846500f501f603e83d707a2366a049c4730c820512048c14906223eec6a0408f86ba0acc79290d5024500d60ec8faf006a036a046c34d05ea0cc4197832d008e007c0098817086219f402685f708263dec0968b270e021bfc01586d30e52088433682cd0592070c0e088610d4e078c2e985cd08c6116a045d115088a00ac32f882505ea3f3a02dc34d009e02dc7bc87011de61c4c39f83a705ee015c12f404580b601144a740899d563acc1e78cea8077187c01d40878d3600ba042c3f31c9d020e16e82d911e101e603c863f07ee078203ecda51b460f2c6ce407b826204b44dc40798c7e01e41ec83cb19f501e667983d31d8101be23f806e80eb02dc847881080df0edc094406b8cbe2082033c35b190e06a2031c2e501ee2c72030c28301e6457a02fc04706620d245e3802280b316742d18630802f059c00b40499dca1bbc379871f1de60e4c132818300a600440178019001a004c34d907f210e0e541cb84bd0092104c058829d02661ce43668637090900461c9826510aa00641ca803280130024008405780122fca029c009114d013e0048a38809b002454c404780122602020c0090d7900ce0048aa080570024552402180122472003c34d05be04b42a78f7b05ea3f72001c0091502001c0298009008229cc5408033135e001c0278a6b08f6013448284ef14f2000c3ba877b005600840958fc1150501060048a8100662b8c4d74033809a24140048041150619a41a980071502090c019404186a612f40a08007009e29ac02389050d861bfc36883b70081000e0278a6b14f2000c23f83950b022592020c0091502131c23f803389de29e2003c009213e2a02002c7d70e061f5436980b70c1a20441de8460800700140048a8101420f24001852b000e43145ea8558800f0024540852b0142110428a8558800b0024540852b14e629e48718a830042439c53e400380122a04003800300ae001453582bd00de1eb402084f9225d00160048059135e015c53e8003000e0014540852b057a0fc43d68a790066042c0698905015e04bc7ec8a83035a1bfc368802a80af0024540852b0a6a015c2aa40598012172c54040578012139c540405389ce29f2027c0091f522a02010c009083a2a0423d804f135e41a40268a1b002218340048a811e06172c535896501ea0082027c00908fe104c20e869b150211ec0c187350efa4334008812f00563c0c535404780122a0423d8537213e43c403084fb14e629e423f800914d62a045a78a1b030612f40238413016e11941db8c690b05013600490cd1501010e1988fe519ed00be0048aa8805711fc565400d801243340068aa500562714004834d14ca005485f8283026a2b7c32f86ff088a1ca45f982c88057040c46e400d80124334015804314ca2a944c08aa915322a8407d800d005a2712006c00914ca210c503800d005e0e7c13e81cb1aa605b433487228087002401590cd14ca26045548009154a2a8423f869b03020a52017c00914ca) (ReplayFast.packedGroup 6 0xc006837f004e00f401b802b003e40a4007802d006600041b580111a9200546a3400f804e00c47dc4003804e0034014800f06fe00641b58002803b0dac008400d8076009c01b802f0019006e02380272439004e00280130069005e00d8016803300ec00e8018803f00ec6e88dcf002a373200dc01b002a007c75a404b9bbe00546f0401b9d5e006c75440219c6218ba00ec01d002a008466e401d99b6007474640499aea35cc00a8d7080031eb4000404789ce0002022c4710001010e2ad800080831564000403f8a52000201ec4fd000100de2778000805f00dc01e4029805e00a201ec03d01b500ee23d800080330064747402980523b1a00cccdf00323a4a011c007004637ba01cccb9003e330201ac0211be500ce3468584805f00bc00a801d19e900be67e80211d8500160028cbc805b37e470780151c0900ae015802d1be600546ff402d803e006c6f640179d723aac00b8eb2805737ec6f780171c1100a668180191da5009e27c8000804b0b8404140059c1237bc1ed800480471194002402187b2001200fc3d7000900761e9800480370f440024019879e001200bc3cd000900561e5800480270f740024011802215ca007c00f000900460a88044801f02246748ce707a63aa2006c0590761002e20580790009001e1ca8005800a41f4527800d0016001c34e896c801b4264486400b801e1bbc7799099001623cc3a580111199002e0078a4f001a0bb43a584bd213204c4005400d801e0034526874b213229341768fbb0015004600c9099006a3de4473400f8dde3bcc00c9099121a003c11f8f7b136d003e84c890d05b6001c4b68335151a209c0068a8e800b00145354007800a29ac00c847b216241cc19e90790ab60dfc0b8907d09de1a3400781ed14d100160028a930032420400b801300320d2423d90cd21ca25b47848007121a004416f804306da2884545873f104a1c3439289511365001e29b84e7000e005200bc01104f6288a00ac6711092135a009c005152500460028a93169e0062002c005001b447400c40058032427c00c800d000a00440048ae31199004600c84ef08f60d3c1748a8d136e41a42e58a2312da09ec0214005800a2434006d0cd0031001600c801112da0d6c006833105d22a3c23d86c3025e209437e924304f61bc45468a230a4e13bc00280070c9e009c25a4011a162003617489f1065e09f44128a8e8017052482b40078a1648aa000c01d0016001c0108001001a0b74177801500221e342688175003e00ac210801904fa1dc2008c02305de002c16e8017003e101c02681bf02ca0eac008801900263ab200bc2ef00160b7413e805f005613b4741401583620b0417e80c105520364068831d061e08a423a90c8802713b427b802b00de00ca006c00b001a3cb4026805705ba3cb408682ef02ea004484d8b111cd900360058047001a008c027833101310036080800b009e00bc0068113005618348c187d50e26013c1a4805705ba09ec5818f9a801b06040278033005e1834122802b0cee460c20987d5009a1c4c0e88ad3003d000600e8007001a0002002c48303822182000c0210056001400d911500160094421804d004200ac2c58023008e004c0058349005e103c00c84650826021c276818105060cb400a80531ba600b4019800101d203b400b812b210e1bf437f86f10d8e1cd439491f30e920b2403b866103ce08f200bc487044613b40bb8179005201a403680bb017e03340548017051219cc186839880031194209825303020a0c1968349243201fc02486ef0dea0734106820b1de61cc43ae876507c62bb40d4842f2186012c09985e1000100b6141914707720e5437a820d04161d741f24029844605dc62b807306160412012c013003e00b4014401b8016013c00d801f04f2015c6318dbc803700140098843003613b4023800b10ca0094338803315d21a3a00dc04d009e13b4023801300160d24017860d0036044c896805b0a7a449c09e80330a660c2c18b831b015203ec02b827b170e355c732816d007602048e4803f01c1006e3068413008e008c20786d908ca0062002c00b002a004c1a480390046006c01784ed0082013c0288843013e165c536804d01b6142c284860d0826118c00280750d5e04ac035405183060a0c1c4801e8083004c358801f04fa072c71d802d9ffa485482882a28037002c88a804f04ea13b40a980250ce20c2c18b8697186e01c41209055239100360098283003a002c00a8349000e008425e800d0036008c09a802d00a2013c0208f7880a312f41a086b703ee1114289865f03321d241948032805b04d40c18283065a0d2401780870cd21d8c71f86030e4e1cb436387030efe08748448f0d015e096c019804f033e0c2c139401b8026025400f801b033a00bc33484bd009e09e4382860d186215f4614401b8db63dfc2c8804f0c06197c00d401d800e42640104007805a002c16f800700460074015813100a2011c02e802f00c207a40094061808e0cc4030866902620b7c30182910032018c306804e80c7030413881e3076e422c167406185be0d248c187d30fb21ca43a38c2b06da015c371806280bb0cc401581310692164436d865f06ee013a028c02b0262002c16f815100ca1e2c25381170066007c13e805100ba11e411b82910bba17940e786030c02141402c802f167e)) (q (ReplayFast.packedGroup 3 0x48743408687007e00341bf803d0082144c44d82ad16de00940258de2800f009c023800d000e002c3c98202800f00340138047010a00aa000c007004e011c00087931c9e080a003c01b0003009c01d8001001a01240038011007a0024006859f05d23ac2003c047001e009c01b8a9d000e2a5a008c03b001a0dfc0138047006e003c538802314ed003e01e81310011000e013802a800300ec0018047063e000c01e8009001a0dfc01380370032005c814800f0066000400e8011049e3784213859f002a378a00ecd651ac200546b14019800600646e8800d06fe009c01e80370056352c814800f005a00cc000801c8033) (ReplayFast.packedGroup 1 0x1d8043008e009c006803b00021a34001800500aa0082001c0010d1a00340014005800a004c01c40038076000a000c001008a00040038047004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29055 : (runProg 6 (evenMask 217) (s29055,get4 s29055 0) p29055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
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
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h27 h39 h44 h46 h47 h62 h72 h80 h88 h91 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29055 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z996 20),Z5493,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1860,Z6440,Z1860,Z1860⟩,⟨(R Z2785 u126 126),(R (R Z7457 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4552,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,(R (R Z5745 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u45 Z2089 45),Z6596,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z3086 124),(R Z7635 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z488,Z5005,Z488,Z488⟩,⟨(R u29 Z1476 29),Z6068,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2290,Z6860,Z2290,Z2290⟩,Z3464⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5185 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z6300 u16 16) u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2517 113),Z7307,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3721⟩⟩,⟨⟨⟨Z35,Z4210,Z35,Z35⟩,⟨Z1065,Z5544,Z1065,Z1065⟩,⟨Z1927,(R Z6470 u88 88),Z1927,Z1927⟩,⟨(R u120 Z2869 120),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4687 u62 62) u126 126),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1336,(R (R Z5845 u62 62) u126 126),Z1336,Z1336⟩,⟨(R (R Z2159 u44 44) u46 46),Z6656,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7670 u44 44) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z507,Z5058,Z507,Z507⟩,⟨(R u93 Z1495 93),(R Z6124 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z6991 u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3568⟩,⟨⟨(R Z721 u80 80),Z5240,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1736,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R Z7363 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4336,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z5601,Z1128,Z1128⟩,⟨Z1972,Z6504,Z1972,Z1972⟩,⟨Z2942,(R Z7510 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z334 72),Z4912,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1370 27),(R Z5982 u88 88),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2205,(R (R Z6787 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3318,Z7735,Z3318,Z3318⟩⟩,⟨⟨Z551,Z5104,Z551,Z551⟩,⟨(R u93 Z1532 93),Z6178,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2433 u103 103),(R (R Z7173 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5301 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1813 u103 103),Z6351,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4432,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1170,(R (R Z5641 u62 62) u126 126),Z1170,Z1170⟩,⟨(R (R u39 Z2003 39) u47 47),Z6552,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u27 Z3012 27),(R (R Z7571 u44 44) u88 88),(R u27 Z3012 27),(R u27 Z3012 27)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4964 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 (R u20 Z1421 20) 27),Z6016,(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨Z2270,(R (R Z6822 u44 44) u88 88),Z2270,Z2270⟩,Z3375⟩,⟨⟨Z593,Z5141,Z593,Z593⟩,⟨(R u93 Z1583 93),Z6242,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2496 49),Z7238,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3672⟩,⟨⟨Z934,Z5442,Z934,Z934⟩,⟨(R Z1840 u44 44),Z6410,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2688 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1000 20),(R (R Z5508 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1866,(R Z6450 u88 88),Z1866,Z1866⟩,⟨(R u39 Z2804 39),(R (R Z7462 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z267,(R (R Z4582 u62 62) u126 126),Z267,Z267⟩,⟨(R u93 Z1299 93),Z5760,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),Z6608,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3093 124),(R Z7641 u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z495,Z5012,Z495,Z495⟩,⟨(R u29 Z1483 29),Z6080,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R Z6865 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3521⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5211,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6308 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z7314,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4227,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z5553,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,(R Z6477 u88 88),Z1940,Z1940⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7489 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z292,(R (R Z4702 u62 62) u126 126),Z292,Z292⟩,⟨Z1348,(R (R Z5868 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2176,Z6674,Z2176,Z2176⟩,⟨(R Z3232 u47 47),Z7688,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨Z511,Z5063,Z511,Z511⟩,⟨(R u93 Z1499 93),Z6132,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3575⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5258,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1756,(R (R Z6328 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4363 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),Z5608,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,Z6520,Z1976,Z1976⟩,⟨(R (R Z2967 u60 60) u62 62),Z7522,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u72 Z380 72),Z4923,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1381 27),Z5990,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6794 u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3325,(R Z7748 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R Z561 u91 91),Z5109,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z6198,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47),(R (R Z7193 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47)⟩,Z3620⟩,⟨⟨Z883,Z5420,Z883,Z883⟩,⟨Z1818,Z6366,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4463 u62 62) u126 126),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1190,Z5708,Z1190,Z1190⟩,⟨(R u39 Z2035 39),Z6571,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u27 Z3018 27),(R Z7576 u88 88),(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨Z459,Z4970,Z459,Z459⟩,⟨(R u20 Z1430 20),Z6032,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 Z2276 124),Z6830,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3433⟩,⟨⟨Z600,Z5148,Z600,Z600⟩,⟨Z1606,Z6262,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z7242,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3680⟩,⟨⟨(R u27 Z953 27),Z5458,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1847,Z6416,Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4183 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1004 20),(R (R Z5519 u62 62) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1870,(R Z6455 u88 88),Z1870,Z1870⟩,⟨(R u120 Z2817 120),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4615 u62 62) u126 126),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1310,(R (R Z5781 u62 62) u126 126),Z1310,Z1310⟩,⟨(R u109 Z2128 109),Z6620,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7645 u44 44) u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z499,Z5023,Z499,Z499⟩,⟨(R u93 Z1487 93),Z6088,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3539⟩,⟨⟨Z671,(R (R Z5220 u62 62) u126 126),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6312 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7332 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4247 u62 62) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,(R (R Z5570 u62 62) u126 126),Z1096,Z1096⟩,⟨(R Z1948 u46 46),(R Z6485 u88 88),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7495,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4731 u62 62) u126 126),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1355,Z5960,Z1355,Z1355⟩,⟨Z2183,(R (R Z6779 u16 16) u80 80),Z2183,Z2183⟩,⟨(R Z3258 u128 128),(R Z7696 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u27 Z522 27),Z5072,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u29 Z1503 29),Z6146,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3589⟩,⟨⟨(R Z772 u80 80),Z5268,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1762,(R (R Z6334 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u49 Z2576 49),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4386,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z5616,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1987 39),Z6536,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2976 124),Z7533,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4935 u62 62) u126 126),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u27 Z1385 27),Z5998,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨Z2235,(R Z6806 u88 88),Z2235,Z2235⟩,⟨Z3333,Z7770,Z3333,Z3333⟩⟩,⟨⟨Z565,Z5117,Z565,Z565⟩,⟨(R u29 (R u27 Z1564 27) 29),(R Z6208 u44 44),(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨Z2472,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2472,Z2472⟩,Z3637⟩,⟨⟨Z926,(R (R Z5429 u62 62) u126 126),Z926,Z926⟩,⟨Z1824,Z6378,Z1824,Z1824⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7426 u16 16) u80 80) u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3882⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4518,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1197 u88 88),Z5719,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2070 120),(R Z6576 u44 44),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z3031 124),Z7582,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z470,Z4980,Z470,Z470⟩,⟨(R u124 Z1458 124),Z6046,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2281,(R Z6841 u44 44),Z2281,Z2281⟩,Z3452⟩,⟨⟨Z607,Z5158,Z607,Z607⟩,⟨(R Z1629 u16 16),Z6272,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2509 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3688⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5471 u62 62) u126 126),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1852,(R Z6424 u44 44),Z1852,Z1852⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R (R Z7446 u16 16) u44 44) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1008 20),Z5536,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 Z1906 109),(R Z6462 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,(R (R Z7475 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4666 u62 62) u126 126),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1328,(R (R Z5809 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2146,(R Z6632 u44 44),Z2146,Z2146⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7661 u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z503,(R (R Z5045 u62 62) u126 126),Z503,Z503⟩,⟨(R u93 Z1491 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R Z6952 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3551⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5234,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1729,(R (R Z6316 u16 16) u80 80),Z1729,Z1729⟩,⟨(R u113 Z2549 113),(R Z7341 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4316,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,(R (R Z5579 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1963,Z6496,Z1963,Z1963⟩,⟨(R u49 Z2907 49),(R Z7503 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z328 72),Z4907,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1359,(R (R Z5972 u16 16) u80 80),Z1359,Z1359⟩,⟨Z2187,(R (R Z6783 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3263,Z7706,Z3263,Z3263⟩⟩,⟨⟨Z542,Z5095,Z542,Z542⟩,⟨(R u93 Z1527 93),Z6156,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R Z7100 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5279,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4414 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z5624,Z1158,Z1158⟩,⟨(R u39 Z1996 39),(R Z6544 u44 44),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2988 124),(R (R Z7551 u44 44) u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4955,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u27 (R u20 Z1415 20) 27),Z6006,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨Z2239,(R Z6818 u88 88),Z2239,Z2239⟩,⟨Z3351,(R (R Z7781 u44 44) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5125 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1568 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z7216,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3644⟩,⟨⟨(R Z930 u84 84),Z5434,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1831,(R Z6402 u88 88),Z1831,Z1831⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4534,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1203,(R (R Z5736 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6584,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R Z3051 u91 91),(R Z7612 u44 44),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z476,(R (R Z4989 u62 62) u126 126),Z476,Z476⟩,⟨(R u29 Z1471 29),(R Z6056 u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2285 124),(R Z6849 u44 44),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3458⟩,⟨⟨(R Z614 u80 80),Z5172,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6294 u16 16) u80 80),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3710⟩,⟨⟨(R u20 Z992 20),(R (R Z5479 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1856,Z6432,Z1856,Z1856⟩,⟨Z2770,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2770,Z2770⟩,(R (R Z4115 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z997 20),(R (R Z5497 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1862,Z6442,Z1862,Z1862⟩,⟨Z2787,(R (R Z7459 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z244,Z4553,Z244,Z244⟩,⟨(R u29 (R u27 Z1255 27) 29),(R (R Z5752 u62 62) u126 126),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u45 Z2090 45),(R Z6600 u128 128),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3087 124),(R (R Z7636 u44 44) u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z489,Z5006,Z489,Z489⟩,⟨(R u29 Z1477 29),Z6070,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),(R Z6862 u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3465⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5192 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7308 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4212,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1931,(R Z6472 u88 88),Z1931,Z1931⟩,⟨(R u120 Z2872 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4688 u62 62) u126 126),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1344,(R (R Z5852 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2166,Z6658,Z2166,Z2166⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7671 u44 44) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z508,Z5059,Z508,Z508⟩,⟨(R u93 Z1496 93),Z6126,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R Z7016 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3570⟩,⟨⟨Z722,Z5241,Z722,Z722⟩,⟨Z1737,(R (R (R Z6323 u16 16) u44 44) u80 80),Z1737,Z1737⟩,⟨(R u113 Z2554 113),Z7364,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4344,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,Z5602,Z1139,Z1139⟩,⟨Z1973,(R Z6508 u44 44),Z1973,Z1973⟩,⟨Z2946,(R (R Z7511 u88 88) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z340,(R (R Z4919 u62 62) u126 126),Z340,Z340⟩,⟨(R u27 Z1374 27),(R Z5984 u88 88),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2209,(R (R Z6791 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3319,(R Z7740 u128 128),Z3319,Z3319⟩⟩,⟨⟨Z556,Z5105,Z556,Z556⟩,⟨(R u93 Z1534 93),Z6182,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R (R Z7188 u16 16) u80 80),Z2435,Z2435⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5302,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1814 u103 103),(R Z6354 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4436,Z141,Z141⟩,⟨Z1172,Z5642,Z1172,Z1172⟩,⟨Z2030,Z6554,Z2030,Z2030⟩,⟨(R u27 Z3015 27),(R Z7572 u88 88),(R u27 Z3015 27),(R u27 Z3015 27)⟩⟩,⟨⟨(R u65 Z446 65),Z4965,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1424 20),Z6020,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2271 124),(R Z6823 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3378⟩,⟨⟨Z594,Z5142,Z594,Z594⟩,⟨(R u93 Z1593 93),(R Z6246 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z7239,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3674⟩,⟨⟨Z936,Z5454,Z936,Z936⟩,⟨Z1841,Z6412,Z1841,Z1841⟩,⟨Z2705,(R (R Z7436 u16 16) u80 80),Z2705,Z2705⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4163,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1001 20),Z5510,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1867,(R Z6452 u88 88),Z1867,Z1867⟩,⟨(R u39 Z2806 39),(R (R Z7464 u16 16) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4583 u62 62) u126 126),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1304 u91 91),Z5768,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2116 109),Z6610,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3094 124),(R (R Z7642 u88 88) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z496,Z5014,Z496,Z496⟩,⟨(R u93 Z1484 93),Z6082,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),(R (R Z6868 u44 44) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5212,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6309 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7320 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4231,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R Z6478 u88 88),Z1943,Z1943⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7490,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z293,(R (R Z4703 u62 62) u126 126),Z293,Z293⟩,⟨Z1349,Z5875,Z1349,Z1349⟩,⟨Z2177,Z6676,Z2177,Z2177⟩,⟨(R Z3234 u47 47),Z7689,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z512,Z5064,Z512,Z512⟩,⟨Z1500,Z6136,Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3577⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5259,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1759,(R (R Z6330 u16 16) u80 80),Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4364 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),Z5610,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1978 39),Z6526,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7524 u44 44),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u72 Z383 72),Z4926,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1382 27),Z5992,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6795,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3326,(R Z7750 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z5113 u62 62) u126 126),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1555 29),Z6200,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u47 47),(R (R Z7194 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u47 47),(R (R (R Z2459 u16 16) u46 46) u47 47)⟩,Z3632⟩,⟨⟨(R u20 Z894 20),Z5422,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1819,Z6367,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4464 u62 62) u126 126),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1193,(R (R Z5715 u62 62) u126 126),Z1193,Z1193⟩,⟨Z2041,Z6572,Z2041,Z2041⟩,⟨(R u124 Z3026 124),(R (R Z7577 u88 88) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z460,Z4973,Z460,Z460⟩,⟨Z1451,Z6034,Z1451,Z1451⟩,⟨Z2277,Z6831,Z2277,Z2277⟩,Z3434⟩,⟨⟨Z601,Z5150,Z601,Z601⟩,⟨Z1624,Z6264,Z1624,Z1624⟩,⟨(R u113 Z2506 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3682⟩,⟨⟨Z981,(R (R Z5462 u62 62) u126 126),Z981,Z981⟩,⟨Z1848,Z6418,Z1848,Z1848⟩,⟨(R u113 Z2720 113),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4184 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1005 20),Z5532,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6456 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2818 120),(R (R (R Z7470 u16 16) u44 44) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4616 u62 62) u126 126),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1321,(R (R Z5788 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2133,Z6622,Z2133,Z2133⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7652 u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z500,(R (R Z5027 u62 62) u126 126),Z500,Z500⟩,⟨(R u93 Z1488 93),Z6090,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3540⟩,⟨⟨(R Z692 u16 16),Z5221,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1712,(R (R Z6313 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R Z7334 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4248 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1098,Z5571,Z1098,Z1098⟩,⟨Z1954,(R Z6486 u88 88),Z1954,Z1954⟩,⟨Z2893,Z7497,Z2893,Z2893⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4732 u62 62) u126 126),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1356,Z5964,Z1356,Z1356⟩,⟨Z2184,(R (R Z6780 u16 16) u80 80),Z2184,Z2184⟩,⟨(R Z3259 u128 128),Z7697,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u27 Z524 27),Z5088,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u29 Z1505 29),Z6148,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u126 126),(R Z7083 u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3591⟩,⟨⟨(R Z773 u80 80),Z5270,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1763,(R (R Z6336 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u49 Z2578 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4395,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z5618,Z1148,Z1148⟩,⟨(R u39 Z1989 39),Z6538,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2982,(R Z7546 u44 44),Z2982,Z2982⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4936,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u27 Z1386 27),Z6000,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨Z2236,Z6807,Z2236,Z2236⟩,⟨Z3335,(R Z7775 u128 128),Z3335,Z3335⟩⟩,⟨⟨Z567,Z5118,Z567,Z567⟩,⟨(R u29 (R u27 Z1565 27) 29),Z6210,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R Z2482 u128 128),(R Z7203 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3639⟩,⟨⟨Z927,Z5430,Z927,Z927⟩,⟨Z1825,Z6382,Z1825,Z1825⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3883⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4520,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1198 u88 88),(R (R Z5723 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u72 Z2071 72),Z6578,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z3033 124),(R Z7587 u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z471,Z4981,Z471,Z471⟩,⟨(R (R Z1460 u84 84) u91 91),Z6050,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u124 Z2282 124),Z6842,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3454⟩,⟨⟨Z611,Z5159,Z611,Z611⟩,⟨(R Z1630 u16 16),Z6278,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2510 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3706⟩,⟨⟨(R Z988 u91 91),Z5472,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1853,Z6426,Z1853,Z1853⟩,⟨(R Z2757 u56 56),(R (R Z7447 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4199,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1009 20),(R (R Z5540 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1920 u103 103),(R Z6464 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2831,(R (R Z7477 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4667 u62 62) u126 126),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1329,(R (R Z5816 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2156,(R Z6636 u44 44),Z2156,Z2156⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7667 u44 44) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z504,Z5046,Z504,Z504⟩,⟨(R u93 Z1492 93),Z6118,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z6959 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3563⟩,⟨⟨(R Z718 u80 80),Z5236,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1730,(R (R Z6318 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2550 113),Z7353,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4326,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5586 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1967,Z6498,Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R (R Z7505 u44 44) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4908,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u27 Z1364 27),Z5974,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2188,(R (R Z6784 u16 16) u80 80),Z2188,Z2188⟩,⟨Z3274,(R Z7711 u128 128),Z3274,Z3274⟩⟩,⟨⟨Z543,Z5096,Z543,Z543⟩,⟨(R u93 Z1528 93),Z6164,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2420 109),(R Z7107 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5283 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,(R (R (R Z6347 u16 16) u80 80) u128 128),Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4415 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,Z5632,Z1164,Z1164⟩,⟨(R (R u39 Z1998 39) u47 47),Z6546,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2992,Z7553,Z2992,Z2992⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4957,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u27 Z1416 27),Z6008,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2240,(R Z6819 u88 88),Z2240,Z2240⟩,⟨Z3352,(R (R Z7802 u44 44) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5126,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1569 29),(R (R Z6235 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7226 u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3649⟩,⟨⟨(R Z931 u84 84),Z5436,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1834,(R Z6404 u88 88),Z1834,Z1834⟩,⟨(R u120 Z2666 120),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4546 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1206 20),Z5737,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6586,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u124 Z3080 124),(R Z7614 u44 44),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z478,Z4990,Z478,Z478⟩,⟨(R u29 Z1472 29),Z6058,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2286,Z6850,Z2286,Z2286⟩,Z3460⟩,⟨⟨Z615,(R (R Z5176 u62 62) u126 126),Z615,Z615⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6295 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3716⟩,⟨⟨(R u20 Z993 20),Z5480,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1857,Z6434,Z1857,Z1857⟩,⟨(R u120 Z2772 120),(R (R Z7453 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R (R Z4116 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4148,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z998 20),Z5498,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1864,Z6444,Z1864,Z1864⟩,⟨(R u39 Z2801 39),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨(R u93 Z1286 93),Z5754,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2107,(R Z6604 u44 44),Z2107,Z2107⟩,⟨(R u124 Z3088 124),(R Z7637 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z491,(R (R Z5010 u62 62) u126 126),Z491,Z491⟩,⟨(R u29 Z1478 29),(R Z6074 u44 44),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2308 45),(R Z6863 u44 44),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3467⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5208,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z7309,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4216,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z5550,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,(R Z6474 u88 88),Z1936,Z1936⟩,⟨(R u120 Z2878 120),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z290,Z4691,Z290,Z290⟩,⟨Z1345,(R (R Z5855 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2171,Z6660,Z2171,Z2171⟩,⟨Z3211,(R (R (R Z7672 u44 44) u88 88) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z509,Z5060,Z509,Z509⟩,⟨(R u93 Z1497 93),Z6128,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z7017 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3572⟩,⟨⟨Z724,(R (R Z5245 u62 62) u126 126),Z724,Z724⟩,⟨Z1749,(R (R (R Z6324 u16 16) u44 44) u80 80),Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z7371,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4348,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,(R (R Z5606 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1974,Z6512,Z1974,Z1974⟩,⟨Z2956,Z7516,Z2956,Z2956⟩⟩,⟨⟨Z343,Z4920,Z343,Z343⟩,⟨(R u27 Z1375 27),Z5986,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3320,Z7742,Z3320,Z3320⟩⟩,⟨⟨(R Z559 u91 91),Z5106,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R Z1552 u126 126),Z6184,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u47 47),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R (R Z2456 u44 44) u46 46) u47 47),(R (R (R Z2456 u44 44) u46 46) u47 47)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5305 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,Z6358,Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4443,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1174,(R (R Z5645 u62 62) u126 126),Z1174,Z1174⟩,⟨(R u39 Z2031 39),Z6556,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3016,(R Z7574 u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u65 Z447 65),Z4968,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1425,Z6024,Z1425,Z1425⟩,⟨Z2272,(R (R Z6828 u88 88) u128 128),Z2272,Z2272⟩,Z3417⟩,⟨⟨Z595,(R (R Z5146 u62 62) u126 126),Z595,Z595⟩,⟨(R u93 Z1594 93),(R Z6248 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2500 49),Z7240,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3675⟩,⟨⟨(R u27 (R u20 Z941 20) 27),Z5455,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨(R Z1844 u44 44),Z6414,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2708 113),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1002 20),Z5512,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1868,(R Z6453 u88 88),Z1868,Z1868⟩,⟨(R u39 Z2807 39),(R (R Z7466 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4584 u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1307,(R (R Z5772 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6614,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3098 124),(R Z7643 u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z497,(R (R Z5019 u62 62) u126 126),Z497,Z497⟩,⟨(R u93 Z1485 93),Z6084,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),(R Z6873 u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3536⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5213,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6310 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z7321,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4245 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,Z5558,Z1091,Z1091⟩,⟨(R Z1945 u46 46),(R Z6480 u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7492,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z298,(R (R Z4704 u62 62) u126 126),Z298,Z298⟩,⟨Z1353,Z5919,Z1353,Z1353⟩,⟨Z2180,(R Z6736 u88 88),Z2180,Z2180⟩,⟨(R Z3235 u47 47),(R Z7690 u44 44),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R u27 Z518 27),Z5067,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u29 Z1501 29),Z6138,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3578⟩,⟨⟨(R Z750 u47 47),Z5262,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1760,(R (R Z6331 u16 16) u80 80),Z1760,Z1760⟩,⟨Z2574,(R (R Z7402 u16 16) u80 80),Z2574,Z2574⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4366,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),Z5611,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1983 39),Z6534,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2970 u60 60),Z7525,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z386 72),Z4927,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1383 27),Z5994,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨Z2223,(R Z6799 u44 44),Z2223,Z2223⟩,⟨Z3327,(R (R Z7753 u44 44) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z563 u91 91),Z5114,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1556 29),Z6202,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z7195 u16 16) u44 44) u80 80),(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,Z3633⟩,⟨⟨(R u20 Z897 20),Z5424,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1821,Z6368,Z1821,Z1821⟩,⟨Z2626,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2626,Z2626⟩,Z3880⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4514,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1195 u88 88),Z5716,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2068 120),(R Z6574 u44 44),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 Z3028 124),Z7578,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z465,(R (R Z4977 u62 62) u126 126),Z465,Z465⟩,⟨(R u124 Z1452 124),(R (R Z6042 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2278 124),Z6839,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3439⟩,⟨⟨Z605,(R (R Z5155 u62 62) u126 126),Z605,Z605⟩,⟨(R Z1627 u16 16),(R Z6268 u44 44),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5463,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1850,Z6420,Z1850,Z1850⟩,⟨Z2731,(R (R Z7444 u16 16) u80 80),Z2731,Z2731⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4187,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1006 20),Z5533,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6458 u88 88),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2820 120),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z281,Z4619,Z281,Z281⟩,⟨Z1323,(R (R Z5800 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2136,Z6624,Z2136,Z2136⟩,⟨(R u124 Z3102 124),(R (R Z7653 u44 44) u88 88),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z501,Z5028,Z501,Z501⟩,⟨(R u93 Z1489 93),Z6106,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3542⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5224,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1723,(R (R Z6314 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R (R Z7336 u44 44) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4251,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R (R Z5575 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1960,(R (R Z6490 u88 88) u128 128),Z1960,Z1960⟩,⟨(R u49 Z2895 49),(R Z7500 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u39 Z318 39),Z4904,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1357,Z5968,Z1357,Z1357⟩,⟨Z2185,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2185,Z2185⟩,⟨(R Z3260 u128 128),Z7699,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u27 Z531 27),Z5089,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u29 Z1506 29),Z6152,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R Z7088 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3593⟩,⟨⟨(R Z774 u80 80),Z5271,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,(R (R Z6340 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4396,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,Z5619,Z1154,Z1154⟩,⟨(R u39 Z1990 39),Z6540,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2986 124),(R Z7547 u44 44),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4952,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1413,(R Z6002 u44 44),Z1413,Z1413⟩,⟨Z2237,(R Z6811 u44 44),Z2237,Z2237⟩,⟨Z3337,(R Z7776 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z568,Z5120,Z568,Z568⟩,⟨(R u29 (R u27 Z1566 27) 29),Z6212,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R Z2483 u80 80),Z7204,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3641⟩,⟨⟨Z928,Z5432,Z928,Z928⟩,⟨Z1828,Z6386,Z1828,Z1828⟩,⟨(R u120 Z2660 120),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4530,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),Z5724,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6579,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨Z3037,(R Z7590 u44 44),Z3037,Z3037⟩⟩,⟨⟨Z472,Z4982,Z472,Z472⟩,⟨(R u29 Z1469 29),Z6052,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2283,(R Z6847 u128 128),Z2283,Z2283⟩,Z3455⟩,⟨⟨(R Z612 u80 80),(R (R Z5163 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1631 u16 16),Z6280,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2511 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3707⟩,⟨⟨(R u20 Z990 20),Z5474,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1854,Z6428,Z1854,Z1854⟩,⟨(R u120 Z2763 120),(R (R Z7449 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R (R Z4113 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,Z5541,Z1042,Z1042⟩,⟨Z1924,(R (R Z6466 u44 44) u88 88),Z1924,Z1924⟩,⟨(R Z2839 u103 103),(R (R (R Z7478 u16 16) u80 80) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4668 u62 62) u126 126),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1330,(R (R Z5841 u62 62) u126 126),Z1330,Z1330⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6644 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7668 u44 44) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z505,(R (R Z5049 u62 62) u126 126),Z505,Z505⟩,⟨(R u93 Z1493 93),Z6120,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z6971 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3564⟩,⟨⟨(R Z719 u80 80),Z5237,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1734,(R (R Z6320 u16 16) u80 80),Z1734,Z1734⟩,⟨(R u113 Z2551 113),Z7356,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4333,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,Z5598,Z1116,Z1116⟩,⟨Z1969,Z6500,Z1969,Z1969⟩,⟨(R u113 Z2933 113),(R Z7506 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4910,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1368 27),Z5978,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2189,(R (R Z6785 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),Z7733,(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z545,(R (R Z5100 u62 62) u126 126),Z545,Z545⟩,⟨(R u93 Z1529 93),(R (R Z6175 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),(R (R Z7111 u44 44) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5284,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1800,(R (R (R Z6348 u16 16) u80 80) u128 128),Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4416 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z5636 u62 62) u126 126),Z1167,Z1167⟩,⟨(R (R u39 Z1999 39) u47 47),Z6548,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R Z2997 u126 126),(R Z7556 u128 128),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4959,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 (R u20 Z1418 20) 27),Z6012,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨Z2241,(R Z6820 u88 88),Z2241,Z2241⟩,⟨Z3359,(R Z7818 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5138,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1581 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z7227 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3656⟩,⟨⟨(R Z932 u84 84),Z5437,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,Z6406,Z1837,Z1837⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,Z4051⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4547 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1212 20),(R (R Z5741 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,⟨(R u124 Z3081 124),(R Z7622 u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z483,Z5002,Z483,Z483⟩,⟨(R u29 Z1473 29),Z6062,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2287 124),(R Z6855 u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3462⟩,⟨⟨(R Z617 u80 80),Z5177,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6298 u16 16) u80 80),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3718⟩,⟨⟨(R u20 Z994 20),Z5488,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1858,Z6436,Z1858,Z1858⟩,⟨(R u120 Z2773 120),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z999 20),(R (R Z5501 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1865,(R Z6446 u128 128),Z1865,Z1865⟩,⟨(R u39 Z2803 39),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z255,Z4568,Z255,Z255⟩,⟨(R u93 Z1287 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6606,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3092 124),(R Z7640 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z492,Z5011,Z492,Z492⟩,⟨(R u29 Z1479 29),Z6078,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R Z6864 u44 44),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,Z3496⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5209,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6306 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z7313 u44 44),Z2522,Z2522⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z5552,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R Z6476 u88 88),Z1937,Z1937⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R (R Z7488 u16 16) u80 80) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z291,(R (R Z4701 u62 62) u126 126),Z291,Z291⟩,⟨Z1347,(R (R Z5862 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2175,Z6664,Z2175,Z2175⟩,⟨Z3216,(R (R Z7677 u88 88) u128 128),Z3216,Z3216⟩⟩,⟨⟨Z510,Z5062,Z510,Z510⟩,⟨(R u93 Z1498 93),Z6130,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3574⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5246,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1755,(R (R Z6326 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4362 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),Z5607,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,Z6518,Z1975,Z1975⟩,⟨Z2966,(R Z7521 u128 128),Z2966,Z2966⟩⟩,⟨⟨(R Z352 u103 103),Z4922,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1380 27),Z5988,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6793,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3321,(R Z7747 u128 128),Z3321,Z3321⟩⟩,⟨⟨Z560,Z5108,Z560,Z560⟩,⟨Z1553,(R Z6188 u88 88),Z1553,Z1553⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R Z7192 u16 16) u80 80),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5312 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),Z6362,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3866⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4462 u62 62) u126 126),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1187,(R (R Z5652 u62 62) u126 126),Z1187,Z1187⟩,⟨(R u39 Z2032 39),Z6570,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u27 Z3017 27),(R Z7575 u88 88),(R u27 Z3017 27),(R u27 Z3017 27)⟩⟩,⟨⟨Z455,Z4969,Z455,Z455⟩,⟨(R u20 Z1427 20),Z6030,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u124 Z2274 124),Z6829,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3432⟩,⟨⟨Z599,Z5147,Z599,Z599⟩,⟨(R u93 Z1595 93),Z6258,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2502 49),(R Z7241 u44 44),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3677⟩,⟨⟨(R u27 (R u20 Z944 20) 27),Z5457,(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨Z1846,Z6415,Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4182 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1003 20),Z5515,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1869,(R Z6454 u88 88),Z1869,Z1869⟩,⟨(R u120 Z2815 120),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4614 u62 62) u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1309,(R (R Z5777 u62 62) u126 126),Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6616,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7644 u88 88),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z498,Z5020,Z498,Z498⟩,⟨(R u93 Z1486 93),Z6086,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3538⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5215,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6311 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7325 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4246 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z5566,Z1095,Z1095⟩,⟨(R Z1946 u46 46),(R Z6484 u88 88),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7494 u44 44),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z300,(R (R Z4730 u62 62) u126 126),Z300,Z300⟩,⟨Z1354,Z5954,Z1354,Z1354⟩,⟨Z2182,(R Z6772 u44 44),Z2182,Z2182⟩,⟨(R Z3237 u47 47),Z7691,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z519,(R (R Z5071 u62 62) u126 126),Z519,Z519⟩,⟨(R u29 Z1502 29),Z6140,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3579⟩,⟨⟨(R Z771 u80 80),(R (R Z5266 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1761,(R (R Z6332 u16 16) u80 80),Z1761,Z1761⟩,⟨Z2575,(R (R Z7403 u16 16) u80 80),Z2575,Z2575⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4380,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R (R Z5615 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u39 Z1984 39),Z6535,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2975 124),(R Z7532 u44 44),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4928,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1384 27),Z5996,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2224,(R Z6805 u128 128),Z2224,Z2224⟩,⟨Z3328,(R Z7769 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R Z564 u91 91),Z5116,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1557 29),Z6204,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2466,(R (R Z7200 u16 16) u80 80),Z2466,Z2466⟩,Z3635⟩,⟨⟨Z908,Z5425,Z908,Z908⟩,⟨Z1822,(R Z6374 u44 44),Z1822,Z1822⟩,⟨Z2628,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2628,Z2628⟩,Z3881⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4516,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1196 u88 88),Z5718,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u72 Z2069 72),(R Z6575 u44 44),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z3030 124),(R Z7581 u44 44),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z466,Z4978,Z466,Z466⟩,⟨(R u124 Z1455 124),(R (R Z6043 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2280 124),Z6840,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3451⟩,⟨⟨Z606,Z5156,Z606,Z606⟩,⟨Z1628,Z6270,Z1628,Z1628⟩,⟨(R u113 Z2508 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3686⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5464,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1851,(R Z6422 u44 44),Z1851,Z1851⟩,⟨Z2734,(R (R Z7445 u16 16) u80 80),Z2734,Z2734⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4194,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1007 20),Z5535,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 Z1905 109),(R Z6460 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2822 120),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z282,Z4651,Z282,Z282⟩,⟨Z1327,(R (R Z5805 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2145,(R Z6628 u128 128),Z2145,Z2145⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7660 u44 44) u88 88),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z502,(R (R Z5040 u62 62) u126 126),Z502,Z502⟩,⟨(R u93 Z1490 93),Z6108,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R Z6947 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3543⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5233 u62 62) u126 126),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1725,(R (R Z6315 u16 16) u80 80),Z1725,Z1725⟩,⟨(R u49 Z2532 49),(R Z7337 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4314,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5576,Z1108,Z1108⟩,⟨Z1962,Z6494,Z1962,Z1962⟩,⟨(R u49 Z2901 49),(R Z7501 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4906,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1358,(R (R Z5970 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2186,(R (R Z6782 u16 16) u80 80),Z2186,Z2186⟩,⟨(R Z3261 u128 128),(R Z7705 u44 44),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z539,Z5093,Z539,Z539⟩,⟨(R u29 Z1508 29),Z6154,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),(R Z7095 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3594⟩,⟨⟨Z776,(R (R Z5275 u62 62) u126 126),Z776,Z776⟩,⟨(R u39 Z1770 39),(R (R Z6344 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2589 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4413 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,(R (R Z5623 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u39 Z1993 39),(R Z6542 u44 44),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z2987 124),(R Z7548 u44 44),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4953,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u27 Z1414 27),(R Z6004 u44 44),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2238,(R Z6817 u128 128),Z2238,Z2238⟩,⟨Z3339,(R Z7777 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R Z586 u16 16),Z5121,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1567 29),Z6220,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z7215 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3642⟩,⟨⟨Z929,Z5433,Z929,Z929⟩,⟨Z1830,Z6394,Z1830,Z1830⟩,⟨(R u124 Z2662 124),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4532,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1202 20),Z5732,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u120 Z2073 120),Z6580,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3042,(R Z7605 u44 44),Z3042,Z3042⟩⟩,⟨⟨Z475,Z4985,Z475,Z475⟩,⟨(R u29 Z1470 29),(R Z6054 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2284 124),Z6848,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3456⟩,⟨⟨(R Z613 u80 80),Z5164,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6291 u128 128),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R (R (R Z7300 u16 16) u44 44) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩,⟨⟨(R u20 Z991 20),Z5475,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1855,Z6430,Z1855,Z1855⟩,⟨(R u120 Z2764 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R (R Z4114 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4204,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z5542,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1925,(R (R Z6468 u44 44) u88 88),Z1925,Z1925⟩,⟨(R u120 Z2867 120),(R (R Z7484 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4686 u62 62) u126 126),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1335,Z5842,Z1335,Z1335⟩,⟨(R (R Z2158 u44 44) u46 46),Z6654,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7669 u44 44) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z506,(R (R Z5056 u62 62) u126 126),Z506,Z506⟩,⟨(R u93 Z1494 93),(R Z6122 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R (R Z6975 u44 44) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3566⟩,⟨⟨(R Z720 u80 80),Z5238,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1735,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z7362,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4334,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,Z5599,Z1119,Z1119⟩,⟨Z1971,Z6502,Z1971,Z1971⟩,⟨(R u113 Z2934 113),(R Z7508 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4911,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1369 27),Z5980,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2204,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2204,Z2204⟩,⟨Z3317,(R Z7734 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z547,Z5101,Z547,Z547⟩,⟨(R u93 Z1531 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),(R (R Z7157 u44 44) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5296 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1812 u103 103),Z6350,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4426,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1169,Z5637,Z1169,Z1169⟩,⟨(R (R u39 Z2001 39) u47 47),Z6550,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2999,(R Z7567 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),Z4960,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1419 27),Z6014,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2269,(R Z6821 u88 88),Z2269,Z2269⟩,Z3372⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5139,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1582 93),Z6238,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),(R (R Z7231 u44 44) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3671⟩,⟨⟨(R Z933 u84 84),(R (R Z5441 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1839 u44 44),Z6408,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2682 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4548 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5742,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u45 Z2084 45),Z6592,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3082 124),(R Z7634 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z486,Z5003,Z486,Z486⟩,⟨(R u29 Z1475 29),Z6066,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2288 124),Z6857,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3463⟩,⟨⟨Z618,(R (R Z5181 u62 62) u126 126),Z618,Z618⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z6299 u16 16) u80 80),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2516 113),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719⟩,⟨⟨(R u20 Z995 20),(R (R Z5492 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1859,Z6438,Z1859,Z1859⟩,⟨(R u120 Z2776 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z4124⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29055 ok29055)
