import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s18854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754096684089396) (lf 57349) (lf 57349)) (node (lf 7583834153) (lf 140746884251660) (lf 7583834153) (lf 7583834153)) (lf 1585320401457348688) (lf 3391835)) (node (node (lf 109962438189190) (lf 8456503360) (lf 109962438189190) (lf 109962438189190)) (node (lf 532537) (lf 130856380121168) (lf 532537) (lf 532537)) (lf 1080992019110461608) (lf 107213927465004)) (node (node (lf 221195) (lf 137998239399950) (lf 221195) (lf 221195)) (lf 15503794375) (lf 16443662547) (lf 6420241649148895789096)) (node (node (lf 57728185999397) (lf 140754334285892) (lf 57728185999397) (lf 57728185999397)) (lf 5839167571) (lf 14093884496544902398014) (lf 819749696624312364))) (node (node (node (lf 4630585349) (lf 963869282746941492) (lf 4630585349) (lf 4630585349)) (node (lf 93091568025198314593337364) (lf 1153055654958497812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8929278100447367282850) (lf 3482023)) (node (node (lf 918828891447050372) (lf 963882478899740748) (lf 918828891447050372) (lf 918828891447050372)) (lf 1564843) (lf 59930162339885) (lf 900827140072210486)) (node (node (lf 88255274378863047984037892) (lf 1130533258775068692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 119310502125765) (lf 138554908754148) (lf 810740297540993064)) (node (node (lf 1044928033423917192) (lf 138005219033168) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 119311441748167) (lf 3457297) (lf 1135001672419541036))) (node (node (node (lf 7231862348606289805445) (lf 918834385179476022) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339772698647) (lf 1044925280483409956) (lf 31339772698647) (lf 31339772698647)) (lf 15906676901) (lf 3359103)) (node (node (lf 1543675923) (lf 1135039055949430896) (lf 1543675923) (lf 1543675923)) (lf 4228309039) (lf 9298240007368016167116) (lf 138549404860480)) (node (node (lf 88858040197222780681601030) (lf 140754334023716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13758980235) (lf 135805189939383) (lf 9298059825442386935848)) (node (node (lf 130303739125901) (lf 1130537662861443182) (lf 130303739125901) (lf 130303739125901)) (lf 14564376776) (lf 3424565) (lf 819750796135940142))) (node (node (node (lf 13355835527) (lf 963882476215304256) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 140749837041720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15638257863) (lf 1135014319756378152)) (node (node (lf 5838921751) (lf 1130537656016338952) (lf 5838921751) (lf 5838921751)) (lf 1613893) (lf 7584211053) (lf 1135019264605519939)) (node (node (lf 8486285992611741450374) (lf 1130531062167699512) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8707854107422429315212) (lf 2072827) (lf 7527055302971760164908)) (node (node (lf 855780147877691534) (lf 1153011673687425032) (lf 855780147877691534) (lf 855780147877691534)) (lf 1810525) (lf 3162439) (lf 918829989951537198)))) (node (node (node (node (lf 1204357) (lf 98962489475124) (lf 1204357) (lf 1204357)) (node (lf 3691421747) (lf 738668409583337486) (lf 3691421747) (lf 3691421747)) (lf 1892581) (lf 3440993)) (node (node (lf 11476770955) (lf 918844280784126024) (lf 11476770955) (lf 11476770955)) (node (lf 12416630952) (lf 140753058463824) (lf 12416630952) (lf 12416630952)) (lf 15906726091) (lf 918829992434565166)) (node (node (lf 14765162636) (lf 1130537656418992142) (lf 14765162636) (lf 14765162636)) (lf 1646665) (lf 2007157) (lf 774711501327269928)) (node (node (lf 101716168335525) (lf 1130531063107223622) (lf 101716168335525) (lf 101716168335525)) (lf 1089988771729391762) (lf 2105596) (lf 94563637657644))) (node (node (node (lf 4630683653) (lf 9298239976024551850036) (lf 4630683653) (lf 4630683653)) (node (lf 134702322573477) (lf 9076626829067826954262) (lf 134702322573477) (lf 134702322573477)) (lf 7047258181) (lf 3449251)) (node (node (lf 11745222791) (lf 117654187327572) (lf 11745222791) (lf 11745222791)) (lf 2056363) (lf 132507057873069) (lf 109962102112320)) (node (node (lf 95119098552453) (lf 1130494776001740822) (lf 95119098552453) (lf 95119098552453)) (lf 119310502125705) (lf 1135041812513980596) (lf 8855256902879259574312)) (node (node (lf 11745468587) (lf 138004682965102) (lf 11745468587) (lf 11745468587)) (lf 135804250415255) (lf 3424537) (lf 963864886713696300))) (node (node (node (lf 4764803079) (lf 100062001266742) (lf 4764803079) (lf 4764803079)) (node (lf 93694038668630720082395158) (lf 1107975676206120996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 9003074085041038983332) (lf 3506559)) (node (node (lf 14161207443) (lf 1130494775062216712) (lf 14161207443) (lf 14161207443)) (lf 1564855) (lf 69826572574767) (lf 8456265792)) (node (node (lf 88859811120685952352403462) (lf 137999850012710) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 59928551710789) (lf 1112522164304265398) (lf 9298077839840896450600)) (node (node (lf 129753983303820) (lf 140754334679156) (lf 129753983303820) (lf 129753983303820)) (lf 761883) (lf 3359035) (lf 918829986595995694))) (node (node (node (lf 7305658333200028598407) (lf 112158642372672) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653868811560468630) (lf 1108004267937939512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911015) (lf 94562496806956)) (node (node (lf 118209782145171) (lf 1130504670935449612) (lf 118209782145171) (lf 118209782145171)) (lf 112713432342661) (lf 7584194665) (lf 131948912214083)) (node (node (lf 2751782949) (lf 140754334187576) (lf 2751782949) (lf 2751782949)) (lf 15973564614) (lf 14020088513050675347548) (lf 9297942734051098345516)) (node (node (lf 1071961176664227982) (lf 1153022668803866632) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6241820749) (lf 3342663) (lf 963865984212058158)))) (node (node (node (node (lf 1204359) (lf 900818887158333492) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 1153022669206519822) (lf 12282388627) (lf 12282388627)) (lf 1876131) (lf 3539297)) (node (node (lf 1155085) (lf 963880277863219272) (lf 1155085) (lf 1155085)) (node (lf 499739) (lf 1153055660595642472) (lf 499739) (lf 499739)) (lf 9224444023324234301610) (lf 1135002774548742190)) (node (node (lf 12751913102) (lf 1130494775867523092) (lf 12751913102) (lf 12751913102)) (lf 57729796874311) (lf 68727329415253) (lf 7895990182247599030312)) (node (node (lf 128105521160359) (lf 1130538759688732742) (lf 128105521160359) (lf 128105521160359)) (lf 12544308438262509879316) (lf 3187075) (lf 1135001672419377196))) (node (node (node (lf 11074084997) (lf 918834384642506806) (lf 11074084997) (lf 11074084997)) (node (lf 134702591025301) (lf 1153055655092715542) (lf 134702591025301) (lf 134702591025301)) (lf 7852564517) (lf 3219847)) (node (node (lf 122893) (lf 138546921832532) (lf 122893) (lf 122893)) (lf 8389140541) (lf 139104396091621) (lf 10939433024)) (node (node (lf 99517413499013) (lf 1130512368188047382) (lf 99517413499013) (lf 99517413499013)) (lf 1044953874296258756) (lf 8523800679) (lf 92365419708456)) (node (node (lf 15772016811) (lf 1130533264412213352) (lf 15772016811) (lf 15772016811)) (lf 1108004270019068102) (lf 3309861) (lf 1080958477025542188))) (node (node (node (lf 4764917767) (lf 1080963973644025910) (lf 4764917767) (lf 4764917767)) (node (lf 93696104730989123407757334) (lf 972878685722312742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7047274535) (lf 92369916002344)) (node (node (lf 5704687637) (lf 891787497707888648) (lf 5704687637) (lf 5704687637)) (lf 565315) (lf 16175194343) (lf 109959619084355)) (node (node (lf 100616656707719) (lf 1130534359494672422) (lf 100616656707719) (lf 100616656707719)) (lf 100344827939109294114947140) (lf 7986913337) (lf 1080956277062631464)) (node (node (lf 3154468903) (lf 972854494452875272) (lf 3154468903) (lf 3154468903)) (lf 104576584825608356753915930) (lf 3440961) (lf 1080959575597252654))) (node (node (node (lf 335881) (lf 138546787287104) (lf 335881) (lf 335881)) (node (lf 3825655861) (lf 1153056756886061112) (lf 3825655861) (lf 3825655861)) (lf 1908841) (lf 963864884029186092)) (node (node (lf 963870385950048390) (lf 1130531059214909452) (lf 963870385950048390) (lf 963870385950048390)) (lf 1026930679425286276) (lf 141303419363565) (lf 117656200593475)) (node (node (lf 7046766631) (lf 118760409694235) (lf 7046766631) (lf 7046766631)) (lf 130855441318030) (lf 141304224719085) (lf 7896017206044386557996)) (node (node (lf 385065) (lf 1153055654153191432) (lf 385065) (lf 385065)) (lf 1810637) (lf 3391829) (lf 1080959575597514798)))) (node (node (node (node (lf 1335443) (lf 9298077846437966217268) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 1153056754067488782) (lf 1482805) (lf 1482805)) (lf 1990891) (lf 3211625)) (node (node (lf 13758472331) (lf 1080976068271833164) (lf 13758472331) (lf 13758472331)) (lf 516123) (lf 59930564993069) (lf 98962489499700)) (node (node (lf 1368227) (lf 1130512368053829652) (lf 1368227) (lf 1368227)) (lf 44535120437257) (lf 7852433461) (lf 783718702595293224)) (node (node (lf 128104447385737) (lf 138004279394384) (lf 128104447385737) (lf 128104447385737)) (lf 65426780905495) (lf 3416479) (lf 900814491930394668))) (node (node (node (lf 13221601413) (lf 1080963973643763766) (lf 13221601413) (lf 13221601413)) (node (lf 1098979476296319124) (lf 1153022670682914852) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15638241477) (lf 3441021)) (node (node (lf 5435924489) (lf 1080981566769725526) (lf 5435924489) (lf 5435924489)) (lf 1564735) (lf 132507057627309) (lf 6442999872)) (node (node (lf 8412490009117514285188) (lf 1130537656955863062) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1044953874296242312) (lf 69826975260727) (lf 7527172394363048755240)) (node (node (lf 7315234853) (lf 140754334580840) (lf 7315234853) (lf 7315234853)) (lf 1108003719927611542) (lf 3309863) (lf 810743598894448686))) (node (node (node (lf 11208302727) (lf 963880277192015936) (lf 11208302727) (lf 11208302727)) (node (lf 135801968418983) (lf 1153055656166457382) (lf 135801968418983) (lf 135801968418983)) (lf 7986798631) (lf 918826688060915747)) (node (node (lf 1237015) (lf 138003205914632) (lf 1237015) (lf 1237015)) (lf 1614019) (lf 16040911023) (lf 963882476215304259)) (node (node (lf 127005338427527) (lf 1130511270958104632) (lf 127005338427527) (lf 127005338427527)) (lf 130305886822541) (lf 206716105719864) (lf 1134999473530830888)) (node (node (lf 61026049810471) (lf 1152999579059339272) (lf 61026049810471) (lf 61026049810471)) (lf 1728715) (lf 3195205) (lf 918829987132964910))) (node (node (node (lf 110512261111941) (lf 1135024762163740736) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362543157) (lf 140751985492038) (lf 4362543157) (lf 4362543157)) (lf 128108608430249) (lf 1135001675037114412)) (node (node (lf 3825377289) (lf 1130485979371716622) (lf 3825377289) (lf 3825377289)) (lf 12027736542807803314182) (lf 132507124990184) (lf 8456503363)) (node (node (lf 3825541157) (lf 1130533261996294212) (lf 3825541157) (lf 3825541157)) (lf 7583965261) (lf 1153060609606910172) (lf 819749694476828716)) (node (node (lf 532525) (lf 738667310071709708) (lf 532525) (lf 532525)) (lf 8523604055) (lf 3359063) (lf 1135002772065714222))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918833285130879028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 925737) (lf 140751985016844) (lf 925737) (lf 925737)) (lf 193520556818512) (lf 3318163)) (node (node (lf 109962438189188) (lf 1135039055815114816) (lf 109962438189188) (lf 109962438189188)) (node (lf 466985) (lf 134154915053648) (lf 466985) (lf 466985)) (lf 1049465172316979368) (lf 95661806960675)) (node (node (lf 1220749) (lf 138003205963790) (lf 1220749) (lf 1220749)) (lf 15503909063) (lf 16443662515) (lf 774711499179786280)) (node (node (lf 3825541129) (lf 138001997496390) (lf 3825541129) (lf 3825541129)) (lf 7718215763) (lf 14093884496544365527102) (lf 8855256905078282829868))) (node (node (node (lf 2483134469) (lf 1080962874132398132) (lf 2483134469) (lf 2483134469)) (node (lf 101716973740197) (lf 738672807629848598) (lf 101716973740197) (lf 101716973740197)) (lf 1876069) (lf 3252619)) (node (node (lf 1171471) (lf 9298239989218691383372) (lf 1171471) (lf 1171471)) (lf 2056383) (lf 68726792233005) (lf 963877534855512118)) (node (node (lf 88255274414891845003001860) (lf 1130537656821645332) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 128106595147973) (lf 1135041812513980596) (lf 9297969753449839362088)) (node (node (lf 1044936279962468488) (lf 17181925456) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 119311441748119) (lf 3277079) (lf 963864884700430380))) (node (node (node (lf 1105927) (lf 8855355989767643299894) (lf 1105927) (lf 1105927)) (node (lf 65424767508519) (lf 1062939679261327396) (lf 65424767508519) (lf 65424767508519)) (lf 16443547845) (lf 3383707)) (node (node (lf 10134659219) (lf 1130480481410842632) (lf 10134659219) (lf 10134659219)) (lf 8523341879) (lf 8855504637150434525356) (lf 138546787147840)) (node (node (lf 88859811120685952419553314) (lf 1130504672680280102) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1925323) (lf 135805928259798) (lf 900812292907139112)) (node (node (lf 130303739076749) (lf 1130538762373087342) (lf 130303739076749) (lf 130303739076749)) (lf 1777864) (lf 3359031) (lf 8855256906177794457646))) (node (node (node (lf 11208417415) (lf 112156629106752) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 1044953873154637880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638257831) (lf 783720904101576748)) (node (node (lf 10256777044238822162438) (lf 1130538755527983112) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 46734412161093) (lf 62129856913489) (lf 117653516222531)) (node (node (lf 8486322021408760414342) (lf 1130534360702631992) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13624729743) (lf 2056435) (lf 7895990184446622285868)) (node (node (lf 1071961176664260774) (lf 7305658325498614562824) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6510321749) (lf 3211591) (lf 95663954755630)))) (node (node (node (node (lf 1335429) (lf 1080962874132135988) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 747675608838094862) (lf 12282405043) (lf 12282405043)) (lf 1925349) (lf 3473761)) (node (node (lf 11476787339) (lf 918844281589432392) (lf 11476787339) (lf 11476787339)) (node (lf 12416614568) (lf 140753998102608) (lf 12416614568) (lf 12416614568)) (lf 15906726059) (lf 918841538044854318)) (node (node (lf 1237135) (lf 1130538755930636302) (lf 1237135) (lf 1237135)) (lf 44535120453701) (lf 8389566579) (lf 774711503340535848)) (node (node (lf 92919941079177) (lf 1130533262130511942) (lf 92919941079177) (lf 92919941079177)) (lf 64327135043605) (lf 17249042672) (lf 963864884029161516))) (node (node (node (lf 4630814725) (lf 1080962875072053300) (lf 4630814725) (lf 4630814725)) (node (lf 134702322573461) (lf 118757322784790) (lf 134702322573461) (lf 134702322573461)) (lf 7047258149) (lf 3506553)) (node (node (lf 1171591) (lf 138546787385428) (lf 1171591) (lf 1171591)) (lf 137451705614506) (lf 139104127639757) (lf 112161125400640)) (node (node (lf 125905692598437) (lf 1130504671606538262) (lf 125905692598437) (lf 125905692598437)) (lf 128107668906181) (lf 138554908639412) (lf 819747499614322728)) (node (node (lf 11611234443) (lf 138005085618292) (lf 11611234443) (lf 11611234443)) (lf 135804116164807) (lf 3490073) (lf 1080958476085887020))) (node (node (node (lf 2617368583) (lf 963870382258569270) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855654) (lf 140748494864420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1892455) (lf 3539327)) (node (node (lf 14161436819) (lf 1130504670667014152) (lf 14161436819) (lf 14161436819)) (lf 1564847) (lf 69826438291503) (lf 13087260736)) (node (node (lf 100617059377319) (lf 138003206160422) (lf 100617059377319) (lf 100617059377319)) (lf 59928820162629) (lf 135805122822326) (lf 918826691416653864)) (node (node (lf 1062944631225090188) (lf 140754334695542) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 778323) (lf 3350935) (lf 95663149285422))) (node (node (node (lf 1122313) (lf 117653516222528) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 140751985377336) (lf 1515577) (lf 1515577)) (lf 16577781959) (lf 107213926957100)) (node (node (lf 12282159239) (lf 1130511268005314572) (lf 12282159239) (lf 12282159239)) (lf 1026932878649893058) (lf 7584194641) (lf 138546787287107)) (node (node (lf 31338833174565) (lf 891820483057057819) (lf 31338833174565) (lf 31338833174565)) (lf 13557612686) (lf 14020088513050675347516) (lf 783720901618548780)) (node (node (lf 8781505959233624260750) (lf 118756383260680) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8389369941) (lf 3457353) (lf 8855401021365870575662)))) (node (node (node (node (lf 1335431) (lf 900818887963639860) (lf 1335431) (lf 1335431)) (node (lf 16308953267) (lf 118756785913870) (lf 16308953267) (lf 16308953267)) (lf 1925351) (lf 3162467)) (node (node (lf 3020005387) (lf 109959619280968) (lf 3020005387) (lf 3020005387)) (lf 1007677) (lf 1941613) (lf 95668451393582)) (node (node (lf 303139) (lf 1130504671472320532) (lf 303139) (lf 303139)) (lf 44535120453641) (lf 8389566549) (lf 783718700582027304)) (node (node (lf 128104447402121) (lf 140754334302278) (lf 128104447402121) (lf 128104447402121)) (lf 12544308434414017740820) (lf 3195139) (lf 94566456229932))) (node (node (node (lf 13221568645) (lf 100061195796534) (lf 13221568645) (lf 13221568645)) (node (lf 134702322458773) (lf 747687703466000420) (lf 134702322458773) (lf 134702322458773)) (lf 6778560549) (lf 3375485)) (node (node (lf 122889) (lf 1135024762163822678) (lf 122889) (lf 122889)) (lf 4094074925) (lf 132507057823917) (lf 5637693504)) (node (node (lf 125906229502117) (lf 138003206029334) (lf 125906229502117) (lf 125906229502117)) (lf 972888033719779464) (lf 8523800663) (lf 1080956277062369320)) (node (node (lf 8633859947400709554314) (lf 1130534363923857512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 972895731106496662) (lf 3326245) (lf 810743594733699118))) (node (node (node (lf 4765048839) (lf 1135007169977778230) (lf 4765048839) (lf 4765048839)) (node (lf 101717107859607) (lf 1153022670817132582) (lf 101717107859607) (lf 101717107859607)) (lf 7449927751) (lf 900812289282998307)) (node (node (lf 12147925139) (lf 1130512367248523272) (lf 12147925139) (lf 12147925139)) (lf 581699) (lf 132507192058031) (lf 109964250038344)) (node (node (lf 127004935774343) (lf 1130537658029604902) (lf 127004935774343) (lf 127004935774343)) (lf 100344237589254090412032012) (lf 7986815033) (lf 1134999473396383784)) (node (node (lf 3154436111) (lf 1152998479547695112) (lf 3154436111) (lf 3154436111)) (lf 1810643) (lf 3506497) (lf 1135002771931004974))) (node (node (node (lf 598025) (lf 8456405056) (lf 598025) (lf 598025)) (node (lf 4362543159) (lf 118760409792580) (lf 4362543159) (lf 4362543159)) (lf 108807456308923179341512744) (lf 94568939520044)) (node (node (lf 1543675913) (lf 1130534357749841932) (lf 1543675913) (lf 1543675913)) (lf 1026932878448541828) (lf 141303419363561) (lf 131954482479200)) (node (node (lf 31338833174537) (lf 118760410144836) (lf 31338833174537) (lf 31338833174537)) (lf 5436448841) (lf 141304224719069) (lf 810742497369554988)) (node (node (lf 532527) (lf 1153056753664835592) (lf 532527) (lf 532527)) (lf 2072797) (lf 3424597) (lf 1135002771931267118)))) (node (node (node (node (lf 7158066364012550996100) (lf 918833288486420532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64325255864357) (lf 738671708118220820) (lf 64325255864357) (lf 64325255864357)) (lf 1925315) (lf 3309929)) (node (node (lf 11610988677) (lf 1135019264605585484) (lf 11610988677) (lf 11610988677)) (lf 1007679) (lf 68727060930637) (lf 107214464090164)) (node (node (lf 1400995) (lf 137998642053140) (lf 1400995) (lf 1400995)) (lf 57729259970569) (lf 68727329169461) (lf 810740296198815784)) (node (node (lf 128105521160329) (lf 138004547862608) (lf 128105521160329) (lf 128105521160329)) (lf 12618104422856248672326) (lf 3449251) (lf 9298077842039919706156))) (node (node (node (lf 11074183301) (lf 1135007169977516086) (lf 11074183301) (lf 11074183301)) (node (lf 1098977826827436180) (lf 882795692287361060) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15638241445) (lf 3473789)) (node (node (lf 663565) (lf 1135039055815114848) (lf 663565) (lf 663565)) (lf 4362592311) (lf 139104127590605) (lf 13087014976)) (node (node (lf 8412526037914533249156) (lf 1130538756467507222) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7181279307) (lf 65428660084791) (lf 900812290088566824)) (node (node (lf 90673421238057828838834188) (lf 1130534364192292972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14564376776) (lf 3326247) (lf 819750793988456494))) (node (node (node (lf 13355786375) (lf 109957605818432) (lf 13355786375) (lf 13355786375)) (node (lf 135802505322663) (lf 972885284000137272) (lf 135802505322663) (lf 135802505322663)) (lf 6912794663) (lf 918841537642201128)) (node (node (lf 3691175955) (lf 1130531058946473992) (lf 3691175955) (lf 3691175955)) (lf 1630403) (lf 1080995317913796782) (lf 112156629106755)) (node (node (lf 127005875298439) (lf 1130512370469748792) (lf 127005875298439) (lf 127005875298439)) (lf 1062970472097464516) (lf 206715971502136) (lf 6641611587432091074604)) (node (node (lf 96218744414351) (lf 6124994647185017716744) (lf 96218744414351) (lf 96218744414351)) (lf 2056403) (lf 3227973) (lf 7896125293534955274286))) (node (node (node (lf 92368171745412) (lf 117656200593472) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362543157) (lf 1153055658313941062) (lf 4362543157) (lf 4362543157)) (lf 132506789388489) (lf 1135001672419401772)) (node (node (lf 153935386165268) (lf 1130494775464869902) (lf 153935386165268) (lf 153935386165268)) (lf 98531217821732469624815622) (lf 140753663541480) (lf 13087260768)) (node (node (lf 2751766537) (lf 1130534361507938372) (lf 2751766537) (lf 2751766537)) (lf 6510223433) (lf 1139548161054703836) (lf 7379517379178834346028)) (node (node (lf 7583834157) (lf 972878683977482252) (lf 7583834157) (lf 7583834157)) (lf 1585320401457348688) (lf 3424599) (lf 819754092523339828))))) (node (node (node (node (node (lf 1106053) (lf 98961684168756) (lf 1106053) (lf 1106053)) (node (lf 925761) (lf 1153055654421626892) (lf 925761) (lf 925761)) (lf 193520556802128) (lf 3375457)) (node (node (lf 80396297311661228071944203) (lf 131949851967552) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101717107974313) (lf 135254426697808) (lf 101717107974313) (lf 101717107974313)) (lf 7449976939) (lf 95668450885678)) (node (node (lf 1810581) (lf 1130531059349127182) (lf 1810581) (lf 1810581)) (lf 14430036103) (lf 16577880275) (lf 7379472340983537303592)) (node (node (lf 7046897705) (lf 118760543928347) (lf 7046897705) (lf 7046897705)) (lf 16309215443) (lf 17249042672) (lf 819749698637578284))) (node (node (node (lf 4630618117) (lf 1135006070466150452) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025331) (lf 7305658333195195957270) (lf 134702591025331) (lf 134702591025331)) (lf 7315726437) (lf 3375481)) (node (node (lf 1171595) (lf 1080976069211586636) (lf 1171595) (lf 1171595)) (lf 1466539) (lf 110016382146554406048989228) (lf 1080963977066709046)) (node (node (lf 88255274414894044026257412) (lf 1130538756333289492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 110514274869385) (lf 138554908754100) (lf 819747495453573160)) (node (node (lf 1044936279962452104) (lf 138004280311912) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 135804250415303) (lf 3375385) (lf 8855401020266358947884))) (node (node (node (lf 1543577607) (lf 9298077847537477845046) (lf 1543577607) (lf 1543577607)) (node (lf 65424767508503) (lf 1071946878650286116) (lf 65424767508503) (lf 65424767508503)) (lf 16443547813) (lf 3408255)) (node (node (lf 12013707411) (lf 1130484879457419272) (lf 12013707411) (lf 12013707411)) (lf 8523341871) (lf 9298226494919463764140) (lf 138551552344128)) (node (node (lf 88859811084653856798556166) (lf 1130511269750145062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1663115) (lf 135805928259766) (lf 918826688598081576)) (node (node (lf 95119165653132) (lf 140754334629998) (lf 95119165653132) (lf 95119165653132)) (lf 778333) (lf 3408183) (lf 819750798149206062))) (node (node (node (lf 13355901063) (lf 1080976068271767616) (lf 13355901063) (lf 13355901063)) (node (lf 9076626847213796245654) (lf 1062968271664152632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577847527) (lf 819749701120606252)) (node (node (lf 12282159251) (lf 140754333794312) (lf 12282159251) (lf 12282159251)) (lf 97926681079912863791333380) (lf 7584211049) (lf 6443139139)) (node (node (lf 8486322024707295297670) (lf 1130537659237564472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16040681615) (lf 2056427) (lf 783720899605282860)) (node (node (lf 1071952929991475342) (lf 1153012773199069192) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6510321741) (lf 3260743) (lf 1135002771931168814)))) (node (node (node (node (lf 1597573) (lf 1135006070465888308) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 1153012773601722382) (lf 12148170899) (lf 12148170899)) (lf 1990885) (lf 3490145)) (node (node (lf 13624270987) (lf 8855355999663247949896) (lf 13624270987) (lf 13624270987)) (node (lf 516157) (lf 140753864687732) (lf 516157) (lf 516157)) (lf 16040943819) (lf 107214061436974)) (node (node (lf 1564823) (lf 140754333843470) (lf 1564823) (lf 1564823)) (lf 57729259987013) (lf 7852679253) (lf 6715398561528040243240)) (node (node (lf 128104447402149) (lf 1130534361642156102) (lf 128104447402149) (lf 128104447402149)) (lf 12544308438262509879364) (lf 2105584) (lf 94564442964012))) (node (node (node (lf 9463472261) (lf 1135006070600597556) (lf 9463472261) (lf 9463472261)) (node (lf 101716973625493) (lf 140747555340310) (lf 101716973625493) (lf 101716973625493)) (lf 7315693637) (lf 3539321)) (node (node (lf 1433743) (lf 8456503380) (lf 1433743) (lf 1433743)) (lf 4362575925) (lf 139104127639725) (lf 112155286855744)) (node (node (lf 99517145063557) (lf 882787994900324374) (lf 99517145063557) (lf 99517145063557)) (lf 119310502109321) (lf 2023543) (lf 92364614402088)) (node (node (lf 15772000427) (lf 138005219836022) (lf 15772000427) (lf 15772000427)) (lf 118211661586583) (lf 3178789) (lf 1135001672419639340))) (node (node (node (lf 4764852231) (lf 8855401025763917086774) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407855638) (lf 140751985213476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449944167) (lf 107213658325027)) (node (node (lf 945853788350218387) (lf 882780298318929928) (lf 945853788350218387) (lf 945853788350218387)) (lf 4362575929) (lf 16175194347) (lf 963880284506996808)) (node (node (lf 96218610196615) (lf 1130531060959739942) (lf 96218610196615) (lf 96218610196615)) (lf 44535388872717) (lf 1112522164304265398) (lf 1080956277062533160)) (node (node (lf 129753983254668) (lf 5239505895649074839560) (lf 129753983254668) (lf 129753983254668)) (lf 778315) (lf 3375425) (lf 963865983540789294))) (node (node (node (lf 73735) (lf 6443139136) (lf 73735) (lf 73735)) (node (lf 35737953558581) (lf 1153052358839484472) (lf 35737953558581) (lf 35737953558581)) (lf 16577781927) (lf 94568939421740)) (node (node (lf 14429642887) (lf 1130512367516958732) (lf 14429642887) (lf 14429642887)) (lf 918844288368394372) (lf 7584161873) (lf 8456405059)) (node (node (lf 22542605918217) (lf 1130512371275055172) (lf 22542605918217) (lf 22542605918217)) (lf 15973564558) (lf 14020088513050675216444) (lf 810742495222071340)) (node (node (lf 4362461229) (lf 140746615816200) (lf 4362461229) (lf 4362461229)) (lf 8389369933) (lf 3391821) (lf 9298122879135705120814)))) (node (node (node (node (lf 1597575) (lf 918833285667848244) (lf 1597575) (lf 1597575)) (node (lf 16308920467) (lf 140747018469390) (lf 16308920467) (lf 16308920467)) (lf 1990887) (lf 3195235)) (node (node (lf 5167751181) (lf 963882476215369804) (lf 5167751181) (lf 5167751181)) (lf 516147) (lf 68727060930667) (lf 95665967882286)) (node (node (lf 319523) (lf 882786895388696596) (lf 319523) (lf 319523)) (lf 57729259986953) (lf 8389566517) (lf 8855220874082240544808)) (node (node (lf 101716168319113) (lf 14496170011) (lf 101716168319113) (lf 101716168319113)) (lf 12544308438262509764628) (lf 3219847) (lf 7527172396562072010796))) (node (node (node (lf 10000375941) (lf 963870381587300406) (lf 10000375941) (lf 10000375941)) (node (lf 828761849185206420) (lf 1153012775078117412) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906709733) (lf 3391869)) (node (node (lf 663567) (lf 117656200675414) (lf 663567) (lf 663567)) (lf 8389107765) (lf 139104396091597) (lf 117653516083264)) (node (node (lf 125905692565637) (lf 1130531059885998102) (lf 125905692565637) (lf 125905692565637)) (lf 1044945627757707400) (lf 8523800631) (lf 1134999473396121640)) (node (node (lf 1417261) (lf 1130537662458789992) (lf 1417261) (lf 1417261)) (lf 1108004270019068054) (lf 3162407) (lf 7896017207143898185774))) (node (node (node (lf 9597689991) (lf 100064014630966) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 118758396526630) (lf 135802102669479) (lf 135802102669479)) (lf 7449927719) (lf 900812295390167080)) (node (node (lf 12147925125) (lf 137997836746760) (lf 12147925125) (lf 12147925125)) (lf 614467) (lf 16175194287) (lf 112155823800387)) (node (node (lf 100617059360903) (lf 1130538757541249062) (lf 100617059360903) (lf 100617059360903)) (lf 100344827939109294114947084) (lf 7852597305) (lf 92367433236520)) (node (node (lf 7449468967) (lf 639585919246123016) (lf 7449468967) (lf 7449468967)) (lf 1810635) (lf 3522881) (lf 95665967857710))) (node (node (node (lf 4899282953) (lf 117654187327552) (lf 4899282953) (lf 4899282953)) (node (lf 4362543159) (lf 140751985475652) (lf 4362543159) (lf 4362543159)) (lf 132506789404873) (lf 107213927219244)) (node (node (lf 3825393685) (lf 1130537656284774412) (lf 3825393685) (lf 3825393685)) (lf 1630279) (lf 141303419347177) (lf 138551552344160)) (node (node (lf 57728185999399) (lf 138003206406212) (lf 57728185999399) (lf 57728185999399)) (lf 62128917192781) (lf 141304224653533) (lf 8855247897879028072492)) (node (node (lf 925743) (lf 639588118269378572) (lf 925743) (lf 925743)) (lf 6510338135) (lf 3473749) (lf 95665968119854)))) (node (node (node (node (lf 1089541) (lf 98962489638964) (lf 1089541) (lf 1089541)) (node (lf 64324987297813) (lf 972878684514353172) (lf 64324987297813) (lf 64324987297813)) (lf 1925283) (lf 3244397)) (node (node (lf 13758472325) (lf 112158642438220) (lf 13758472325) (lf 13758472325)) (lf 94905178124558540946620442) (lf 68727060930605) (lf 100059853537315)) (node (node (lf 1466531) (lf 138003206012948) (lf 1466531) (lf 1466531)) (lf 57729796874249) (lf 139104664576181) (lf 7379508369780556333096)) (node (node (lf 828755251310133384) (lf 138004682096720) (lf 828755251310133384) (lf 828755251310133384)) (lf 12617996332616565440534) (lf 3547567) (lf 918828890439909420))) (node (node (node (lf 13221666949) (lf 100064014368822) (lf 13221666949) (lf 13221666949)) (node (lf 1098979476296204436) (lf 891802891542118436) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 16443613413) (lf 3506557)) (node (node (lf 663561) (lf 131949851967584) (lf 663561) (lf 663561)) (lf 4362592303) (lf 139104127590573) (lf 131952334995520)) (node (node (lf 8412526040113556504708) (lf 140754333909014) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1679563) (lf 69826975031351) (lf 7896107275837910876200)) (node (node (lf 95119232770189) (lf 1130537662727225452) (lf 95119232770189) (lf 95119232770189)) (lf 1777878) (lf 3391789) (lf 7379517380278345973806))) (node (node (node (lf 10134610055) (lf 109959619084352) (lf 10134610055) (lf 10134610055)) (node (lf 135801968320663) (lf 118759604486200) (lf 135801968320663) (lf 135801968320663)) (lf 16040927463) (lf 107213658685480)) (node (node (lf 5838659603) (lf 1130533257969762312) (lf 5838659603) (lf 5838659603)) (lf 1663171) (lf 1974385) (lf 112163273048140)) (node (node (lf 6715398561535624495238) (lf 138001057972280) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 990904631520952460) (lf 1024123) (lf 6715398563727063498796)) (node (node (lf 131403384971407) (lf 7305586267904576503816) (lf 131403384971407) (lf 131403384971407)) (lf 2056395) (lf 3293509) (lf 8855355985369596788782))) (node (node (node (lf 109960357789828) (lf 131948912312384) (lf 109960357789828) (lf 109960357789828)) (node (lf 3825639465) (lf 127557845188688) (lf 3825639465) (lf 3825639465)) (lf 132506789388457) (lf 1135014320024813612)) (node (node (lf 153935386165256) (lf 1130504671069667342) (lf 153935386165256) (lf 153935386165256)) (lf 12027736550504384708614) (lf 140753663525096) (lf 131949851967555)) (node (node (lf 7046766629) (lf 1130537660042870852) (lf 7046766629) (lf 7046766629)) (lf 7584096337) (lf 14093884496544902529118) (lf 7527091331768779194412)) (node (node (lf 925741) (lf 1153022669072302092) (lf 925741) (lf 925741)) (lf 1585320401457348688) (lf 3490135) (lf 819754094670823476))))) (node (node (node (node (node (lf 1138821) (lf 963869282075672628) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 1153056753933271052) (lf 1466419) (lf 1466419)) (lf 106994141370981130044981282) (lf 3408225)) (node (node (lf 9597722763) (lf 138546921832512) (lf 9597722763) (lf 9597722763)) (node (lf 12416630964) (lf 17181638736) (lf 12416630964) (lf 12416630964)) (lf 16040960235) (lf 107214061174830)) (node (node (lf 1810573) (lf 1130534357884059662) (lf 1810573) (lf 1810573)) (lf 8486466154191170060422) (lf 9224480056519836713138) (lf 7895981175048344272936)) (node (node (lf 7046766601) (lf 138003206422598) (lf 7046766601) (lf 7046766601)) (lf 14430134419) (lf 17249042672) (lf 918828887084367916))) (node (node (node (lf 2483200005) (lf 98964503003188) (lf 2483200005) (lf 2483200005)) (node (lf 99517816152213) (lf 972878684648570902) (lf 99517816152213) (lf 99517816152213)) (lf 7852597349) (lf 3424633)) (node (node (lf 11745222795) (lf 1135019264740130892) (lf 11745222795) (lf 11745222795)) (lf 2056371) (lf 139104396091627) (lf 107214598553654)) (node (node (lf 99517413531813) (lf 140754333892628) (lf 99517413531813) (lf 99517413531813)) (lf 128107668906183) (lf 134706416615604) (lf 7527091329569755938856)) (node (node (lf 1400875) (lf 138004548747372) (lf 1400875) (lf 1400875)) (lf 119311441649815) (lf 3408153) (lf 9298122878036193493036))) (node (node (node (lf 2617319431) (lf 918834387998048310) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 1098968476817162276) (lf 65424633159703) (lf 65424633159703)) (lf 15369543845) (lf 3441023)) (node (node (lf 14161191059) (lf 1130485978969063432) (lf 14161191059) (lf 14161191059)) (lf 12819292335) (lf 1957999) (lf 10939777088)) (node (node (lf 88859811120682653817520134) (lf 1130512369261789222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1679437) (lf 135805928128694) (lf 8855355982071061905448)) (node (node (lf 129753983303844) (lf 1130538762775740532) (lf 129753983303844) (lf 129753983303844)) (lf 761939) (lf 3424567) (lf 900815587818078254))) (node (node (node (lf 13356032135) (lf 1135019264605519936) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 1098997068683182136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040911047) (lf 94568939257900)) (node (node (lf 14429642899) (lf 1130484879725854732) (lf 14429642899) (lf 14429642899)) (lf 97926681115941660810297348) (lf 62129722695761) (lf 13087014996)) (node (node (lf 1384489) (lf 1130538758749208632) (lf 1384489) (lf 1384489)) (lf 16040648847) (lf 2072701) (lf 8855220876281263800364)) (node (node (lf 1071961176664260750) (lf 972878683709046792) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8389402717) (lf 3293511) (lf 95665968021550)))) (node (node (node (node (lf 1138823) (lf 98964502741044) (lf 1138823) (lf 1138823)) (node (lf 16308936883) (lf 9076626824669780443150) (lf 16308936883) (lf 16308936883)) (lf 1876163) (lf 3514795)) (node (node (lf 909820592747806859) (lf 918844283602698312) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 499763) (lf 140753998905462) (lf 499763) (lf 499763)) (lf 16040943787) (lf 1080959579020197934)) (node (node (lf 1564815) (lf 1130485979774369812) (lf 1564815) (lf 1564815)) (lf 40136939708425) (lf 7852679221) (lf 783718698434543656)) (node (node (lf 101716168335497) (lf 1130537660177088582) (lf 101716168335497) (lf 101716168335497)) (lf 12544200348022960848916) (lf 17249042672) (lf 1080958476085624876))) (node (node (node (lf 10000343173) (lf 900819985864589366) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025317) (lf 140751985098774) (lf 134702591025317) (lf 134702591025317)) (lf 7852564549) (lf 3187075)) (node (node (lf 1006739465) (lf 131949851967572) (lf 1006739465) (lf 1006739465)) (lf 4362575917) (lf 130307900154029) (lf 112163272884288)) (node (node (lf 125906229469349) (lf 1130511268676403222) (lf 125906229469349) (lf 125906229469349)) (lf 128107668906121) (lf 8523800691) (lf 963862685005905960)) (node (node (lf 11745452171) (lf 17181925592) (lf 11745452171) (lf 11745452171)) (lf 135804116066455) (lf 3195173) (lf 94566456492076))) (node (node (node (lf 2617434119) (lf 963870384271835190) (lf 2617434119) (lf 2617434119)) (node (lf 93696104703966975552176150) (lf 1153055656032239652) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7047274567) (lf 783718705078321192)) (node (node (lf 1220629) (lf 1130511267736879112) (lf 1220629) (lf 1220629)) (lf 1441187619047702584) (lf 132507192090799) (lf 109962102554696)) (node (node (lf 127005338443943) (lf 1130533259983028262) (lf 127005338443943) (lf 127005338443943)) (lf 59928551661581) (lf 7986913385) (lf 1134999473396285480)) (node (node (lf 1433647) (lf 630578719991365640) (lf 1433647) (lf 1433647)) (lf 680011) (lf 3408193) (lf 95663954591790))) (node (node (node (lf 73733) (lf 131948912214080) (lf 73733) (lf 73733)) (node (lf 3825655861) (lf 1153055657374416952) (lf 3825655861) (lf 3825655861)) (lf 15503777959) (lf 94563637682220)) (node (node (lf 14429905047) (lf 137998105182220) (lf 14429905047) (lf 14429905047)) (lf 8412634141899923931268) (lf 132507192107241) (lf 1135024762163740739)) (node (node (lf 2751782921) (lf 138001863278660) (lf 2751782921) (lf 2751782921)) (lf 15973531790) (lf 14020088513050138345532) (lf 7379508371979579588652)) (node (node (lf 385069) (lf 140751984984072) (lf 385069) (lf 385069)) (lf 16980353229) (lf 3457357) (lf 963865986225324078)))) (node (node (node (node (lf 1204363) (lf 8855355988668131672116) (lf 1204363) (lf 1204363)) (node (lf 8929043885775664726162) (lf 140751985033230) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1892547) (lf 3178857)) (node (node (lf 11610988683) (lf 112156629172300) (lf 11610988683) (lf 11610988683)) (lf 516139) (lf 68726792478797) (lf 107214061682734)) (node (node (lf 1351843) (lf 1130511268542185492) (lf 1351843) (lf 1351843)) (lf 57729796874309) (lf 7852564533) (lf 9297942731852075089960)) (node (node (lf 128105521160357) (lf 16846094416) (lf 128105521160357) (lf 128105521160357)) (lf 1761367) (lf 3350935) (lf 900814489917128748))) (node (node (node (lf 11074117765) (lf 100062001102902) (lf 11074117765) (lf 11074117765)) (node (lf 1098979476296319140) (lf 828752496758816804) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16443580645) (lf 3416479)) (node (node (lf 106505) (lf 9298239994716249522262) (lf 106505) (lf 106505)) (lf 8389107757) (lf 139104396091565) (lf 10939531328)) (node (node (lf 6641602578041397330052) (lf 1130534358420930582) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1044953874296258696) (lf 7986667575) (lf 92367432974376)) (node (node (lf 3020201997) (lf 1130538761970434152) (lf 3020201997) (lf 3020201997)) (lf 1108004270018969750) (lf 3211559) (lf 810743596881182766))) (node (node (node (lf 10134560903) (lf 1080963974583681078) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669463) (lf 140748629082150) (lf 135802102669463) (lf 135802102669463)) (lf 7986798663) (lf 900827139132686376)) (node (node (lf 98966046916740) (lf 118756382826504) (lf 98966046916740) (lf 98966046916740)) (lf 680003) (lf 16040943791) (lf 112163272949836)) (node (node (lf 127005875364007) (lf 140754334040102) (lf 127005875364007) (lf 127005875364007)) (lf 130305886871693) (lf 206716105818168) (lf 1080956278002286632)) (node (node (lf 7449468943) (lf 972855593964519432) (lf 7449468943) (lf 7449468943)) (lf 2056413) (lf 3178821) (lf 7527172397661583638574))) (node (node (node (lf 110512261111943) (lf 1080981565829988416) (lf 110512261111943) (lf 110512261111943)) (node (lf 466999) (lf 118760544010310) (lf 466999) (lf 466999)) (lf 132506789404841) (lf 1080958479508570156)) (node (node (lf 3825393673) (lf 140754333827084) (lf 3825393673) (lf 3825393673)) (lf 12027664485213765386246) (lf 1153054011731837160) (lf 10939777120)) (node (node (lf 57727112241161) (lf 1130531062973005892) (lf 57727112241161) (lf 57727112241161)) (lf 6510223437) (lf 1153060609606975708) (lf 9297969755648862617644)) (node (node (lf 368681) (lf 972855594232954892) (lf 368681) (lf 368681)) (lf 8523620447) (lf 3490133) (lf 1080959576537169966)))) (node (node (node (node (lf 2483101701) (lf 1080962874132299828) (lf 2483101701) (lf 2483101701)) (node (lf 93091568025198314593337380) (lf 118757188567060) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1990851) (lf 3285391)) (node (node (lf 13758734477) (lf 8855401037858544992332) (lf 13758734477) (lf 13758734477)) (lf 1564851) (lf 62129722466349) (lf 100066497396790)) (node (node (lf 1351717) (lf 1130531059751780372) (lf 1351717) (lf 1351717)) (lf 12101424440460528091144) (lf 139104664461493) (lf 7527082322370501181480)) (node (node (lf 1044936279962468516) (lf 138005084799056) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 12618104422856248672278) (lf 3490059) (lf 94564443127852))) (node (node (node (lf 13221798021) (lf 900819987475267638) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 118758262308900) (lf 1499191) (lf 1499191)) (lf 15906676933) (lf 3539325)) (node (node (lf 1225023080049508360) (lf 138546921832544) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 8523358271) (lf 139104127393965) (lf 131948912074816)) (node (node (lf 1368103) (lf 1130494776941264932) (lf 1368103) (lf 1368103)) (lf 15772262603) (lf 135805995245751) (lf 8855337967672552390696)) (node (node (lf 130303739125925) (lf 140754334613612) (lf 130303739125925) (lf 130303739125925)) (lf 14564376776) (lf 3391797) (lf 7896026214343152943150))) (node (node (node (lf 11208351879) (lf 112155823800384) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 1107986671322398776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577798375) (lf 1080971124227833896)) (node (node (lf 5838659591) (lf 1130534357481406472) (lf 5838659591) (lf 5838659591)) (lf 1728707) (lf 62129856946257) (lf 1080976073842098252)) (node (node (lf 8486322024707362447522) (lf 138003206307896) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1062970472097464460) (lf 1040507) (lf 783720897457799212)) (node (node (lf 131403384938639) (lf 738665111048454152) (lf 131403384938639) (lf 131403384938639)) (lf 137453719142602) (lf 3342661) (lf 9298077843139431333934))) (node (node (node (lf 900812293645844612) (lf 138546787385408) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 466997) (lf 129756868477008) (lf 466997) (lf 466997)) (lf 132506789159081) (lf 94566456254508)) (node (node (lf 153935386148872) (lf 1130512367651176462) (lf 153935386148872) (lf 153935386148872)) (lf 14430052551) (lf 16577896691) (lf 138546921832515)) (node (node (lf 31338833158153) (lf 1130538759554515012) (lf 31338833158153) (lf 31338833158153)) (lf 1728595) (lf 14093884496544902529086) (lf 7896026213243641315372)) (node (node (lf 532521) (lf 118756651696140) (lf 532521) (lf 532521)) (lf 193520556818524) (lf 3359067) (lf 9297978767246163886132))))))
set_option maxRecDepth 524288 in
private def p18854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5c511825317152e3602c818f15c12d4e021844f02e22c1c2398a4509ba2e345a94b578b9616ea30ac1710c292b4e4ef802f0086015c0618b57148e153c524825715a52e660c28614972f010c22782d305f60e5c1de4b95805e2bba57bc9df0086108c2148af697270cf41af4b9180aa01f2583c11503aa13945834b05960a11ca59dc033065a2cea5c7c48715252e360218631889e18c25c5c9df01e2002403d4b89969e11ca5c3c3d907712e1619e836895c304645704b83871a2dfe30385f18c6e17c25becae907be03241c442e785a20b9a0a3c115028d2c66031811904ba2c625b4c43d16d12de62f48043089e0be255dc11915752dd6053801a969704545a54b6d8086153c523823105152aee1298aba96bb10a422684e508e52d062278b5095c311b45b649df9682288c57089de967f07041554ae181662e0a520cb5d149127e621e84870ae2130230ac4e908e50c9e03283268b930b6c03283af060d0a761fb8ae08087010c51f4149805e01fa021c04306120f0a02ec6430b920a72021c9f900860184504805b0166277a021c9f9148228f459f805d147e016451980551412074c021845b022a066c1978615029208fc1444af795ee28ea02ec9f913be2de402e8b7496f3288c5a0cb4113bd2d1e27f8542967f2d1c02a8a0900ae288c51b80f5143602c459f4b4793be28dc5a3805d141203e450d80af167d2d661208b6493f32d644ef8a4116fa28dc5bf8a2313f22de403e49f9805a27e40588b83821628225bfca3f065e2dfc03e4b81805e01f25bfc02f01ea286a5b0c05316c211625becb7903360202178c2d905e12dee017807a96f30cbc51f461588b6014c16986150b752dde016807a966300b403e42ef85b200e417744a5867a0db222cc11508b1121624284a4864f118416d832716612dd60598a0896e70b4c123845716ca2d565aa85e685df0d641774b7187560f7a5b0cb610b752d660598a0902162d045114b4796b228da318cb470b75096e28182aa84b3096412d82aa8c2b172c2f482fb072e0efa203c6310c2a101a0b1c11902c52dbe23083230872120a5b1c43916c52c4e08a804708b311645894b6d84aa058a5b5c2d100420b9a5b1c2d916c52d265a484c095a70ea45694b6989fe15c42904b6783620aaa5b1c03d16c52d9608a845b028d2b762318adc96c70cac1784b618b9617a45874b2385922c8a5afc3c3147d2d761d483c096b70cd41e14b5981ee288a5abc23101ad2d5630185b896a704540a38b3d028a08fc52481cf08ca2ab420c84da87470e8c1ef4b5185f22d3e5788616969b04341554b4b83aa05125a4c4190a412d1e2e585e905f10bde16982f68bc30b6c19285e0968b0f0c17f83bc9687110c57b461385b2184a5a0c0f3016e286c59fc10313f12cf61238b2e88af115c1cc82fa9677015c03f426788d6016c183426584ca0a7c1334b39805a021a59bc43709052cd6290820f0a492cbe08a8b2e966700c402d807e96630e9c1834b2f88a2013c0a34b2d83362cae19780809577019c55d47778eee203415b876c8eef0ac415682af0eed14ae19e836a8a4b14ac20685249653145428c8870964f13fc2914b258886148a591c23b050d059616482cb02c92c86163825e963f13fc5564b1d8186035a043c0870141152e2b085888a8f151c20a854a9637046458cc46d02c918a612686470b8f18a42e34b1785b2111c1794b15823606ac00d4b138486051a588c01308412c3e22d82f985a60be2586c2d300a60bea585c20b05552c2608c846908412c1e2398145160b175430b4b038a9e2682580c31d0622234a57fc51312452bf6289872095f70e3457cc6390be718a42f94af785b20cb42f0c03305e1141621085630a0a0f7a2dac2d3022a16d42f081470a6e0bea31ac277050220ba2ccc6350b32181c1ff46278c72155c2cdc59b0c4d2bd61f3856895e70b441724af18c5e1782090c113024115ae2ae856a95df015c03e45698aba15a2576c55d056a15aa574c56315d12bae1688429062e0b92574c50107bd2b9e2af85330af92b9615b84a30add2b8e306860f0ba515e61f785788b2b15842bb857909fe10f42104083822e00c4222822f032a04ea040c083000a02022c9c03d05d9000e00185950b252b86200858315bf190430245a98c5216a256ec11904a606440b14adb885604822a4c25d0a912b6610982aa95af082c1304ad5807a035a569c0c301e1241e48383de95a3111c01f82ee8bbb180c2ee45af8c6216ba2a4c4ff0a912b3e06282aa8b6700ec11980d68b2f165c2d94acd867a0d72565c4c703cd2b2608c8164958f02b40f34ac5815a2b0e0d481e695832ae42004623823211bc0b2461d8c46187255fc4ff0a412af62b085788bb318c42ec4abb88de058a2fcc6430bf116f631b85bc95732a5430345fd8c1e17f22fdc59b0bf52ade2ee86030b612ad62ec86310c312ace28a82b50ad917062e086290c712ac60d481e2955f10242a24aad88ca1512555c11b023a0aaa554c1a903912a5e15d8a96954f2a641674aa5824e07122dfc6370b7d2a8e16e82df07bd2a861c08390953f0e041cf4a9d84162a6e0d482aa95332a542e74a9784120932309c44305e1175631785b48b3b16742ea45918b22184c2034a958c6e18d2320c6430c81101620386170c5e184a201c405078a100a549c34306d1) (ReplayFast.packedGroup 6 0x6825ffc3e7154e15ba522c2ff015a29125fec2bb04920b3c2e385d0891b159424683de97f7046c08c81e097f3039c076801a97ef0f0c1db4bf5835e079a5f9c2d905ba0d6a5f8c4b1094e10825f1c51d0a3e1082250c3f7174a2b7c1ff4499894212645f14bef87ea0fdc43d4bed882a10242934ba585862e92178c4430c260bc45f5c09d02112fa61ec83b4970f2e1c1b84be7867a0d825f2c14b03c92f8e202847297c32e241b541e987e62af20f2c1e905420792301c3e51582180a5efc4b506b52f76574838897b711b40af4bd987ce17da5ebc387019917ce2f9863897ab0d140474ba1887a2e842614bd387da15ba1fdc3e307f52f4622284410af52e961fb8ba4979f0fb430145f38be60e425e6c52515192f2e25984a908412eee1fc8bba97930afc2c04bc7856a146c2b6439f8bfa0e7a315c5ef0c552f16264858297872a642b64bc1887e0bc25dfc15104bd28961f58557144a15b22e0c2b50b8215b25dec6410b0518b62ce862c977714cc2c04bb9824e08da5dbc4b715792ed62f783fa97672ba42934bb1892607222e0c5c104412ebe1f585130ad92eb62ab8bab8b36191a5d4c53d0b012e9e070824c974b14d42c04a258b3618e22fec5fd0c91278e31c859b0ab5277631d85eb06a9276e0a581e0808b01144ee805300a2276a4eec04513c6013c4ee4045808a011c0248a24804710cc0114b0b9616149a5d1c4ed08e5183630681fd08e52a5e1c58a9694970e5c11f8a4a83bf017c0ef4ba18832149a5cfc03702712df601d8b7c842f140c10b425380c6094c0b14b9d80761114119813a97370c841784b99968a0ce25cbc1b30555123e24781b28817106420585269577062455d4b8b888e00fc1784b8987420f7a271c44d09c5184e01e861296970d8c1ef445588aa2d2a5bec19708762de6116813a96e7086c2188122867f0cfc2484b6d88de05820dbc4ed062211ca011c023036e04825b4c39705f92d960278241028d2d7e222813a8bbf10ec09c45978bbe165c0914b5980a6116c5a54b53956616b25a7c03100f92c8e5a782fa962f111c09d4b0f806201ea583c02b085611cc30c85d90b5e2bcc0908347036a2ce257bc45102ee051251ec45b00a607544ef4643897213e20efc1df0c85286e51e8a1a8a9311b42a44aeb8382122c044459f87fe167c3034ae786b20bca572c1b1084105960b28110811302240d94add80b601ea56dc34b15d52b4e19e835a95a3015c03d44e385f2138c5c44ab395e216ea50dc02514352a5e21782e69497051c5aa82fa9493038417d4a4785920442522c4d506dd290e02d807c948308340664a3f88be2d1a1a0c341011d28f655a8a36947728dc21480290c321764173404b8096074c2288144946f10a42394a338b76288e5aa85c894370d3457549df93be16ea504c3d906d527e621c82f093bf17a45ab81448c8711a40b0463788de0c1a317c461060d188e1ea836a8c432a8c5be42e588a20b9230fc4251731186e01f8b168c2b014c5b9460f80a62d62306c11315b5180e2ae8ae48c030fe4573412582260492091c113024517fe1368a96828304540a042fb85a60bea0a2c1150289050e08a81428aff157c2bf45818abe16022bec55f0af917de2ae8ab28adb15742b642fd85a60bf22b7c55d0add160e2af8582810b183c04245ef8c1e18322f6c60f0bed16ae30785aa8bcf180c2f345eb8c4217ba2f2c6210bd5168631085a08b3f18dc2cf45cb8c6e17b21e8c64307a1170e32185c287a317fc1e8459f8c020f42042c59f010917260298b6482cb04640b245bb80a62c3a2bcc5610af1164e16c85928a0f158c28341b3823606ca0b0c11902c1057e08c815e827b045c09e413b822e04ea09cc1170271057608c815c85db0b6417642f385b20bca248c565092115de2b08576860f0b6c1834217823a085a1c4c2df071104de08b81368af715842bd42eb85b20baa2dac46b0b91168e0318adc88af019c311426785b22b42021c457147a010c0268a090216099a22bc9df04ce28fc19483c1874e0f02133c9df1446115c02c85a3146e03d450d8b81144628fc4ef832904ce014451e45a393be115c0c78a3f0b6a168c02145b593be28fc22b818f1446014451e85a38652020222bca231466013c51f826793be099c02142e582e22c1a133c3290785038e0c7808081830ca416d83a504cd010e4ef8043147a03040718309061a28fc51d8b43148e153c52040e3947e03045b48a3715a6286c57b8043147a113c16989df01c629242a78a4b148e2d0c51d802908ae28cc0b88b070b6a291431785d70c2e0b9430a8473068e290c26e89f888af03045b48a3713be063c129828881c72da451b80c10752095c2a340c1808628f44ef8a230b96286c07a8a37147e0304184830d147600cc5a1807d00aa044414f8b228183288c2e58a1b147e2bdc07a8a37018228f44ef85bb1466115c5c6818f0bca292430f83990b460a2411f80e28b97172c1848b5e8b97288c5b68a330b762bdc51f45bb947a010c0b8844f05a62de42e585bb16ca038417d85e70c06186c5a94b6d96d22db451b4b69808628f42278a3f17162d3c5b44b6d93be063c5c68b6d14912da657b80430aaa154c5cc8a471492292c5b48a4297172e5c51e42ef887e0bba54ec2c71539115e4ef8b8d1492063c02c8043147a113c16982fb08ae)) (q (ReplayFast.packedGroup 6 0x2dc0e08a0694332c640858a19016627ca5dfc07301f9279625487cf03e212a43e7815104d61cc414288370b122efc44082c1024e14d40fa887d19b627925dfc4a90b1205443e788810e620a1441b82c1024e09ac29a81f510fa2efc4f2c1a108e211fc42d85590b3601cc32389e503aa15fa5dfc87d0e620a1441b85350d761adc64682c1024e09ac0cd8bbf184a08ec2848bad0afe131c27d4c25805e30925dfc2ab177e255c4e5846503aa2712646c2a5041a3232613c9d903a627920a8c4a90d761adc6738c65024e32e41058151046a03546134cb98952339c632812719723332673cce7024e067465cccb909521adc35d8cdb184f049c6134ce78952319663287ce99cb31fc0884c2799762a941528c26999b06942318ccd1591338e465818511b533861ea837099bf13cc1b74ccd80be333266ec2ff06d1336e02b8cb499b30a940e24cb9824e00bc0168cb899af04cc21b8236830325a44dc81811281335615583dd011d329e65389fc99a7117c2a24cd1858a2eea51aca5313ca05fc51a4ccf80be0442666c0630221332e09880d5046932ee04d8cba999301cc42d4cc780ae03c2662c4a910fd330e05681e08b4f2a842f885a6998300240784cbf82ae078a63ac56318e932ee081809718ee08d2646caa5012e3232628c23502062a925dfc1c70556158c5e548bb834a067c02c8b1a8fc703ac5df45a58b861692254ccbb0952081445d44a999820afc25482b1197e1f8c09381a918a101d603a88e4998332ec6214cbf99761d4265ecc6b013e08b40e24c3b896630ea65dc4a918a706a45634c51838a071c04f8c52958f0b2c563456b81360712254c4a903e61fca254c4a9057e0ac42b587e38c7e1674628456b8e260ac42b587e299732a9465bc2a50469225e03980fe8ad70a141058bb90a1215b42b583ed07d6124c44b809f19491f8e1408c6305620b3c2e78a9503e61f8a65ac055022132ce04f83f117251f8e61687e297b728241d9415d97b6115c0ae8063076d32c616381a9024e0a140a581c7156213bc0cf4caf857609cc1674cad856215b2655cc3f05552b1e26a8ac6985f12dc6174ca9829e078a653c0af13d1329609381cc994715ec5f181b10921319e63383b286670bfc19945738ae62a8c5f14ca19546165264fc12d046915e625a85788c9722fc3254c9d85fe0dba64dc4d5192d32661e983d906c1325e05684a4992b047463b4c938aca06b41554c6b813e31aa63fc0ab18fd32461068a9a96eb02a45ba4a2d94ae28b41208a60991f21b4512c51314492fae06a8bea991b026c00d4c3f837a30fa645c4b30266072a644c5210471321e06980d5003532161c58a3a99070a9411381c499030e241ef4c7f814a006a3f8c20503e61fc263ec2a515c9301616e8c0498f7083c2834c7984e61e02248c343092131de106801a98eb2a6c5558c73841e1082638c78d03de1f3a637cbaf10d931b60fb873098d70fc40844c69829a02a40f24c6787b20da2572caab15ca0aaa3b2c1f303f21d92631c2bd18c51c260ff81f90e1131960f8873098c70aec3e04c61841e0aaa62fc20f04753106620823a98bb0aac55581ad0841303e16e8c0e98b72a8c58a4c5980720bca62bc01701e11c4e0ff81f30e25315602c815c98a7124c2b783eb07da225a627c08b03651eae10281f90f5531360e382230555311e081823a8ea307fc1028750867f06b419f4c3585762a9a45fc59d059d22f623f84f88eab027c55446fb85920aaa37bc1ad092112a645f888105621bec37b8c47189e22f462685cf03fe07cc0fc87550fea1ebc25484b3186a0ae4628c281059d313644082b11899313e1028880989b2a545d788ac97a7126c5e94c4b825e0692624c1af13b5311e4408c4583fe07cc0fc87550fea1ebc0938c209887081445e4c41854a072a61fc103046930f626684d1084130ee0998c218352071a2cbc4cf09a6108214ec55f0539138e18884e2886310c42cb417788a205da5ffc2b117fd2f161f18390836f113c0db4a1b862e286a178c44305e12c161628bc4865710c4582410188720caa042c1010109127e161849e982b119460a4bc787d62f1a54bc029152d15261d48548973700f45cd404b82e2012a60fc44118412ea62218c1e8c6f0fcc2bb44bb80ce18da255c5610af612ec25583df070a1082590c14b1641127e1fc8ba88933127c24c42f185d60fc41784c39859602b40884c3787ee0ffa61acc350842158c1078a9a986b053c2698ab0948f03bc5234c3387fe30c656f858093b70b1c4ed4c2f854a049c0e34c2d85622eba615c05f163530a625f8578984f08d4612c0d31629308e2a589a2984300dc0e1813c84a310f4241424f84a20a541274af7808e2bda60fc03d05e530761d28546969310f45a44b05843a048a271c05309c51c861c5821d0e4105165828144983701541b549df80a6277a2cbca97043a165a588c02b0866048200ac015162130660a681e093bf116c4ef4ae7887e00e45734c1788522bca60ac48709e2136a560cac10add304e01b8441038604e206dc0db000505de212817708e52db60338b6c9823091c3ae4ab7805610cc0118ab715e5303e16d8368981b13540f1448188c61202605c05305c9302602482fa8907121c584432b8656120a603c46302c1301616d8370980707544834c0188fe0cd2191c3250646) (ReplayFast.packedGroup 6 0x9b426b427583ba202413a87fc993f084c1304ab182960b1c5584c25857e30925fec20917f9274e05d80bd13a52ff61368bfc842b158c10a82aa991f146c1f580d10b8122ae28c88aa991b06a405689da98fb0ab46234c7590ea14cc2ab4c63822e04640cf4c518812136a10fc0e1043d311e15f8bc384f60b3a5b3c5cd0c822eea58bc4ff0a8a2ab46544aa589fe151245ac4610841047e284811e909713fc5f6854483bb09bc13c8836811707740454675829613da10fc2c30a7a18a424f411f823e087a26bc2bb059d1226204852282c70b2c0b1441f807e2c5a1d6c4370a4506c60e481c7006e2d7a01ac037006a08d20a8c151109621520a8c5350a6e22d20a7c151029e21f20accb67198202820a7caa5029e06c42b08c5105962aac1f9815102b2281c2bd84b1094e13c46348489075a042406a80d30cea107c62343ad82060eb2244c2cb054a08340f38c63001a2f0a1d6c2ab047606bc09680a082b306c46288aa50ac20fcc28e851f188d053e0a88c5103622a940a7856105962aac31b81e907e6147428f80ad1546135c1d684c309120db20a7c6370a3e14740f4857918f215841658aab07e62fc42cb814f08ee05640f281091672021c09681a0988f2a8c6234c6d89120dc2623c2cb158e13dc0a78c7c97b700bc0ce4bc395462dd258dc10316352d9e007800501410eb661c833d06e20f7c1d68620943311d4180833493b306bc04c83408ce70284084440f85fe2f6a0d8c151081e06c41428a18836316240d88c51017a02cc0568a14836316240d844f7815a19ca0d8c40f051231440a8887d015a326c56384d503ca0a940d8818f032206244ec84f7016213144e9843d188d2a960a88a198e121cc6636878c8ce713540f2440f8ce6103a33ac01b16ea06bc66a4673841631440a8873103f21c2433a867314311cc6105878d0d761adc0fb873114332c8461787e302160394624801a881f103c0a8887d8f561e340fe887c881f103c1528ac718a1103e0a8840f0f5a07e443f440f98a2135463a8c5102a22a9450c841f081e105c5b38674954b05442848bc303f20adc41b8aa5110130963258582943308dc08b823901a603546288b7517ea079450c801a96cf30945b3842103f21ada612c1f90d75056663780d502b12f0e3c68c250f021e7c15d82b107d62f0c1674c798d7607e433a415981a62dd45fa81e502b2006a63ac2cb18a131c60d78bd498df046c08c81e298cb110c1b04c63891e078c0a7842098c3053c0f24b678aca2d9a26bc4d709b2108262dc0eb01ca006a0b1c0ad1872058c03181e0891f158c6304469806a00dc11e416383ce078423481628117022c2474c5182a21d925f5c3f117d5313623f84fa988b2dec5bb8108955f13fc5578520974f14dc5d345fd8bfa0e6a61fc38707bd30be06a8c9e984b31e43c64b9f8a12033c5504b3f87f214f424f838101c20e7a58dcac5173e08d2562c235088a08e2046c36f06d2043c0464aa584ee14d46474a9b80ca03c23f1c2c90fc51bee10586fa8ecb1d946384a8b833e069402c8ac8940f0fbc25a857a8de711fc19c468d80aa01ea0dfc0ef022102361ee808d06862e5a0a8c15107e606fc31b857b045312dc2c641bf837e049c0a88229184215c434682cb09511a360a881bf024e08a46108571097e12b425b81a9038a158454e851f0a3a1a341658aab140e0814379468d8d761adc431887d106e10841bc814f1102067c29a845f151508a611487f1045218963e781f510f908a60a8851f0a3a14240df8127096e071c08d81ad154a2a6c135828518c607cc622868d04521f0421086250a6a11dc320857f098e13e2552c1bf024e054425b81c702360a846528097013630bc28486bb0f9e220454d826b050a08c441b85350aae18943208cd110ea2fe45eb8ce4953706fc0938151096e071c6528c2f187d1d463a88731040621f24f2c0eb01ca316a0dfc1bf02a215843898a9d051108a63e089e50fe906fe38981510ac22a9454d8aab07e606fc115822902122a8c503c56107e6281c25681a9030232445ba8cbb17c605640f04aa585961c4a503c1c31956089e1528229038d070e0e68233021106fe1f985610af606fc15281c3184a08f20e1c227038506fe15581bf046d279629a85568e271c4c63246278466070e0e181088b8f11941dc44a98ac20fcc31b81e90462089459f810889232b4465a807a881b036461c4181826215aa0a8c15105960602047c097011d094e180836e830312a4440815105420a7c66282c9106e06041358c65024e2a940e38103197a124c29a823b10c614241f686270ad10606254815105420a7c0c08c6484a32f2c24884208303049c62841518302279425486b70d7605440d485c708d2313458d8c39081a04cc1298063038e07146468251188d171e5628150830312a44f286b70d7605442e3820b02ae052c54e8c750e62152c0998cd70301171e2548881106e0b0c4f2813f02a206a46628a0703ce131c29a857f0c8a191c54a85c718de0a3c13b824a9973083c2a24c4d8aca121c626484b8a66212a63aca9d0ac615942104c258206071258dcc75161128660318c38940f02b40a849f38416097a4f2c1510352330a0a8c4a902a227943e786bb18ca0a140c78191106e22042c4853503ea21f450c8ccf02322b2458d8c8d08d2272c4f984f70556))) (q (q (ReplayFast.packedGroup 6 0xf541ee834308c2083c2c4423185be00641b6836f09f20f541ee834308c216242bd8573023631da107c5730af506962c483f30af608bc28e851f0a962a8c0d284f309a213342b98b090236068437d8288834b00642c483f30af608c408484f9094a0db41b78343068a118465180a080330064278836509a213340d2820f003b045c00e420f841e1622282c3f30af50b7e26a8468841f31d41f982df194106962c4854b0032022c26684d106ca13c4087810b05562aac0d283ef17d62e4c5f98505041d06962a58589021e2aac08580ab18ea18bc1f981a505be328c28243ab857e0a72113c3dd06d1060e6718183030e258200ec11b038d006605580a5003200742c484b70a96043c08583f3155615ec55181a5190e089c04d8c7f019a0f641c383aa8def0f941f1885e886320bc250885c882b0f941f187d8875710541b44223990e325450841a58ac20fcc0528109006b04145518c86803b006400e8beb067a0fc44fc84f9096a162200ec01d0dee29f401a83f3015a02940558c0f190e0424043812d185e06940ce820b08ee2b2201ac01d006a00641e18222806b00d40434223844627ac05b89fe844b10dc21d8236844702f405d89d0811b0f8c250401d8dee16242a5816700320f0c1f980ad014a02ac0878aa31556321c08483ab06d2023419e8223044a32542bd801d007213d43ca8043143e29cc5418a7708610eae37b858907e602ac2a5810f155602945518c87021202b4550810b050a00641e18363082a0c0c1d584570a0a2fc40968beb0f2a2a140218a8114aa29fc51581b903aa30423cac37715160dec0f7879493f313d44fc835a8c5f16241f98bdd0012034c5b7441587e601843178b4b09f21054063800918b1294627c84b70b1117b61f383e310e115d655c856c866f289c534824714a1070e2f685d28033006423f81c3066a13e42c48c731901070e00c847f09f20d8c17f81c30b1232045cc41c3825a06940d08b350b1200f42ba8571041e08ea0dec03f184d006619b8ca700322bb42c484b70af6147c0de833519660bca0dec589096e152c23a8aed0af6070c28e851f18ba06f236bc3e507c61b5a0dec0ab021e303c0de4c5d844a043c6078c5c866f329c00c8ca9066a0cdc27c83bd087e337419e82f2995313d4653801915da16242bd8ca902122e140434ca984560236056808c994f00646394ca380160034650cbe30af531ce005800d15da0354084809b0072286419a84f508f631cc651858898e7002c006808d152631ca619c3f7186532261f7835a841f08341074c81896212d4179420f854e083c6404c5987e612dc25a8b6f810e042200ccb450031190e64a8239046e045c643401998b2006427c8339087e0bcc32186f7815a11a200ccc5905fe0c041b182db09ea2dbc00c410787e20d6a00cc58917ba0fcc2bd801901a604245f186f7020d31665a28c5898ef2b1c2344c5981aa2fac63b84f90672316408483f30b1131de1b182ff001213d45eec58918ea0fcc5ee857a98eb16242a583f307bd29f608b8a7c8cc707e40f98662847b0a2411e4a7d8232067253bca7714fa0c544f542eb887e0baa62cc43f18b1315e13582ce98870fd41ff4c4182160332613c039007a310259ac18f077a0ce220ac307082a0e221d5c3ab169506f604b8aab166a06f465d470183de1f32234c70108d130061f383e510cd2cd65558c7705551c0e05980b513d511a623481f103de1c0a234c75f03ee1c3a01ac03508d22cd421e843709f12eae20a84090a412c5e25c8cb295db0f541b44aa7985a0ac45534aa18832313c2474a8b86f60ddc3eb4a7187ce0f941f1889a9423042400d83d3019927c61ec8370915708e427f87f090fb17bc201470183f207cc0ff8700863f01cc1bd831e90470bfc60047f1958a3222315c62b0aad1f3e0f787908c5718ac20147ab8ebe0adc3e9400f801e315a3c6c43d09851d461f98ca08c7318e445588248c73145465445ff94c227f405c89e8820f041c1ad80868b8b1114294456b825215aa291cca7142109c61388a6e84eb2eac2ac41bf837e1d420eec87d16f506fe0ee8c43037e053c2918275191a08144118851055a311c29a85cd0b8610342ff4221855a0882291c7ab037d122615682af0ee50ace0778c3884eb1fc40df424b856215ba0dfc14f03ba22040df8639091218dc0f4814f101212dc3c682b3106e14d413a82c309ee1424104813f0496148c2e246399542122641b88810a6a09d4404887f0a2a0a1c5388a6f154a13fc244452390da16fc06882208a0b33940818387019a0a9c1ef450388d614120dfc1dd0cea2a845458881029e202443f85150f9e0b240df847d08fe06440cd8cc913e2309c2918503021613fc13441bf8592053c404851504d61adc35d876509fa124c2598aed0c72166c63a80ef037e13ec61e8367070a14fc1dc4a8f8a662a3a545ca8b154307a425b87649517053c404887f0a2a09fc2928a6e93b70344550487d8022035a312c40908822a2a0eec1dd0c6e053c440887d13b620dc13a85350c4a0b2c0d48b17050e29c24edc1dd10fa053c0f48637087a1584164862503520aac109852683bb053c404887d0c4a06a443f80ad13b6077441b8209191e21b2660c4430a4d32f622084c0996b14dc2ab424d84de0932655c47100d60682654c5131039140e281852284db) (ReplayFast.packedGroup 6 0x91615482a303c60bf44948951048a0e64120884f0992213217ec459048616e42f382fd126e091e0ea82418f7e14cc3e2414185520a8c0f182a704be250c495895b12c6091c1cc81408333260418788e4832b045c15382a304be013c0d1843b028615942b18a810842068c1ed82db07720a9c151825f033206541d7824111c62644187897e84830904121824712550ebe4648947061e25120ccc2db054e0a8c12f8167061211fc0cc81b712ae0f6c16d83b91396090c120c6a70a661a8a0dbc5610b0906664a1892b12b618544b3419587b60b6c1dc82a70546097c35086cd0da614f44b38955048224ea0c5c8d9130e0c3c4ba41438ac6334a0a0c1d50f7d04be4b485531395013e027812f061200c4577412f854600c4027830917220442027c195031606640b382a3054e29f42ea812f12c225340278935028626240a080c1065226dc13087bd00c9050e097819914fa062c559894c8283066409789a4809f013c307824108aa26240a08a35136504be53e8af10baa06540b3812f036e11440a1893316ca257a0a1c04b08a20ebc49588f90a9a24ec12185c9028624c40ea8367126d153606085bb12610ebe2288b65167a259c06085bb12b506de0c5812f14fa2bc449481b714ee251c02882f8836f062c018894b00b62442097c167031606540db86190bb20ebc2258451025e29da1d7c16714fa17542b18903143e012c0a3823f121623fc23583af0a9923fe57881670baa11540a3823f00960f742b183d707b623fc2a684650216241a47fc39705f6042c47f490b832a242c08588fc9217059c53e85d508b2042c4854a1f9206062c53e8af1143e0be44a34a1f831606544a18a2b143d2446194807c825f062c16d80310aca158c08b8a8108422514222812f12a62a5c58e8910945703044a54903831629f42ea8a2b150603044a5804b0216240a541ca7d0baa2a140858a82950b062c5424a8b8752150a542c947009a042c47d4a838096014c47f4a2b8316065453e85d5021628ac025890b0aa623f253ec617032a062c0cc8167036e25844a68a7d13122d840cc818b02ce065430b81b7129a29f44c489df033226dc53e8989031625340b3856303aa26cc519823f15592a062b28563022e0b64223842094fb066453e89b70182269253ec1990316065416d89610aca158c15182a7022e14b413087bd084211142a889b4946b074c1b389048f7b253412182a90546119c0f189b303aa1ef4509c329134906de2b283dd07ae045c0db82db146a111c2818a12946b28d44a1895908a2295651b84ed12b928d616d856507ba158c1eb8117146a140c210846714aa154c4bf4a5596ba154c4e14a35888211144d484510aaa254a4d4c61f0aaa26f20dbc9a9146a29dc52a81cf14fa251c4a28429036e252253ec9df12da28dc276898294ab29dc52a895b12b210a40db895c94ef113c228894694ab159430f8a5508ca136c26e8a3712f230544c04a558aa625fc4c88429036e268251ac5650ac6045c16c8447084211945094a2b9286287e2a989549427284c4af89671686153c4b24a138aaa284c2a989ac94272d0c2a989c6935326a44ad898d16ba15544b6898f1686261a4d4ca1312c615544e08a1f12f62d0c4d44a1f885206dc4ce4a13889e13945ae8473084e284c51e8944942728f44a98b43129519ce214842712f90dd61ba849b0ce50bf6028839905f90006185834b085a0be40008af2828b11440a249d7857e0f9c4eb49e189920a720b9c2b7093a19ca0b5ca3502e605ac4f04a1188b62c32092c02b024927fe02c81488c97192c5e449f787ee27e45e4488d86f60ddc44649eb87ee27aa10fc209043d275e1588c371866181c3088a950b3a32b42a882ce8abb144c1f6855d07020fd41fd86050c0e17c454a838d0ada15a4148834907a12746167887d0ba5273e56f8402939b0ab45e145f3978e146c2f9405f80be301a417c2c518650cae013832a8e07029c63844ab87e612aa339c3e71581186e6438c95047515ce5a28b5a87ab0b0c3dd430787ee20bc1ff4065874e0192118c2bf057a0aec3e2420f816602c405a89ce834b02f405d89cc80cb0194183406788de108201ac06713ae02dc4fb4019834a00d400c823109e2007426684d10a96162410782ed968a188a118c0190e0608c405e89d6837b06f41764251884206b412842318e06284a0d2c019034a0dba0f2cba51081069601a854b0b1200641b68343096e0f542bd84b709f20074230857282cb10241834067816202cc4e840358032069430d84f106da0f64602836f0b1215c401a811908de019c0b28bf10b6a31ea01ac1e5034a13c427a81a30069079600c81a509e2186c1b6834506860f741ea836f09ea16242b884a5180a08c456381e518720b2c5fd82a51576019c643823a846308c40d986fb05120684116812d0ce5186e278836d0686129460284f504a6186c19c84f1168a0dba30dc43f098a15c4640861b001600f462f8bf093f32ed432449eb98621002417cbbd0c091e560f787928c5f0fdc5e444bb83e60b7e0fc876a8463115c52384ba806b16242a5801907e611a456381e518720b2c5fd82a5035e018c01a8b1b021106960d28019046229f416f84f309aa134426681a3189616242a58573041e0f4c31182db00ce2c240b28b1918f50b7e0d2823114fa00641b6836f09f2)) (q (ReplayFast.packedGroup 6 0xc401b88c50172239a133c0210ac20a9c2208445158a2484491834b0e8a1d2428d871e84ab2bc42b285630cae108423685bb1289091e222860e8467158c23682550a8907763a0873b0a361c720e8c031032f08b40ee418d8a9e23820a3c03b16f104de4dc854f139103e60b78956809f0c2407c813704ce013c0a38313061e25ba0a3c8d50616233a027c0f9061204dc133804f11a60bf44b6413786122e2c096c02107ba0f5c1ae8c1306b503e618480210101036e01082a9026e04ec22081c8809f013c024830901b62e2c4bb40db809e0c245c5856312ea021c06d897e810f154c2a78959048a25f2022c8df11920aa415181e302e20112027c04f062e0c6c184802116662352027c0210092091c46d83091665012608b843b0d9901160ea870c8043013c0108049008a02dc476818912b6040c2a6404f822e01140338445009e06240c6899912ba15544cf408592c225644b2891309ce3212033c5650ac60b6c033404f817a012601080450312063402785650ac6045c46d88cb11a60b6c237804908410086010804f008a063446d81891196158c2b080850aaa14844704085808a0634027802111b606244658049888a15544704021804201140c6818912c202dc07c88f10206247a010c04500422a0423680490aaa154c35189c6809301140108a8108da0624264896680430c5422780450312059c024814712b22594042812d024e295401086190bb2305c1a380b7016623a404388fc828f01240228147135603dc49c8553138e06561d4804a828f0114042823301f203dc48e890f0a92154c4924085888a158c2b08528809301140c480490aaa2562024c167008a062418a844f00922d44042404b8ac6012a042c44f146e155426e83ae809711b42a140478ac6036a022c045009e232405e8948808b012c30b85d5009e0114023819702ce0914470854f11c62364042823f04ae2cbc46340858ac6307455688d316b2237a025c04f008a011c0cb845102ce15941ee83d7022e012c46782d9088e021412288e1084e153c23988e30a062c0446a408589da2352025c04f008e065c228804b11c223642b1854f11c62394042830d11a6036e23583a50a8502160b38561146e13742c3404b848a0112023c1970096021418a80470c61021602585d50c2e16dc2ec819708a201140b385630ac2036c042844708b2111c16c8117028e109c4d54085848a02120bbc42906362daa06dc04b0baa185c0cb8451008a059c08b824501b60b642238147084a109c4c789bd016e0c8417788f4828f051c18e8ba2828f15941ee83d71306267c2818b0281b70114122804b0baa185c2db85d9032e059c042c673010a0c7418d896e810b1144239808509da25ba042c45108e6011c0108c1706f2260c17280b301b62672025c047032e059c042831d062a012c22a899d1306036e1b38900810b01141228167008e065c0bb8455009611e404289c112120d9c4c7810b032a24e2042c045032e05dc0238479016e18642ec86170ce62bdc0e8816708aa012c2288147047e0b0408a826b0ac2153c22d82d10042305c5b58a970a2614340f9859106760214324857f110d02162d5808501b603ea23cc67302ce114423981f515ed116e2b1897f155a25ea122c5630ac2091222cc22f0a5105de023816708aa05dc05e899c82ef065c54080450ac6158423280b708b611640bb854f08f2131460f85c511e913162b185610b8a26f223cc4470aca15841178127137a23d41ac84c488b3065c02280471682116222dc0bd13411166540846508ce158c2b089910a9e263c122c22f0b8905de2748176832f01140cb804f048a236a123c3191331091605e8998808b013c02281a280a7158c2a18545072e08fc1204045848e013c15182a7008a11dc22f847904c2014c31a418b8a66272a029c11708761b345c581b70332264a022c11708761b340298247008a013c2b28563150210840c5824485fb0c644c14245817a260a0c5c2a3054e062c187824504c20bf415382a304c2059c22c845b08fe1b4c29a86a088b706dc4ab445984861a9c299824085fb059c4aa845908fe0bf451e89c288b309dc350424583160c3c0b385630a8615141cb83a9047e252c120ca231421062e0b38563128a116c120897f0a8615141cb83a9047e062c2e48b55181109064a2845b02ce0a8c153852d1626090c13085b90bce1a9c024853305f60c4c4b74053848a091c022804f022e236c21d86cd11a6014c54087bd119d014e464845b00a6059c15482a3054e117c22e826111c6078c46f8459048607542dc82410bce2da23dec2e10d9a234c46485630f7a238c4268a8b0315213622d805302ce158c2a18a4b0a891ef646988c902ce090c51988d306162352366c5650ac60b6c45a46a3888e183e2b185610a41153607c8918899315842a78bab12c9091e1238959150209144b08477075f06dc4b44247809e068c02788cb048e256c187894302ce0ebc22e84c8875f250c0b383af099328f44b143af82ce0bf4279896885fb159426d81cf13bd091e2b28563022e0b6c1228961087622d2122c04f08e2068a0cac451008e185c2ea8af1149217220a0c34f15e5011615382a304be013c0b383db0346050c0ca844b08ee117423083b9008a06dc4e54045808a0a8c153825f0282091415482a303c6251c4c68243048d) (ReplayFast.packedGroup 6 0x111447080298a9e238c02388d8802b003404188cf0696236c26f84c7092604b401082a90546005427c87dd0e8e00a40f1818300c22b84122818d11c5020e010807b80622b72014c747098e0aa415181e716da1f740eb8086802b073c0ea8b6d119100360008983009226640068001130601244cc82db0aca0f742b183d70ac2045c222850308b226842a9895c801b267c2a789a1008e265a000c029000200344cc8015133e061c0c2817111aa25744a48b8d160500560c3818511aa020c4ae400d85ea089c014843b00020bd401085650ac6045c22e8421001a15942b1845d002a0f741b581df129205bc03d88d48053000409682f5004215941ee8563022e099c014843b08ba0054210800d0bbe036c07c84db022b02b41b540f9855213cc0e480b5121a077c07c8b7711c9036e2b2856109de1302014c2670002008406d80b5120a077c4a6816f0052236a06dc26705ea0f741b580010042077c06d81870052232206dc1710001021e482817111f502162b28561197900a602a8b0e8003000404289170052040c4754029812200a40108001010a245c5ce803b01b608b40434029800204b42b28561087604e44bc80290981021e4ac897d0aaa25da042c001025a15942b0808512f21104260826709e22602042c00112de04b402780210aca158c2b08117092604e44bb844f084a139c2398617010a195c3a087390e7e128c38284f9010e0954584897f022a2512043c04f00421584222813303ba25f2042c001027225dc227804f12de0bd41988335010e1024222814112fe02140298944810b033c5c68195010a03d44974141800204e44bb8425089e013c4b784e708e6185c09682f500420f742b0811504ce25140ef836a810f04e400089770282021c4bf411595e2175416981150b92284429d853d0b221d6424b874a8283000409c8977084a25bc2b28563022e0504210846d08ca2514271897a828304e40008977084a113c027896f09ce11cc30b812d05a600842b185610cc2193432d84970b22142c290897c8273000409680210aca158c2b08117087600a409c897f08be1084330865b0936197a09dc45d044d04e6010804f000210ec014896f09d61d5c24085350a6609044a2402985ea26042798226800304b4169804f004215942b18561022e0004014813b085a04e421d814106961ce43a4865b0cb21d2c57984210bae112c22e845f08ea1d1c26f8495138614bc2c84141827210ec09d8001025a013c01081170c1e15942b18561133e0bbc1c581b70e9e197424d842108ea1d3209cc13b000200a4096804f0042158409c8445028e113c0a0899f07161d3c3a2849b1475050656d8ab50281051e4cc89b506960e2c3a24139827610b40008029025a0b4c02780210aca158c2b081170272051c4cc834b0e92196c32c874b15e61d1c24a84210bae137c22585d5136616445848465129a26dc29c85c8828f04e409d812d0042051c1a584e70e8d051e227813b0002013c2b1856109d20b0209cc13b085a0004014804f0ac6158426e8139089e11cc51d86190716176456d81d08273137409d842d000200a409682f5009e00842b1811713320d2c39c865b15e60cd42ed80310c3a04e40da8485187a26ca09dc001025a013c2b285630ac204ec4cd8441098213740a38999089e0b0651d838b03a314844cf413b800204b40278021048e0b9417e813b07161cec32e830b13620b040e8430b804215942b18561022e304c22088f1084211d426042fd819e0f5c048810885cb113c17284ed14350b96000812d048e113c027802102760e2c3a283791475065e58482268283113c2738a36827700844de8c1311e90006010813b173a04b417a804f0ac200044cf8141032e23bc17e833505c90bf60108b9d133e158417e899b069e06da17ec43b0aca15840a384c0836f1d242898744832f00845ce899f085e04b402785650552158c1518561022e304c4cd819708760bbc0db86610842118c22e894903c626740ea8716836f15942b189a3036e11d421085130cb90bbe2b082e58e76144c3a0419785ea0b4c2b08999066a113c274873b0ca61d0439c84730a22125c2024141800204ec01d8021032e04b44cb82e500422e740278141165626620a0c95d1336267c217844f135218642ec8141020623ba0a0c02502810b960108b9d133e10bc2b28561088213040a3899905ca267427889a285cb013c0108c0b12920164587414789ea268a000c13b025a0bd42b2856100020d2c1a681470876074416084c109de089a160c43b009e00842b28563022e0b04210846308ba253c51e89ba8583195c19789a683a300840e88c13017a23720e8c0bd1185051e1a58147069a00845ce810311d223d42aa88f0828f00845ce82f5009e15840a3822d088226f40e881dc800304ec09682f5009e008439c874500022df40e8c1d10669000609680210ac21d24289800084730f7460d807a800304ec010812d0ac2013c5ce8565047226d42278001137a304c22084c111ea137450d40018852113c27384730c32185c2ec8af10001099e17a822684732594010865b0aca158c15182a7022e10ec210846308be09844a989c704861c9a09dc12d0042246c11c813b0e8a00842b08749048a2bfa11cc02106960d344908c1311cd04ee096891b04ce158c2b085211236008415382390276)))) (q (q (q (ReplayFast.packedGroup 6 0x168c49e400d809e011c01189b90042264c0328001128215942b1856107b6117401986550e822cdc21089c9084610e44c0800d0bc628444ab802b8b4608cc1dc400d805617642d7800d0a36048a023c0231372019439e8033833602f2011c9af0042264c02c8065004608cc4ab80470002250421580211326014c23289c509c6268a011c0bd1396011c032803301c600844c9895700ae011c000894100ea019c4c08b3111ee2d4c011406788e2019a03ac02113260c3406089808067272c010899307b624f41dc83990066255c30a80598622268a019c021132601940c780590e7a01fc18680331301011e000817d1281008600089410042011c0be89b8808f00840bd892702ce01940008941054e118459b89c9047608740238981071620444d78b2d00e9011e08089ae804301944d78021008e26e4230832716c6040449e8927033603cc4724067968604da023c001128210ac01089af008e272c1ee83d701ee24f4033812f124e2e6c21f859302060d7a033c5ad0baa2cf42a78957139204642218066825f00044a080270ac61584091832b04322c944e440f7878226ba010c021017b239405e89a2804303dc4c0805b134600044a08021166223da07bc98101ee26e418b89a281ef260407b88e50632268a07bc461130201940008941054e016c0cd8149166e249c11d8721139103060198aee808f011c4d7406580ca25a406081431396154416089c8818325a42b089b90aaa04bc55789c880cb05fc0bc899308de0304472896901ee24f403289ae82f3013c0bf8119018225a400089410aca0aa42b182a702f226e42318421086e10e421a8225139206644df81c7043606e43b7417992d20304472817902fe0974097417f847e25a40008941018223940bf801f05460a9c4ab826104be16d44c985c90b6e16bc5b989c9135e099c1d48123147e10ac4dc417981ee24f2060c969135e030416c827b000225040bc8561054e0b044e4823705b6064c57e872285b7158c15182a704c2097c22f8a8a8583158c2b082c085b300044a085630ac2086410d83ad139109ee06085630ac209ec160c4370a4109ee0a189cb12d215444e440c192d20304133c0011282158410c821b04ab14944e440c1937226bc12a80c11326113c0008941085625a40bc856104ce2d0c4c0802b061a048c2d885af0bba186457984730c3e0d1c26e8b49137d099e4dc89690aaa272212ac12f137105ee0b38001128205ec0b488e513fe255a126c27f05021c6a123cae7198215ea122c04f0882120a121c4ff193d08e62998bc8809f013c607422f86fa100a116c3f71609078e16289e082730fdc09c412d93f22e9203dc07b0061045656f83fa820f16642b7404f809e041c08a83e5045a1aba08ac11503c60fdc0968400845b04540f18107098e1b5c1d54115820e04541bb84d50d1607cc35741e38d96045426a81f30d2d04b608a84c70c0a1904116410785ba0b640838115025a124c25c822f03c619f40fc86c483c70f9c0f1856e845f045425c86330c8208bc34086cb03da326c34b422f822a131c1fb822d8b060afc16284d50d0d078e15882b70cd503e655985ad01f1045620b841b022a136a0efc28d17a5077600082a9038d045616d82dd022907461a4859e83930df444641b787fa17ac305417195c60b3a09dc47f00f9013e0b8804e825b0fbc096404f8276013a0c3c0ff0b521744167413b98f21aec37a81b7030e0b7416c81c907c20fb436e84b90275072613d8515056217dc2e0863f052a22fa0dbc1710b0a06fa0cbc4b7184106563118108831b18b42ad4185857e06120c3c6e701a2013a0c2c2ad16ce311a0c1c58d037d05c62b083f3154505be1588cae828f0afc61941418a86062a09dc09f06c104e61bb8400826703640798111014602fa096c2dd05b22f7a07cc1b91621036e5bf838e810f08241264085879a1002041c607080501ee43e863c80c30afc167404f829e1a6a024c4090826130a022c42b08e500fe5738ba9021100c615b849d07ce15ba014c43d0ae22c9a010c34d156d00562438c510981003601582e68003152c4d1800d017a0084000841f006208bc00a88d311c2012401488da806300540008a81088e0b64010856507ba0a8c1eb82a7022e02f446988cb0092019c281846711b6232413088e30486011200ac2f50aca000416c8563088e065c0008a81002a02f417a813b11b500560278015017a232446f81711479005605e800115021194010841f11c6154c465822f031900360418001004200fc11c4001800202f40064001801a04b40008117002a10ec024896d006201844c5834b044e15942b1845d08421b7c279899280c30004024812d010a13d44c9403180020054024800d025a13742758085131500560008021002a234c0188238802b00340968021022e005403d806111ba233c6098441010a036c461806709ba113404388c881b70b6c006812d004215942b1811718261104042806708421374225846711e62544043c17114350186030824705b615941ee83d7022e269c4d584410a9e140c4d6406180b600c4010806080f7005416d800d025a013c01085650552158c1518117136225dc46d8c13088223c40338421069a253423389b303c6075450987d6802b008403d801480c30ca403f4015802a0b6c2b28563022e236c46f84670842) (ReplayFast.packedGroup 6 0x91401e8ba905e610fc28240f385ba0fe41cb82d105a60f8c173816512e225ac1dd832901e623320b2c2dd05ce0f8c1fc839705a60bac1dd898502ca03cc46b42eb85ba0b9c1f183f905a60bac079c3ff05a20b5c16986050c0e17e42f8839d01e60e3a175c2eb130a0cb446842eb86420c9446b416580b605942f042e787c60fe42af82d705aa167a0dbc1b706a50b7616e82e70dfd0ba60a7869885cf0b9c1fa826102f50b9e13386b884c3181c2f8826085bb0b7437c42e583f219fa16ec3f5072e0f8c1f982d105ae0b540bd83bd0c0a181c2f8838f071a033c28481090a0a2b9c4b9897107a10b6606882d884c30b4416b826085b72cc45c0824484a30c1403e41c38386094216cc51904a10b060fc867a84eb0afc13a42a383f219ba13ec28f003909d616b82d307f214cc2fe8bba84df0a04553426785a20b5c28983eb15f630b2130c51307d60e3212dc07104fa03fa128c393078e0e52126c0f7022108e61058285185e1f8c00d4227835208440e38aa9006e006a10fc283049907561f6813883a70f1c1e285330735008e5e380230c7a0f2c2f7817a837b0f9409c417d829e204a0b6c48718d9002e005817c8293002c0a440478016011a0a0c00b028104de0058136825f002c097411980160462091c00b0245041e00581068203002c08040f9801603e207bc00b01ed02f600580bc80ff002c03f4075801601d2033c00b00cd0196005806480b3002c02c40538016014a025c00b0095006e005801a82d3096c2bb400b82d206d4005416b82d6294c51c816d13d106861be8172833b14cc13a8bba833308445eb401f803e10ac2d686170c190026004800501e105e650e80f313cd05c61f8817882b30fdc11c414384de087a09dc009033104962198124823b12bc19f41198ac21d42007c00f02b1045e17581bc808f041c0a14027855a2ff2010c4350c49007613b8ba6802705c41ff400b82d2007412881690042009c15c8047022e124c08c800b002612dc25c81f30d221a2415883ed0ade07fc31f864f0b3a0b3c135813b0339009e013804783e6011a08dc5610555009e24984b70972009c0f98688804f046c08e82ab001a09840f9869105620fb40ff856f0c9e18fc23f859d18ae318a010c25102d2107420881190016004c08b86850546099c360809f0d56130426e81f10ca2068403e830908fe0b0455586c70206009c26381d50996008449f894d160e25141918226804f0464013895709e22542013c68503e2045c0e982d9128224344dc8927138a0d9c215802713262d4c09042d989e226741bb86b68583043c15c868507da046436386b706ee0a740ea81d714150a8e0b4811b022e07120d0c119022e068423f84f50d5201cc1b989ec84a305a420e84110236045c133801d038a027c26082cb04a1099e2b08aab05960b0415182670d790b060b484b700390a8e10281f50d0909ee00c814e84cf07cc3474261857e0af434941a5850a069212ec2b1186a15b212bcab9188508ce1078295191d05a60b485611556095c165866282d3095c11981f90cca19e40b4866c84af08cc34f86b70d620f8c25086c68467095c3338233058e0972119c6670466094412ec1ef0d09095e3318233058e094608c811b181909161f98108846708cc35e81fd0ccd08de0eb81d5141904ee09d8c62846707e41028676810f14f4043422584f208246474215857e083e5e3863f0b3a27320d2c14b15ad02de10781a513aa02dc4fa40c183ce03040f0418b83ce31bc07b417f844a20e435281f303f207fc3e187830e5206a40e281290e0602b416581e7031608540bf42258206214441c8225021a042c11981f303f21f0c3c18ac318d6131c42183e50756215a119c10310a220e41bb884318d607e43c14225907230e40f987c284472f1c55c83fa843710dc55f41b985fe14aa0cdc38701ce0ed20ccc0170022013a0c9c3f3097e027c5c94191897e1d520c7c2ff0765062e0d481e1155209140e240a78352025c0538bd482ff006c07b8c1882fb119455e848700a505ee1f183fe82f30ba404e835c82d30ac45d78a9902dd00e601c8ae705e6110c2bd404f809e190a0a4c04f0c35050e02782508283013c6504137809e088a097c04f190d048e0278c5a820f013c61e4101809e339207cc04f18fd03de0278b7481c7013c57240c1809e120a05ec04f179501fe02784aa80eb013c2cb4067809e2fe2032c04f17e101660278be280af013c58a4053809e1652025c04f0841006e027801a808f1a3c102868480670f9c1fb8c3307fe0a342ba402b87ce0fdc083402387d617ca010c1d711f60f741eb83db03a6300a006c54b135e008c4dc8065001a0084000894102d2255c01583be801b003401189b90042264c03283db008e117c0a1803304ae0ecc029810100ad011e0068023137200844c9806507b6011c1d883b900a6012c02bcb2d0331012e59d804a80a700844c9800d004626e4032819b0097239418989a2808f0efc4d740338ac6117c2a1400d804626e4032800d072e00cc4ab81910096062c3a14033809e00844c98023137200342b285630066271422e804708421b3c1cb85630281011e0008941087210d44c080f9137d00ce0108a3d1325003601189b90042264c0328047001a271422980330bd22d5c0158b5912ad00ae1ed802a8067284417d895700a2)) (q (ReplayFast.packedGroup 6 0xddc45341c394e20ab415f83f704f2004a0d5c3e5113904e65e38ab90271023e0338057011d045608a883d0356203a08ac3f7022a20c441987fb10760ddc111411587ee06ac5d28803022a20120d5cb2904e1053640581f50f65052629a8629174903164e78ba4802f005c0628b96812304bc64181ab0235020e298808280ab147402c81071432094c1808b3900aa0da41228345025d013e02788750122052462981f90f4505260f987e8809f0024048804f018712d4282857907de2e4c19e8ad315d2110c083824703aa2e12027c04f018605241fb814d037a05ec44a414d857e181430886410b3a18bc29681c303f207fc0a68707139a0b1c0d28770809f002404881490186314c0eb8377009d075e2018c530ac2181430886410b3a2e9463e81f3041a1efc06987b48293075c0a480c283af024462981d68187002404880c3140e142425a857907e62b4c170833d17de31d4435837f04e9030e061878b03ee1cbc04880090522135463480ad04c230e2148c1c3018700240c98091001212dc282887b0ac221841f284a1106a030c0cb81a915520b1c54e8037088a2d7c078827b80ea2ac2061c87b10c206f4304809100120f942508835096e1414284827b100e21ac01c83bd018509ee004856101a60832061c59b0b5209fc06888970ab603fc42c847100d60ce2048c0c30121097606880fa846714640688bc48187030c0d480090ac20fcc165858d03d205a425e80ad0181088625e84ad0095034e142812704161bec65b87e3199606ac069801a8317146406882208123062c04841c38522070a106c20d0e5e07cc388420d83fe07c43e641d790f607cc3f741c38ec607cc3c5418b83f207f443b409181221e2a061c18b01861f320c5c1f3041904561bb8114829b14d43bf414983f21ea2078c56315b1030e10287ea817302e4472408381061262042c083080d018e04185908007020c001404f83e61f6a004c009116621d40a7882104f208cc45440098582018c04281f903160b2c1f380ad1872326c62984d501b207fc27b8bf50e0e04fc0a6814b01e21dfc0078009018609cc12e8027021214243b88ce102922aec027418b83e6275c3f740858582018c042837d06ee227c0c581f90f49062e1588cb3092600ac45c408580c607e403182c1010a02b416583e7040a1e9445c81a90385024610287a4810b08140f987ea80c70b041f3809100c6326c62988610f160ddc5e784a3012a18ec31e85eb0bde02141aa406390ee018c3c58bef0341018e43b837d07ce162c5f784010c0e2a540c5887b17de029c1be8c39015a0b2c03188611346075a031c3e70802181c54a81a909360dd42b4828d0a120a7426381eb00c60a8c09782a7000208ea048c7cd012208360fa887683af31ac1f88beb01a603e408082d1153614aa048c7cd05820a4404841d58bc20062048c87b0f162c5c43081d50c0e2a54048818b900e2f1c435409190f60b143c58b1710c207541f38377053a182c2d08607152a131c0f881d70e5e062c05f8091194a124c43585130ad1062e035807304f6313442c418183520b2c61d848f030201d40f3818b01a6324410683db18810b0643c82c1040a22da168c12313ca023e1a2808e858321e40fc81f30f4e314c3f642a399222a740784293856a0dd2148c1f90e01099e05e822684c32f94078800f018609120fdcbaf157205ea0e1cacb075506de140801282e30bfc5c24165867a06e41ef8171070e03e207ac279046503ce0338110813b2fa41b6403d807a0bc416e82448133026404e801a81b710dc21a85048107099c0e1808301b60f9c1fb826107fd036e4eb86b2810703cc07a86ef0386099c04186d907ee1b8c06d80cf18d619c40fc86b481070ddc04186e281eb099c0e183f701ea1b0c0b286e107ca0ba20b2c3f70dd6036c0678c6b058103d613381c307ee03d40678165036e036c0c982a2807b00f43098bc10a0906de06783f7036e036c36a41b787ca0fdc174416581ea033c13381c307ee036c35940f584ce070c1fb824501220b9c07a86bf036e1ab463581fd0cd103d617381c304ce03d4635824507e615841fb855f05a20b5c16a829307fe167c30385f103f61414284838d02ca1ba20fdc2d105a60d641ab8971171225aa07ac26703860fdc2af82d105ae0b4c16a82910072167c0fd897112d624541d380f512590b9e13381c305ce0fdc14982e9850207ea149c3e305250b9e122809107ee06dc3568a070a120b9c1f186b285cf0b4416b83ff0c0e17c41c686b285270a4c63582a281b70b4416b83e301b605ea0e1c1c304cd0b961828b868387070c13f82e883871ae415f814f0d321b9406882d103850b76573850485372d2c1dc426784ce1be20e1c2ad0a32070c167426784ce0f8c376426784ce1bfc364829b05a20b5c16982050dfa0b7428486ed071a17d42f2831f0da207cc522869485bb141425b82e4853703cc37842678d92099c3764299870e039c0698a4081070f9416882d705aa020c1a884930a0a14241c68b7f0805020e2e5808285270a4437283e90db50a461f183e50da909d61f18b8307fd07ee16b82d507fe07ec302829305220f42079c0f304ea1aca12bc3e704ae17da13ac2750dd907ee16b82d500260a6414d859e836f0b4416a83e506ee06da0b2c1fb0cdd03ce16e80f304ea1ae201cc3f30072) (ReplayFast.packedGroup 6 0xed41828aaf026e04c411d403582120f5c122818102d604e454e8131006a0732014c021001a0a6406a816b00520f0c07c8b450202291c15082b917aa04bc02b8a710b1204a403c8377142a280405789ed065e01dc62a828900e101e643488a704de2272038ca61145a295c54481750e55015e14c81d70b660712029c513072100a6006829901aa03e4010800d148e04441508bd5025e0c141db83b313e20e14556402785e2045a010c00d0216008401383a70052065201acb490479009e006829902160084076810d004e162450180b1142d00a60858028802b136c00a8052805f0afc16283d4805303540474027848a03540eb80570456046a010c0970299003601083f1013e064c0068b170b160f0c0b28acd184623dc19680b8801b0084635809f07e2069c006802101de009c0f54021801a008461c802f005204742c48035013616241e1807100f20a2c10f89fd0176298201acc39006a0b245238525168a0f0c0d580f9070e084406683b91926033c08185410a7e012c038806b065a0cbc248812b0892124c05e80a70c0e182454a85a9049603fc13f882c814f100c1178377114901c64e98070806b00d411885d30bde100c1bb881b03aa2272014cb450072075c05383b9109614fc52382c90a4e00a406d8573022a1242053c1d707e615841ec8385070e149c06d8be10ae6045407c402f801a008461c80a7023a16240b88a47005e070c038c4030c0e2a540f981ac805f26bc51781b5072e0c2417f818f14f20f4c1c3805105ee07642f1809b0b5e042456a802f007629d44f78a4d00e22c42053c00d004230e42b083f303ae2fb40538a47059202ac0ec802901360a2c0b0810904be00ec66c40a783ae2fb4425819b076a0edc1c283050a4e088405381350136073201ac23102be0b3c4e682b110590086077810b050e023c04d8035074e008408e858902be148c01781948043039c0104035806a07ae08e858902e100d604d81150069023e07680e7011d076607c838716960eca0e1c37b06ee223a0d6c7e7185a1fe20b8c28702be29aa0b5c2cb0499057e1398279100104764078873110e008e0688022804303b408580a70136045405b400d80420fc404f8c6b067a2c5c0b58c3902be0e1c08e83df001a05c417f85c709b5069e19e815f070e0f7c0c7800c82d7039c0afcad515990476246811c80bb03b4085806700ae0d02013cc6b097e027c1f880e715aa2f9a010c3f70abe00841e483e307ca1bdc40a82bf055a09e44e68c250b9a131c0af80d901de043408588410412009c02e813f034e07640f587d882bf30e40f987d8829b026c0334139835215aa094c3f7186e181432085830446160208ac09b020b00bc12240a781ae006c04b824480a706b40e540218042014c08a80ef014e0a2c61c8139058a20bc183852d098e09945b683b917ee0f6466e40a7822a291c07785250b1230dc3038a950c0a190461c8139045a20bc2968129014e03e41c38104825305342fb8882814f15ac13682a5035a12cc11b40538042075c12380a702d6291c425815f0252014a0afc00502bd05ae14581d717da091c1f98561021e042c055816102be03e41c38b4b0772212c108825e82bf075c5f6816105160fcc04d824516f600ec0af8bb702d61ccc0fa870e82bf15c40e640a783ae00a4523884b014e04a61c380e7020b08a40cd40a783ae00a4523884b050e2fb4123812900a7035c1488245098e025c18382b901e500a60eb840b17da0fcc2b0810b04ea0e1c1ef8b4b06ca0ee41d9805300520f0c45e858c8043029c0af85890386291c082802104c1041652380ef070e084415380cd168a0bfc1b18105033600345b841c3838612844eb87fe8043149415f83f7021e042c07c82a3004214b431786490bde06f4200837d1146205c10788988043149415182bf07ee15ac13682a5035a124c260802104c609ac5ff8013040a0ab44144021850e0082151c3f70ad609b415281ad092612cc11b852d0c5e19143248a950bde092c0de817b113508de11b804b020e11dc27d4237870a141a0afc0a70ac20fcc0eb82a305a2087c14581d708162fb41698a4702be0b542c684db14da08dc0ff82050e290b565238217096e0b54076810d0236015c04d82450076073216ac111054206c2169c0f90156026c1228b7b00760b4c2c685fe85a712dc0e642a383ae0fcc2b082a305a30e1c07383df054e2d141b1819b148e212a153c3b90a5a051a151c1d708162fb405382bf054609d4523884b054e09c40e484db19390a9e14884c7060d09d60eb840b17da0fcc07c827504e2163402942a383ae2fb41fb83ab0802131c30286410c5e14b413a8a47050e0a44094c005013604a45648bdb04890a4606b8245012e006c03382e484eb075c1f98561021603e4138858d03d212f42938385053509c625b826d813604a40e640a7848e029c130c21f04c2174c2f78c3684c30afc0ff82cf055a0ac439140a7835215ac13082cb01ee029c079424783520b2c0eb82470236085c130c0e71871094e156826c848f06a416380f1048e163431b81e9097a149a123c4b7032e1414222852683570f8c0d54229968a0ee2111c52d098e2e1a09cca710fa61ecc3e581390f910836433885f178e200a0ebc63704521412046c805011a1fea08ac589050e149408a41d5939a174c2f7820f0806))) (q (q (ReplayFast.packedGroup 6 0x16a400d883d04ee100c30485a90c16168404a82cb02662efc522885c80bb0f94006811d002a04a408381f700ba0354392808d015a0fcc0628083099e01642788140811b0f941fb84010c1216a4135801b07ca0fdc200860b0b42025430485a9059604cc5df8a450861020e16581e717ea0a9461780f280bb0f941fb840103ee0254304859b0c0e17c42e5805d011a0354419869d046602fc28c83cf0706156c2ab808306a904a6006812d0252221c04a80a482530034094412d8f2604a61f283f70802181c54a80d5014504761598014821b0fdc15f81b6820f1e4c06a8778818b134c630404987e607a402480588163180c3c782930ed9029e4f185f68117022c5498c4e80f70df403d40a587ca029203cc0ef0162040200ac00d018a041c00a810d022e0a04167807907ce029c0f6879a80f3174c2f78c3700f1043615782b10f3503a6161814881cf0a040c540c5868e031205dc0bb01d102760f980e680ef12cc03b404b8586012a043c00d009d017e16381a480ab0aa44f2404b81c2021a023c2771969006625b857a802b005408380c500320dec0f987d6803301541f98019001a0bfc2b08039008e18dc0f48bed081612c40328119176614041a283b9036604340b4404787e6006400682ff0ac2011c1648a47013a286419a847f08f613cc27a828b00be2a4c2bd82430095015617f800d0b1a18dc0f48b8f0f190066006856100aa011c00c82c9013a291a08bc2bd057e1f82087c279055a004a02ac1e9094e12c41f98bb70c6e00e402a4107818a1f24006812c818b0ddc00a405980b215da05fc2e305b102ae2788504814720ec5e78778802b028c00a800d015602fc15882df057e043a05fc1f90ed102ae0f980158146300400a87c90fa600343af80db014b180c5e784a3079a277200ac0a3180200342c480c5019a0fdc16289eb080214b43038a95017e07bc52380ab014a03bc164800d0f221e245ec85130eda2bd414c8239002a124c60384fc817f30040f78106814702fc0518561001a0b7c15f83f7018a0b245238117014a02ac04e811d082a1004308859d139a1d6c157810e817f07cc051c56102521f243ea83e507ee100430585a1001a1d7c062809503ee0b24523870f0146027405f80e900e600e441187c68253003406282c901de291c37b8117025204b60f7878682530fcc2b087950abe0fdc162829d13d6131c296829b00720e141ec837f06d20c0c1d08065132a29cc0e88a7e823b158437d808100322bac0f441178ac216340f48637087a130c20c848b161504562508830821f0a044e8410982de05fa083c78f03c61e4a06ac3f70259031600680d5020e03141f281ef0f76128406640c581aa20c40628868820f1de43c383e509421e4a06ac00d01a9041600680e9001a02ea074c0e70fa207f43af40e783ea07bc3c740db8ebe02543e440d5846207e40f9876b0ec21d7429a83e513d503363ca87d4817708140f981f90ecd01f60168a42808f01f40068047014a02ac2c680190b122ce4040c12f0489011e03e804705fe16341b786230b12134427884cd028101f6023854b001a01f42c6858905fe042c0878039013a0cd427a8080813b0fcc0168b3901f2091461f8343002d01f602382ff00fa16242c6836f141213c408383b880fb011c17f854b001a039c2c6836f06d613c4266834501aa162201bc13d007600dc12240478b1a033404e80190b12011c05582da808f0f0c016804700f900b60168104813b03342c6809d017613d42c4808187e6141406d8bb307b20d8c04083b88177027405580cd001a03a405d8c2b17ed0276066858d0b12042427984f519be14141818aa507860272084c0cd0b121634074836f17ee13c4083cb1f0a0903a60068457060a02ea066c10b01da163406680190b1201f45ca802d048903362c6858901da039c2a5800d019a02ec27984f506da0d141a180d58366141410b8b4c819b115c56484d106dd02ee1438469033e2d3c0d1408f8352023a034c3c300d102ce05983b68173121c22e84ef09b5023e0aa82ab0426055c133405b84ee0972023c05b011e0e1402340b3870a1512058c0e9033102be4f780b3142d029e1f383e50fbd023e0c782510765020622f8aa480ef11f427c407187e20592034c1c9150d0176140805680830104546405784ee09fc3fd4041965220342898804804f0df41bb88648043173c1e585f10465006e20680fa802b082c134400d801a0a6400a809f18d62fac02e801b02220a841a0812f060a0054635800d013e006c14c8beb00ba04441508341025e291c0b58021024e009c1e1808102ba01a2013c015003606e2010c1110542071200dc00d002a2fac14c80f8802b003414c8021002a040c04b809b003603e40808305148e0a7c150804103ae147428f8047004e049c60981e90b1a041c1b7404787862fdc1d98aad13e101065238305008e0a240938040808f1fc4455838507710106523830504762abc01aca09077100a60ff81f10fa9009e11a828900ee01a40a98221038d0056010800d053200a412281090b120f4c01a8071021e03e40528131004e2d141dc8aed08ca005402082a504762afc10d843d09f901062478c8b008d009e098810907a60a641d983b5031e0c0c0138041010208e465c805680e304245238111053e0a845ea82ed00af04241e982450766) (ReplayFast.packedGroup 6 0x18442ce81ff07ea00a4023804d003a060401f81a90596123c0c082050eae230409c81270ac2071c64884bd01ee030200ec1a906ee100c308859d0c0e16fc30285c302be081416580630236081c037880105760072037c3f3055a094c0bf8197023e0062031c063100205bc416406384a6314c0bf404d809e0ddc20186050b860f94026827303e61f12026c23107ea004c0f9828f003a1f12023c00306ee100c0ff8607152a00a403183e5191a08143ab804d008e124c125875880c7000c00a804f06ee100c0ff86070be20f94014806f03e61c6403187e680df000c0148377080618442ce86070b7e07cc3dc89cd052a039c3f3406d8b860072031c20b050a049c11a8b9f1771011e25b804c807f0ac41ba81088053000c1f2801506ee013c29989f6803f2ac4391400f8a66051a001c015009e000c00f8885001e00a401783e517de0ddc1fe8561110a18242cd804f03ae080c2848737008e034c41e402f83fa1e4a014c003101e0f9400a804f17de0ddc1fe8607003e003c2f8858d005e18da00fc3e5002a013c5f7800306ee0ff4304859b0b5218142fc85c309ba007c3c981f70e6e00a401f81cf00c620f4070853704ee011c5df80fd049e1564213806d0289018e105828500be2c8429680d9153e21ca01fc003003e0332014c003003e1e4c1bb83e5002a2fbc1fe81f70e6e18242d480cd09aa02b461c8be501b2020a00fc01f0ac20f9400a804f17de000c1bb83fd0c12166c25b803f0a0a1424023883d153a034c0148736807f12dc1f28bef06ee0ff430385f1101e1414017c50913b621ca00fc0150006013c007c377110e15744394003802a00fc001800f005e007a021c1fd0ef100be027858d077a012420c84130a862a3a00fc01f001f000c01f8015009e2fbc2c6800f0c6e2e840f4400f86ee06f4058808f0c0a182444186410b360352001c03f002a2fbc02783e506ee06f43028641093e000c0218561005e0b2c0318533020e15f40fb84c70e4a31a40568c3917ea003c0404063837a18142fc86fb035e01bc0fb807500c61cb203ac20b050a30bc0918b2080df1e24031c533081a2a7a017c03f000606f430585a10c0e17c430285f90c820ddc00a804f17de0f9401782c90416018c04a81f703de1f2c3878533153e0e041428c2f01b204cc0808bc50a1204ea031ccd10ebd010e001801f86ee0054027803f17de06f43028641093e181c54a80a3041616241de8cd1135e007c37d81af0086025430181f714061cd40508285185d010e3c8855d0f11007e1bb80db0fa602943af4003802a013c0de86050c82127c01f8075003e000c3fd876d03ee19d438d4003837a18242cd85a90c0e172c302864106ee13741f285330c0209fc2ab85590a12145c2878519089a141425880370086044c10e825b112e03fc07d847300de01b406e86190bb216bc042800302ee048419d809306a5007e0de86050c8204a40de86090b3616a430385cb0b7a1814320837707ca14cc6688601177609fc06d875f0d060a5c14685570ab207dc28485170a1e1134282849303760d5410e833b112e03fc031801e80eb06f43028641093e181c54a837717de1624051810d022a01d4047c76d0c06203203ac2570cea1cd2034c1a9009a03c425980bd00ea32fa02bcacf01ad01360d482c91552077404b808f055607840548226807f06d400a804f037a18143038641152a04742c68057043204ac1f981d703d200fc28e862704420ef40348a75149a112c18481250b5a0c045788a7905f2037c0268a2f0216285a095c58d009e127c1f2812b025a20e4299883b03be30ca096ca9d077a26ba095cbef19a22eec3e587d3051a07ea02bc11d0b1a005402781bd0c0a1904304859b0256075c0f48509097a04b402b81a90ac20b240788b0a8257047400a804f037a1814320849f17de04543008bbb098e0a34095883906ea20ea095c58d06ee00545f7810d15621ccc1ba8734822b334408a87b2823b06f4304859b0c0a190400a804f07ca04740c0802f025615840eb80d30a1214cc668855705061c3a017c533005e30ca095c1bd0c0a19040c08377009e33443e9855d0f95047600a804f037a18242cd811d03ae142409580578a66015c2ab412b8a1212dc00a804f059204bc0d4819701e206c4095827a825f06f4304859b0c0a1904096c53319a2155c13f87b2823b06f4302864118a60054027811d025333443d9411d802a013c08accd104ae1f4a086c16705060a2c53040e98a7a0e7a06ac5330c0209fc2728558818b294427d408d8a6620ba030c2051149006e15f82bb108d005600d808d023a0a0400680151872036405f8061051e0abc074877c80c3043403083e30b9a19040f240bf83f21e72046c01b002a0acc43486f70229020e41e887300b6203a00dc3770036020c04681f9001a08143d8408d823a006c1f28083040a03540bf4083803607e400d811d001a020c3c28273002a100c30485a91872291406c8bbf0f31020e08e83e5003607e40de86090b5218142e182bf001a0054086828f059a30e452284f701b204fc5df82490ef5006e1bb801b0106003400a858d0c6e07a421e84c300d20bfc056816c81070f9400a8083012a029444380d5056620ea041c00d07ca0acc083401b86ee006a02ec0ad06060dc200dc11d001a00541f2810700ba20f413b84030c12)) (q (ReplayFast.packedGroup 6 0x1354558402380021c22010c00110121464436401f80021494029401d97d22eca00dc0010ec9004e0008488801f000439840078b1e001a006c001029d00260008150800f00040df40039102000600780031936004c000800903f2001c006803e800f00741fb8013057e001c30286410b06131c0fc81ff0c0e2a540008009009e006c01f80010012003c00181a90322027c00f8bb1004d007e00f87fe803b004c0008009040a20aa009c0090002203c1fb880b06fa004c2c5880d02e61db4006804080270024001800f003a00240008003001e203c027801b00421fea003c001001205ec201837d103d000600780011936000a000c001055a09e40078003000e0fdc61284c7192d001e0008013000e081401188c08027004c001800f00120076159802e802700040278063000f081445740018002000c64d800e8003004c1fb800707ce0ffc30385f1056a00ac24980230ace0024007800310de06843c480870352027c63581cb0286013401d8001058e015a003c003001e326c003801307ee000c014804f0086220c41d85ed10e20df400e8400808700240078003005f0b2c2b083f1067a01c461c805d187e0f7c01e80ed00fe085c04c8385193210f40714029800e004c0078003028620ec0bf81910085001e001800700120e5c014858b008100a6001800f004302b461c89d901d603940918099005a02da009c013004621ca009c013001e030c44340138026221a00ec6090b52103402d4013910a003c0018191005d001e159804e8007003c01080c3003a000c003806d055a09e4009801d00dd008601083f7003a000c014800700da0afc087402980c2003a010c01d00d21fda00ec02107ee00a41ff800f00be030c58b81ef0039017e01083f7005205ec201837d03e621ba014c00f00522c5c0618021000618442ce8c7d0f9e008c0f78788805300843028641000618442ce8c7d045a003c437802300f2220a010c0210006008c0f988728043000c03d805f110e22c403a8021005101ee03d8887040a230203dc00f00f3064c04e4075910e22c415e83e3021d01be00187f900461f9a036c0030fa6008c3e54069840a1f52026c83b009a20ca020c525077a0102024c27f0091018e1fa817b07c614645bf89da80670fac019405d89b20172026c3eb00990166164807880ab000c3db401387ee004a01fc2050ee9004e15f80128067146c5e38af9072900761f383e30f41002600780090432326c00140098432000c0568219000600740048c4900e90026007858d00120e5c1de8219000630e44d783f1067a0f7c0648cc7015d007600e8219000630e42c68009072e0ef40078beb15a202ba00ec219015a000a00ac0b30765002610c8003009e0054165829917d603dc4ec80f2800f0f9c03440038012001c0318105009e0fd43e8837d0006100c30385f100c20072001c0030f9100763e983e70f9607ec01f80550f55002600380630faa003c00e80090ebe00cc0c987d280671f5402785330066144c3e5401d8faa00343af80098012030c3e9400987ee0adc0fd87ca800f00240318007001a013c407801d001e02342c683e71852203200ecb17001d001e004800700c60072003c00900c6016440780c3000d01660048063101e1ddc40683f703f62012004c06300b201b40048299001a0b1400787cf07ce2fac18384c701f21292004c0090bda0232036c00f00da0034066406d910e01b44428bef162e1e4c15b81fb10e501b61f3837d080601ec30387930be231ac04380cf007e21ca031c05903e6018c04383f500da1fe415881fb0fcd01b615f853313ae30cc034c3e30fc9018e0fc876913ae1daa030c1930175016602c80bb00bf030c00740598326003a02ac0cf18d5014e31c8a6e8097012c0708062806f0fcc5e88036809314cc5d68cd0807f0e04029403184120aec129806d0b99009e1f3824a801f001c0018869001e0182003c00f000e000c00a804f0036210c102883080370fdc161853d00360f1c619400780d200c4001800f07e615842c681e90c6e142416480270df6122c0248059000e070402a84a9048a02440ad89f2804f009c1028185102d009e401853304fe009c315403194e2000c00780150012310c30286070c822a5424f858b006205fc422803f106100c60018c430c221674302864100de08b401888670fbe051c1008c7d0a5a1d2402f88188063000c62186050c82181c54a806f045a0054018803f0f0e1f240968003041901be43289d7114500fe15f824b09c20c1a007c03f0356003a01fc0150006003c01f804f07c600e41de86f70502056415f86470c9206742fd85ef08e2074c20182f506220cc4444403f94e2003a00dc49f01c203a2007c0150006003c4508c430c0a18442e1859d10d2006c40d803f108e07fc0fc81f30e961e7465887e08037273408b806f0035003e040800f00d102061fb8003002a013c62186050c8217e42998cd110be2a7c20687c880df011c05f4069802a013a031c5a500b5013628d89da808f0b24034403f857609f46574029857a2732003c007000a026c040401d83ea202a001c015000600a41bb804f0806181430885c30b3a007401f804d04e6011a026c1f90f0a0aec13e84d6808f07e43c2403f800600a400e803f03fe08140fc870b0cea1ec201fc01d000600a425d401d8006005402783770806) (q (ReplayFast.packedGroup 5 0xea00bc003010e005c03f4009803e006c04b8009003a003400c802303f200540014023800201e200cc05d03f20182004c00918a6003402a400998a6086414383f30032142404e8001009e00242a38a0f021628a407080830092024200fc001001a02d404e80090a8e0a1c52f401d810e07e4029400f8046003a00dc08500da003402d803100020b0200bc04b000201ba003c06d000e07e40ff804d004e010200ac1430017013c000c03d001a025c000856107e600e400a82ff148a006c0058017050e0a2c164847f066a00b407c8059187e2b3c1a18365018a313a00dc01b148a0bfc1f9856102160e8c64e834500ce00b419a8cdf017207a200bc097002a291417f803d000200e400b833508fe025200bc00b012e000401e8039002a006c52282ff07e61584006802d065e03e43468387187e0a6c1a18365003a212c27f82c900b2149c03b8016803b0fcc2b08019006e022c0cf82591175002e04b801505fe00041f9800d148e00d464e884b0156002a00dc2ff07e60ccc198802d08fe311434680ed081d00561e1803d000200e41f98097013a003400e80150a0a006425384f109ea006c14382c90566291c0778c4f18ce03c418180648037299c050802103f200a200ac01d078600f40008039013a00342b88bed0036296c532801f109629a400a80ed005601cc16d89e6805700bc29a808c802b027461c801500fa115c4f3833700e6023200fc3f30ac200f404e8a4701de0764513802d13ce05e4039810300560d3c4fd401b801a0f0c00083f30ac2025c143828b0566291c07781d904e2006a00ec3c300020fcc04b809d001a18dc53581e917da102c14384b1023203bc00e4001812e027400685890002149400f8287051608fc0778a31008a0f0c051404582ce13741cb830905fe11fc53d8a9100a20904227804514b20624527403d801a00f403885610a96000412a403d867a00341e18097014612d401e8c88814716240008bcc80ab01540f9805c803f162400f40a194b6297418b8a62813f14cc15f864a80f3018401d80790286014a04ec28104fe003402e404596460112000c0010c71026e000817c812f00040c1409580021c4a049c0010fe5024600087c0811f00043fe408d800220fa043c001106d021600088528107000442a40818002212203fc00110d901ee00088ac80f300043d1407580022242037c00110e901b6000887e80d3000443140638002216a030c0010ee5017e000881c80bb0004404405b8002209202bc001104d014e0008780809b00043d6404380021e7a020c0010ea500fe00087f4807700043d7402f8002224a015c001111500a60008796804f) (ReplayFast.packedGroup 4 0x97001a000c02b805f0002023c59f800a80030034001809d00ba000402780290026011c02a4003800e0034010807f01a2000c00780050011003e29285891441000e0078167000e01fc0068021013a034400184dd020600441a38005005a01b4292858901460fac0198a25005628141e18429004a007c2988ab500450046003807f001301a41f48001000e0034010809d00fe034402785a70021001e007801501a209e400b82ad001200340f981f9000e006c023814b003200dc01882bf003a32ac0c3401b83e609e4156803f004e002a003c00701250046007800d077a03fc051806b00360044379401781ea0056017800a8013002400b80350012005c112801500f500d60418215010100c6021851900c100be0c2807a805b0ab415a806c8057145405340198032000a007c00f012a00ac02380968057025400781a902c500a602e8057004f0fe404f4023861211ca00fc30915e5006e039801a803b063463e4011807200162b3800905920074008800501d6040200ec33d096a281c1f9800d0ac2007461f8ae901323194293401d801a281c2058bed0ace00245a38a0705920fcc2b0862102220f7c5748389018e032c1228c6b055609a40ed80888037018c017809b030a000403a401983f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18854 : (runProg 6 (evenMask 217) (s18854,get4 s18854 0) p18854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h78 h79 h80 h94 h103 h104 h106 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s18854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5597 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1219 24),(R (R Z7015 u64 64) u104 104),(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R (R Z2459 u16 16) u64 64),Z3735⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R (R Z5746 u96 96) u112 112) u127 127),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z7799 u44 44) u104 104),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R Z2676 u124 124),(R Z4368 u127 127)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z6140 u104 104),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u103 Z1797 103),(R u113 Z2927 113),Z5313⟩,⟨⟨Z1004,(R Z6568 u64 64),Z1004,Z1004⟩,(R u45 Z2084 45),(R Z3234 u64 64),(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5638 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1330,(R Z7291 u64 64),Z1330,Z1330⟩,(R u113 Z2521 113),Z3830⟩,⟨⟨(R Z296 u72 72),(R Z5806 u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u93 Z1490 93),Z2753,Z4476⟩,⟨⟨Z906,Z6216,Z906,Z906⟩,Z1846,(R (R Z2993 u106 106) u124 124),(R Z5345 u106 106)⟩,⟨⟨(R Z1038 u88 88),(R Z6624 u104 104),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2217,Z3395,(R Z5492 u106 106)⟩⟩,⟨⟨⟨Z87,(R Z5673 u106 106),Z87,Z87⟩,⟨Z1368,(R Z7540 u104 104),Z1368,Z1368⟩,(R u113 Z2555 113),Z3880⟩,⟨⟨(R u1 Z408 1),(R Z5871 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1564 29),Z2781,(R Z4546 u96 96)⟩,⟨⟨Z957,(R Z6400 u64 64),Z957,Z957⟩,(R u109 Z1906 109),Z3045,Z5380⟩,⟨⟨Z1131,Z6692,Z1131,Z1131⟩,(R (R (R Z2293 u76 76) u112 112) u124 124),Z3566,(R Z5527 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5719 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1408,(R (R Z7711 u64 64) u104 104),Z1408,Z1408⟩,(R u113 Z2604 113),Z4308⟩,⟨⟨(R u12 Z522 12),Z6020,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1712,(R u24 Z2844 24),Z4615⟩,⟨⟨Z985,Z6512,Z985,Z985⟩,Z1975,(R u109 (R u93 Z3141 93) 109),Z5422⟩,⟨⟨(R Z1195 u88 88),(R Z6805 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2329,Z3642,(R Z5558 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5603 u96 96) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1255 29),(R Z7087 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2506 113),Z3760⟩,⟨⟨(R u65 Z226 65),(R Z5754 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z7807 u64 64) u104 104),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,(R u113 Z2713 113),Z4386⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z6160,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,Z1818,Z2946,(R Z5322 u112 112)⟩,⟨⟨Z1017,Z6580,Z1017,Z1017⟩,(R Z2133 u106 106),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127),(R (R Z5457 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5648,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1342,Z7351,Z1342,Z1342⟩,(R u49 Z2525 49),Z3861⟩,⟨⟨(R u79 Z343 79),(R (R Z5838 u106 106) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u93 Z1497 93),Z2764,(R Z4514 u96 96)⟩,⟨⟨Z921,Z6244,Z921,Z921⟩,Z1853,(R Z2997 u106 106),Z5359⟩,⟨⟨(R u93 Z1070 93),(R Z6640 u44 44),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2225,Z3434,(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5688 u106 106) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1381,(R Z7544 u104 104),Z1381,Z1381⟩,Z2574,Z3885⟩,⟨⟨(R u65 Z447 65),Z5980,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 (R u79 Z1591 79) 93),Z2796,(R (R Z4551 u96 96) u127 127)⟩,⟨⟨Z962,(R Z6420 u104 104),Z962,Z962⟩,Z1930,(R Z3049 u124 124),Z5388⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R Z6708 u64 64),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u45 Z2301 45),Z3589,(R Z5533 u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z5724 u96 96) u127 127),Z139,Z139⟩,⟨Z1412,(R Z7716 u44 44),Z1412,Z1412⟩,(R u113 Z2614 113),(R Z4327 u96 96)⟩,⟨⟨Z554,Z6060,Z554,Z554⟩,Z1751,(R u24 Z2853 24),(R Z4659 u106 106)⟩,⟨⟨(R u24 Z990 24),(R Z6532 u64 64),(R u24 Z990 24),(R u24 Z990 24)⟩,(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z3179 u64 64),Z5429⟩,⟨⟨(R Z1199 u88 88),(R Z6838 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2334 45),Z3651,(R Z5572 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5610 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),(R Z7127 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2510 113),Z3764⟩,⟨⟨Z247,(R Z5774 u112 112),Z247,Z247⟩,⟨(R u29 Z1471 29),(R Z7841 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2731,Z4414⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z6184,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,Z1824,Z2952,Z5334⟩,⟨⟨Z1024,Z6596,Z1024,Z1024⟩,(R Z2159 u44 44),Z3318,(R Z5462 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5654 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1349,(R Z7396 u64 64),Z1349,Z1349⟩,(R u49 Z2531 49),Z3868⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5852 u106 106) u127 127),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,(R u29 Z1504 29),Z2771,(R (R Z4526 u96 96) u106 106)⟩,⟨⟨Z926,Z6260,Z926,Z926⟩,(R Z1865 u104 104),(R u60 Z3004 60),(R (R Z5368 u96 96) u112 112)⟩,⟨⟨(R u93 Z1083 93),Z6656,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2236 u111 111),Z3495,(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5698 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1385,(R Z7581 u44 44),Z1385,Z1385⟩,(R u49 Z2579 49),(R Z4270 u96 96)⟩,⟨⟨(R u12 Z475 12),Z5993,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u49 (R u1 Z1669 1) 49),(R u103 Z2819 103),(R Z4587 u127 127)⟩,⟨⟨Z970,Z6436,Z970,Z970⟩,Z1945,(R u60 Z3056 60),(R Z5408 u112 112)⟩,⟨⟨(R u24 Z1149 24),(R Z6724 u44 44),(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u45 Z2312 45),Z3616,(R Z5538 u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z5736 u96 96) u106 106),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u60 Z1417 60),(R Z7732 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,Z2628,Z4347⟩,⟨⟨(R Z562 u76 76),Z6080,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1762 u106 106),Z2868,(R Z4691 u127 127)⟩,⟨⟨(R u24 Z996 24),(R Z6541 u44 44),(R u24 Z996 24),(R u24 Z996 24)⟩,(R (R u103 Z2029 103) u111 111),Z3195,Z5437⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),(R Z6882 u64 64),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,(R u109 (R u78 Z2364 78) 109),Z3708,(R Z5577 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5623,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R Z7172 u64 64),Z1307,Z1307⟩,(R u113 Z2515 113),Z3794⟩,⟨⟨(R u78 Z282 78),(R Z5798 u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,(R u29 Z1475 29),Z2744,(R Z4451 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6200,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1831,(R u60 Z2962 60),(R Z5339 u127 127)⟩,⟨⟨Z1031,(R Z6608 u104 104),Z1031,Z1031⟩,Z2209,Z3331,(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5659 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1356 u94 94),(R Z7521 u64 64),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u113 Z2551 113),Z3876⟩,⟨⟨(R u8 Z366 8),(R Z5859 u127 127),(R u8 Z366 8),(R u8 Z366 8)⟩,Z1553,Z2776,(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z932,Z6284,Z932,Z932⟩,(R Z1870 u104 104),Z3012,Z5373⟩,⟨⟨(R u24 Z1108 24),(R Z6672 u64 64),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R Z2241 u111 111),Z3505,(R Z5520 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5711 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1401,(R Z7631 u64 64),Z1401,Z1401⟩,(R u49 Z2590 49),Z4277⟩,⟨⟨Z512,(R Z6004 u44 44),Z512,Z512⟩,(R u113 (R u65 Z1695 65) 113),(R u103 Z2832 103),Z4599⟩,⟨⟨Z981,Z6496,Z981,Z981⟩,Z1969,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z5417 u127 127)⟩,⟨⟨Z1161,(R Z6747 u64 64),Z1161,Z1161⟩,(R u109 Z2322 109),Z3633,(R Z5552 u106 106)⟩⟩,⟨⟨⟨Z183,(R Z5741 u96 96),Z183,Z183⟩,⟨(R u12 Z1425 12),(R (R Z7781 u44 44) u64 64),(R u12 Z1425 12),(R u12 Z1425 12)⟩,Z2664,Z4362⟩,⟨⟨(R u12 Z579 12),Z6108,(R u12 Z579 12),(R u12 Z579 12)⟩,(R Z1788 u39 39),(R (R Z2889 u88 88) u104 104),(R (R Z4707 u112 112) u127 127)⟩,⟨⟨(R u24 Z1000 24),Z6552,(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u8 Z2046 8),(R Z3208 u94 94),(R Z5443 u96 96)⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),(R Z6951 u104 104),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,(R u45 Z2394 45),Z3716,(R Z5586 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5599 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z7021 u44 44) u64 64),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3756⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z5748 u96 96),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z7800 u44 44) u104 104),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,(R Z2678 u124 124),(R Z4377 u96 96)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z6144 u44 44),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,(R u103 Z1808 103),(R u113 Z2928 113),(R Z5316 u96 96)⟩,⟨⟨(R u24 Z1006 24),(R Z6572 u104 104),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u45 Z2089 45),(R Z3235 u64 64),Z5450⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5643 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1335,(R Z7312 u104 104),Z1335,Z1335⟩,Z2522,Z3854⟩,⟨⟨Z300,Z5812,Z300,Z300⟩,(R u93 Z1492 93),Z2754,Z4492⟩,⟨⟨Z907,Z6224,Z907,Z907⟩,Z1847,(R Z2994 u124 124),Z5350⟩,⟨⟨(R Z1040 u88 88),(R (R Z6628 u64 64) u104 104),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2219,Z3427,(R Z5494 u112 112)⟩⟩,⟨⟨⟨Z88,Z5676,Z88,Z88⟩,⟨Z1369,(R Z7541 u104 104),Z1369,Z1369⟩,(R u113 Z2556 113),Z3881⟩,⟨⟨(R u65 Z434 65),Z5956,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1566 29),Z2783,(R Z4547 u96 96)⟩,⟨⟨Z958,Z6408,Z958,Z958⟩,(R u109 (R u103 Z1911 103) 109),(R (R Z3046 u124 124) u127 127),(R Z5381 u127 127)⟩,⟨⟨Z1140,Z6696,Z1140,Z1140⟩,(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),Z3572,Z5528⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5720 u96 96) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1409,(R Z7712 u44 44),Z1409,Z1409⟩,(R u113 Z2605 113),Z4314⟩,⟨⟨(R Z538 u15 15),Z6024,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1723,Z2846,(R Z4651 u106 106)⟩,⟨⟨Z986,Z6520,Z986,Z986⟩,(R u103 Z2016 103),(R u109 (R u93 Z3150 93) 109),Z5425⟩,⟨⟨(R Z1196 u88 88),Z6809,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2330 45),Z3644,(R (R Z5567 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5604 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1281 93),(R Z7099 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2507 113),Z3761⟩,⟨⟨(R u65 Z232 65),(R Z5756 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R Z7817 u64 64) u104 104),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,(R u113 Z2714 113),Z4388⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z6164,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1819,(R u60 Z2947 60),(R Z5326 u127 127)⟩,⟨⟨Z1018,Z6584,Z1018,Z1018⟩,Z2156,(R (R (R Z3314 u96 96) u112 112) u127 127),(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5649 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1343,(R (R Z7370 u44 44) u104 104),Z1343,Z1343⟩,(R u49 Z2526 49),Z3863⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z5845 u106 106) u112 112),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,(R (R u93 (R Z1499 u77 77) 93) u94 94),Z2768,(R Z4518 u96 96)⟩,⟨⟨Z922,Z6252,Z922,Z922⟩,Z1858,(R (R Z2998 u106 106) u124 124),(R Z5362 u127 127)⟩,⟨⟨(R u93 Z1076 93),(R Z6644 u44 44),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2229,Z3437,(R Z5499 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5693 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1382,(R (R Z7545 u64 64) u104 104),Z1382,Z1382⟩,Z2575,Z3886⟩,⟨⟨(R u65 Z452 65),Z5988,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u93 (R u79 Z1593 79) 93),Z2805,(R (R Z4552 u96 96) u127 127)⟩,⟨⟨Z967,(R Z6424 u44 44),Z967,Z967⟩,Z1936,(R (R Z3050 u124 124) u127 127),(R Z5389 u127 127)⟩,⟨⟨(R Z1146 u94 94),(R Z6712 u64 64),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u45 Z2302 45),Z3613,(R (R Z5535 u96 96) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5732 u96 96) u106 106),Z141,Z141⟩,⟨Z1413,(R (R Z7717 u44 44) u64 64),Z1413,Z1413⟩,(R u113 Z2615 113),(R Z4328 u96 96)⟩,⟨⟨(R u79 Z555 79),Z6064,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1759 u106 106),(R u24 Z2856 24),(R Z4667 u106 106)⟩,⟨⟨Z991,Z6533,Z991,Z991⟩,(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z3180 u64 64),(R Z5430 u127 127)⟩,⟨⟨Z1200,(R (R Z6856 u44 44) u104 104),Z1200,Z1200⟩,(R u45 Z2335 45),Z3656,Z5573⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5612 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1293 93),(R (R Z7145 u44 44) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2511 113),Z3765⟩,⟨⟨(R u8 Z250 8),(R (R Z5782 u112 112) u127 127),(R u8 Z250 8),(R u8 Z250 8)⟩,(R u29 Z1472 29),Z2734,(R Z4418 u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6192,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1825,(R u60 Z2958 60),(R Z5335 u112 112)⟩,⟨⟨Z1025,(R Z6600 u64 64),Z1025,Z1025⟩,(R Z2160 u44 44),Z3319,(R (R Z5463 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5656 u96 96) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1353,(R Z7493 u104 104),Z1353,Z1353⟩,(R u49 Z2532 49),Z3873⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z5855 u112 112),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,(R u29 Z1505 29),Z2773,(R (R Z4527 u96 96) u106 106)⟩,⟨⟨Z927,(R Z6268 u44 44),Z927,Z927⟩,(R Z1866 u104 104),(R u60 Z3005 60),(R Z5369 u96 96)⟩,⟨⟨Z1091,Z6660,Z1091,Z1091⟩,(R Z2237 u111 111),Z3496,(R Z5510 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5700 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,(R Z7587 u64 64),Z1394,Z1394⟩,(R u49 Z2587 49),Z4273⟩,⟨⟨(R u78 Z491 78),Z5996,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u49 (R u1 Z1675 1) 49),Z2820,(R Z4588 u127 127)⟩,⟨⟨Z972,Z6440,Z972,Z972⟩,Z1946,(R u60 Z3061 60),(R Z5410 u112 112)⟩,⟨⟨(R u24 Z1154 24),(R Z6730 u64 64),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2314 109),Z3618,(R Z5540 u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R (R Z5737 u96 96) u106 106) u127 127),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u12 Z1419 12),(R (R Z7741 u44 44) u104 104),(R u12 Z1419 12),(R u12 Z1419 12)⟩,Z2651,(R Z4350 u112 112)⟩,⟨⟨(R u12 Z567 12),Z6088,(R u12 Z567 12),(R u12 Z567 12)⟩,(R Z1763 u106 106),Z2871,(R Z4696 u112 112)⟩,⟨⟨Z997,(R Z6543 u44 44),Z997,Z997⟩,(R u8 Z2043 8),Z3196,(R Z5438 u112 112)⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),(R Z6883 u64 64),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,(R u109 (R u78 Z2365 78) 109),Z3710,(R Z5579 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5624 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1322,(R Z7207 u104 104),Z1322,Z1322⟩,(R u113 Z2516 113),Z3799⟩,⟨⟨(R u78 Z290 78),(R Z5800 u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u29 Z1476 29),Z2748,(R Z4452 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6204 u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1834,Z2965,(R Z5341 u96 96)⟩,⟨⟨Z1035,(R Z6612 u104 104),Z1035,Z1035⟩,(R Z2210 u44 44),Z3333,Z5479⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5661 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1358 u94 94),(R Z7523 u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u113 Z2552 113),Z3877⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z5864 u112 112),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,(R u29 Z1554 29),Z2777,(R (R Z4536 u96 96) u112 112)⟩,⟨⟨Z933,Z6288,Z933,Z933⟩,(R u45 Z1879 45),Z3015,(R Z5375 u106 106)⟩,⟨⟨Z1120,Z6676,Z1120,Z1120⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3506,(R Z5521 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5712 u96 96) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1404,(R Z7690 u44 44),Z1404,Z1404⟩,(R u49 Z2591 49),Z4280⟩,⟨⟨(R u12 Z515 12),Z6008,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2835 u127 127),(R Z4603 u112 112)⟩,⟨⟨Z982,Z6500,Z982,Z982⟩,(R Z1971 u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),Z5418⟩,⟨⟨Z1186,Z6766,Z1186,Z1186⟩,(R u109 Z2323 109),Z3635,Z5553⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5742 u96 96) u127 127),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u60 Z1426 60),(R Z7795 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2666,Z4363⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z6120,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z1789,(R (R Z2891 u88 88) u104 104),(R (R Z4708 u112 112) u127 127)⟩,⟨⟨(R u24 Z1001 24),Z6556,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u8 Z2048 8),(R Z3209 u94 94),Z5444⟩,⟨⟨(R u24 Z1216 24),(R Z6985 u44 44),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R (R Z2456 u44 44) u64 64),Z3719,(R Z5587 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5601 u96 96) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z7035 u64 64),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3758⟩,⟨⟨Z218,(R (R Z5749 u96 96) u127 127),Z218,Z218⟩,⟨Z1441,(R (R Z7801 u44 44) u104 104),Z1441,Z1441⟩,(R u49 Z2682 49),(R Z4378 u96 96)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z6148,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,(R u103 Z1809 103),(R u113 Z2933 113),Z5317⟩,⟨⟨(R u24 Z1007 24),(R Z6573 u44 44),(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R u109 Z2121 109),(R (R (R Z3311 u112 112) u124 124) u127 127),(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5645 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1337,Z7323,Z1337,Z1337⟩,(R u49 Z2523 49),Z3858⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z5813 u127 127),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,(R u93 Z1493 93),Z2757,Z4498⟩,⟨⟨Z908,Z6228,Z908,Z908⟩,Z1848,(R (R Z2995 u106 106) u124 124),(R Z5352 u96 96)⟩,⟨⟨(R Z1041 u88 88),(R Z6632 u44 44),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2223,Z3432,Z5495⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5678,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1370,(R Z7542 u104 104),Z1370,Z1370⟩,(R u113 Z2557 113),Z3882⟩,⟨⟨(R u65 Z440 65),Z5964,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1568 29),Z2785,(R Z4548 u96 96)⟩,⟨⟨Z959,Z6412,Z959,Z959⟩,(R u109 (R u103 Z1912 103) 109),(R (R Z3047 u124 124) u127 127),(R Z5383 u106 106)⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R Z6700 u64 64),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u45 Z2297 45),Z3574,(R Z5531 u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5721 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1410,(R Z7713 u44 44),Z1410,Z1410⟩,(R u113 Z2612 113),Z4322⟩,⟨⟨(R u79 Z550 79),(R Z6028 u64 64),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1735,(R u24 Z2847 24),(R (R Z4655 u106 106) u112 112)⟩,⟨⟨Z988,Z6524,Z988,Z988⟩,(R u103 Z2019 103),(R u109 (R u93 Z3151 93) 109),(R Z5426 u112 112)⟩,⟨⟨(R Z1197 u88 88),(R Z6817 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2331 45),Z3647,(R Z5570 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5606 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),(R Z7106 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2508 113),Z3762⟩,⟨⟨(R u65 Z233 65),Z5757,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),(R (R Z7831 u44 44) u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2719 113),(R Z4404 u112 112)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z6168 u64 64),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,Z1821,(R u60 Z2949 60),Z5328⟩,⟨⟨Z1019,Z6588,Z1019,Z1019⟩,(R Z2157 u44 44),(R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127),(R (R Z5459 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5652 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1347,(R (R Z7376 u64 64) u104 104),Z1347,Z1347⟩,(R u49 Z2528 49),Z3864⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R (R Z5846 u106 106) u112 112) u127 127),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,(R u29 Z1501 29),Z2769,(R Z4519 u96 96)⟩,⟨⟨Z923,Z6253,Z923,Z923⟩,Z1859,Z2999,(R (R Z5366 u96 96) u106 106)⟩,⟨⟨(R u93 Z1077 93),(R Z6648 u44 44),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2230,Z3488,(R Z5501 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5694,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1383,(R (R Z7551 u44 44) u64 64),Z1383,Z1383⟩,(R u49 Z2576 49),Z3910⟩,⟨⟨(R Z455 u77 77),Z5989,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u24 Z1617 24),(R u103 Z2816 103),Z4568⟩,⟨⟨Z968,Z6428,Z968,Z968⟩,Z1937,(R Z3051 u127 127),(R Z5399 u106 106)⟩,⟨⟨(R (R Z1147 u88 88) u94 94),Z6713,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u45 Z2303 45),Z3614,(R Z5536 u96 96)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1414,(R Z7729 u64 64),Z1414,Z1414⟩,(R u113 Z2616 113),(R Z4342 u106 106)⟩,⟨⟨(R u79 Z556 79),Z6068,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1760 u106 106),(R u24 Z2859 24),(R (R Z4671 u106 106) u127 127)⟩,⟨⟨Z992,Z6536,Z992,Z992⟩,(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z3181 u64 64),(R Z5432 u96 96)⟩,⟨⟨(R u24 Z1203 24),(R (R Z6862 u64 64) u104 104),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u45 Z2337 45),Z3672,Z5575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5618 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1299 93),(R (R Z7151 u64 64) u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2512 113),Z3767⟩,⟨⟨(R u8 Z263 8),(R Z5796 u106 106),(R u8 Z263 8),(R u8 Z263 8)⟩,(R u29 Z1473 29),Z2736,(R Z4419 u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6193,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1828,(R u60 Z2959 60),Z5336⟩,⟨⟨Z1029,(R (R Z6601 u44 44) u104 104),Z1029,Z1029⟩,(R Z2162 u44 44),Z3320,Z5464⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5657 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1354 u94 94),(R Z7500 u64 64),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u113 Z2549 113),Z3874⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z5856 u112 112) u127 127),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,(R u29 Z1507 29),Z2774,(R Z4531 u96 96)⟩,⟨⟨Z928,Z6272,Z928,Z928⟩,(R Z1867 u104 104),(R u60 Z3006 60),(R Z5371 u96 96)⟩,⟨⟨Z1095,Z6664,Z1095,Z1095⟩,(R Z2238 u111 111),Z3498,Z5515⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5701 u112 112) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1395,(R (R Z7605 u44 44) u104 104),Z1395,Z1395⟩,(R u49 Z2588 49),Z4274⟩,⟨⟨(R u78 Z502 78),(R Z6000 u104 104),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u49 (R u1 Z1678 1) 49),(R u103 Z2823 103),(R Z4595 u106 106)⟩,⟨⟨Z979,Z6444,Z979,Z979⟩,Z1948,(R u60 Z3067 60),(R (R Z5411 u112 112) u127 127)⟩,⟨⟨(R u24 Z1155 24),(R Z6740 u104 104),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2315 109),Z3619,(R (R Z5541 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5738 u96 96) u112 112),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u60 Z1420 60),(R (R Z7753 u44 44) u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2660,(R Z4352 u112 112)⟩,⟨⟨(R u12 Z568 12),Z6092,(R u12 Z568 12),(R u12 Z568 12)⟩,Z1765,Z2877,(R Z4704 u112 112)⟩,⟨⟨Z998,(R Z6544 u44 44),Z998,Z998⟩,Z2044,Z3198,Z5439⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),(R Z6893 u104 104),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,(R u45 Z2383 45),Z3712,(R (R Z5580 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5633 u106 106) u112 112),Z35,Z35⟩,⟨Z1327,(R Z7241 u44 44),Z1327,Z1327⟩,(R u113 Z2517 113),Z3813⟩,⟨⟨(R u78 Z291 78),(R (R Z5801 u106 106) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u29 Z1483 29),Z2749,(R Z4469 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6208 u44 44),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1837,Z2979,Z5342⟩,⟨⟨(R Z1036 u88 88),(R Z6616 u104 104),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z2211 u44 44),Z3339,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5662 u96 96) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1359 u94 94),(R Z7531 u104 104),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u113 Z2553 113),Z3878⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z5865 u112 112) u127 127),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,(R u29 Z1555 29),Z2778,(R Z4538 u96 96)⟩,⟨⟨Z934,(R Z6292 u64 64),Z934,Z934⟩,(R u109 (R u103 Z1899 103) 109),Z3018,Z5376⟩,⟨⟨Z1127,Z6680,Z1127,Z1127⟩,(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),Z3528,Z5522⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5716 u96 96) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1406,(R (R Z7705 u44 44) u104 104),Z1406,Z1406⟩,(R u113 Z2602 113),(R Z4288 u106 106)⟩,⟨⟨(R u12 Z516 12),Z6012,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u113 (R u65 Z1704 65) 113),Z2840,(R Z4604 u112 112)⟩,⟨⟨Z983,(R Z6504 u104 104),Z983,Z983⟩,(R Z1972 u104 104),(R u45 (R u29 Z3115 29) 45),Z5419⟩,⟨⟨Z1190,Z6770,Z1190,Z1190⟩,(R u109 Z2325 109),Z3639,Z5555⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5743 u96 96) u112 112),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u12 Z1427 12),(R (R Z7797 u44 44) u104 104),(R u12 Z1427 12),(R u12 Z1427 12)⟩,Z2667,Z4364⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z6128,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,(R Z1791 u39 39),(R (R Z2892 u88 88) u104 104),(R Z4719 u127 127)⟩,⟨⟨(R u24 Z1002 24),Z6560,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u8 Z2050 8),(R Z3232 u64 64),Z5445⟩,⟨⟨(R u24 (R u8 Z1217 8) 24),(R Z6991 u64 64),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,(R (R Z2457 u16 16) u44 44),Z3722,(R Z5593 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5602 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1254,(R Z7036 u64 64),Z1254,Z1254⟩,(R u49 Z2505 49),Z3759⟩,⟨⟨(R u65 Z221 65),(R (R Z5752 u96 96) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z7802 u44 44) u64 64) u104 104),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,(R u113 Z2708 113),(R Z4380 u96 96)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z6156,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,Z1815,Z2942,Z5321⟩,⟨⟨(R u24 Z1008 24),(R Z6576 u44 44),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u109 Z2122 109),(R (R (R Z3312 u96 96) u124 124) u127 127),(R Z5455 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5646 u112 112) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1341,(R Z7346 u44 44),Z1341,Z1341⟩,(R u49 Z2524 49),Z3860⟩,⟨⟨(R u103 Z342 103),(R Z5816 u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u93 Z1495 93),Z2762,(R Z4512 u127 127)⟩,⟨⟨Z920,(R Z6232 u64 64),Z920,Z920⟩,Z1852,(R (R Z2996 u106 106) u124 124),Z5354⟩,⟨⟨Z1042,(R Z6636 u44 44),Z1042,Z1042⟩,Z2224,Z3433,Z5497⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5679 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,(R Z7543 u104 104),Z1380,Z1380⟩,(R u113 Z2558 113),Z3883⟩,⟨⟨(R u65 Z441 65),Z5968,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1590 93),Z2787,(R (R Z4550 u96 96) u127 127)⟩,⟨⟨Z960,Z6416,Z960,Z960⟩,Z1924,(R (R Z3048 u124 124) u127 127),Z5386⟩,⟨⟨(R (R Z1143 u88 88) u94 94),Z6704,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u45 Z2298 45),Z3575,(R Z5532 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5723 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,(R Z7715 u44 44),Z1411,Z1411⟩,(R u113 Z2613 113),(R Z4326 u96 96)⟩,⟨⟨(R u79 Z551 79),Z6036,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1736,Z2852,(R (R Z4656 u106 106) u112 112)⟩,⟨⟨Z989,Z6528,Z989,Z989⟩,(R u103 Z2022 103),Z3158,Z5427⟩,⟨⟨(R Z1198 u88 88),(R Z6832 u44 44),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2332 45),Z3649,(R (R Z5571 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5607 u96 96) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),Z7126,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2509 113),Z3763⟩,⟨⟨(R Z244 u77 77),(R Z5760 u127 127),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1469 29),(R (R Z7832 u44 44) u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2720 113),Z4406⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z6172,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1822,(R u60 Z2950 60),(R Z5329 u96 96)⟩,⟨⟨Z1023,Z6592,Z1023,Z1023⟩,(R Z2158 u44 44),(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z5460 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5653 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1348,(R (R Z7382 u44 44) u64 64),Z1348,Z1348⟩,(R u49 Z2530 49),Z3866⟩,⟨⟨(R u8 Z354 8),(R (R Z5849 u106 106) u127 127),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u29 Z1502 29),Z2770,(R Z4520 u96 96)⟩,⟨⟨Z924,Z6256,Z924,Z924⟩,Z1864,(R u60 Z3000 60),(R Z5367 u96 96)⟩,⟨⟨(R u93 Z1082 93),(R (R Z6652 u44 44) u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2235,Z3489,(R (R Z5502 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5697 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1384,(R Z7565 u64 64),Z1384,Z1384⟩,(R u49 Z2578 49),Z4258⟩,⟨⟨Z459,Z5992,Z459,Z459⟩,(R (R Z1629 u16 16) u64 64),Z2817,(R Z4586 u127 127)⟩,⟨⟨Z969,Z6432,Z969,Z969⟩,Z1943,(R u60 Z3054 60),(R Z5401 u106 106)⟩,⟨⟨Z1148,(R Z6723 u104 104),Z1148,Z1148⟩,(R u45 Z2306 45),Z3615,(R (R Z5537 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z5734 u96 96) u106 106),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u12 Z1416 12),(R Z7731 u64 64),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2617 113),(R Z4343 u106 106)⟩,⟨⟨(R u79 Z557 79),(R Z6072 u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1761,Z2867,Z4687⟩,⟨⟨(R u24 Z995 24),(R Z6540 u104 104),(R u24 Z995 24),(R u24 Z995 24)⟩,(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z3182 u64 64),Z5433⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),(R (R Z6868 u44 44) u64 64),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,(R u109 Z2363 109),Z3675,(R Z5576 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5621,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1304,(R (R Z7157 u44 44) u64 64),Z1304,Z1304⟩,(R u113 Z2513 113),Z3793⟩,⟨⟨(R u78 Z281 78),(R (R Z5797 u106 106) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,(R u29 Z1474 29),Z2742,(R Z4420 u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6196,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1830,(R u60 Z2961 60),Z5338⟩,⟨⟨Z1030,(R (R Z6604 u44 44) u104 104),Z1030,Z1030⟩,Z2189,Z3328,(R Z5468 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5658 u96 96) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1355 u94 94),(R Z7514 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u113 Z2550 113),Z3875⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5858,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,(R u29 Z1509 29),Z2775,(R (R Z4534 u96 96) u112 112)⟩,⟨⟨Z930,Z6280,Z930,Z930⟩,(R Z1869 u104 104),(R u60 Z3009 60),(R (R Z5372 u96 96) u127 127)⟩,⟨⟨(R u24 Z1107 24),Z6668,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R Z2240 u111 111),Z3500,(R Z5516 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5704 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1396,(R (R Z7611 u64 64) u104 104),Z1396,Z1396⟩,(R u49 Z2589 49),Z4276⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z6001 u44 44),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u49 (R u1 Z1679 1) 49),(R u103 Z2829 103),(R Z4596 u106 106)⟩,⟨⟨Z980,(R Z6448 u64 64),Z980,Z980⟩,Z1960,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z5414 u127 127)⟩,⟨⟨(R u24 Z1158 24),(R Z6741 u44 44),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2316 109),Z3632,Z5542⟩⟩,⟨⟨⟨Z177,(R Z5739 u96 96),Z177,Z177⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z7769 u44 44) u104 104),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,Z2661,Z4354⟩,⟨⟨(R u12 Z573 12),(R Z6100 u64 64),(R u12 Z573 12),(R u12 Z573 12)⟩,(R Z1787 u39 39),(R Z2888 u88 88),(R (R Z4706 u112 112) u127 127)⟩,⟨⟨Z999,Z6548,Z999,Z999⟩,(R u8 Z2045 8),(R Z3207 u94 94),Z5441⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),(R Z6894 u44 44),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,(R u45 Z2385 45),Z3713,(R Z5583 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5634 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1329,(R (R Z7265 u44 44) u104 104),Z1329,Z1329⟩,(R u113 Z2518 113),Z3823⟩,⟨⟨(R u78 Z293 78),Z5803,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u93 Z1489 93),Z2750,(R Z4470 u96 96)⟩,⟨⟨Z883,Z6212,Z883,Z883⟩,(R Z1840 u44 44),Z2990,Z5343⟩,⟨⟨(R Z1037 u88 88),(R Z6620 u104 104),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R Z2212 u44 44),Z3368,(R (R Z5489 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5667 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1360,(R (R Z7539 u44 44) u104 104),Z1360,Z1360⟩,(R u113 Z2554 113),Z3879⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5868 u112 112) u127 127),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,(R u29 Z1557 29),Z2780,(R Z4539 u96 96)⟩,⟨⟨Z936,Z6352,Z936,Z936⟩,(R u109 Z1905 109),Z3041,Z5378⟩,⟨⟨Z1128,(R Z6688 u64 64),Z1128,Z1128⟩,(R (R (R Z2292 u76 76) u106 106) u124 124),Z3564,Z5526⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5718 u96 96) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1407,(R Z7710 u104 104),Z1407,Z1407⟩,(R u113 Z2603 113),Z4300⟩,⟨⟨(R u12 Z521 12),Z6016,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u113 (R u65 Z1705 65) 113),Z2843,Z4608⟩,⟨⟨Z984,(R Z6508 u44 44),Z984,Z984⟩,(R Z1974 u104 104),(R u45 (R u29 Z3121 29) 45),(R Z5420 u96 96)⟩,⟨⟨Z1193,(R Z6798 u104 104),Z1193,Z1193⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3641,Z5557⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5745 u96 96) u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z7798 u44 44) u104 104),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,Z2673,(R Z4367 u127 127)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6136,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,(R u103 Z1796 103),(R u113 Z2921 113),(R Z4731 u127 127)⟩,⟨⟨Z1003,Z6564,Z1003,Z1003⟩,Z2083,(R Z3233 u64 64),Z5448⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),(R (R Z7009 u44 44) u104 104),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3733,Z5596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18854 ok18854)
